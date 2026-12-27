import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084369458605781860368) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 1008911876090396736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 16509747280) (lf 1564847) (lf 1564847)) (lf 201218077835366)) (node (node (lf 79791760533807327459983364) (lf 6715326497336932417564) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 85222083919892) (lf 57728185999369) (lf 57728185999369)) (lf 59928551661581) (lf 3326217)) (node (node (lf 11745222795) (lf 95668115193886) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 118757658394704) (lf 12282405043) (lf 12282405043)) (lf 5973401673) (lf 3539285)) (node (node (lf 118209782161559) (lf 864785692092792876) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 101164599672846) (lf 3825655833) (lf 3825655833)) (lf 1990887) (lf 918841538044854318))) (node (node (node (lf 1335443) (lf 9664364560) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 123158993305676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 17181868148) (lf 1728707) (lf 1728707)) (lf 1108019665060905138)) (node (node (lf 756688309946753158) (lf 774704903452196892) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745468587) (lf 13154607172) (lf 11745468587) (lf 11745468587)) (lf 13557612686) (lf 3440927)) (node (node (lf 5435957257) (lf 10603790366) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573477) (lf 90169080578056) (lf 134702322573477) (lf 134702322573477)) (lf 15034163352) (lf 3195245)) (node (node (lf 48929945346069) (lf 864786790799114286) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973658265) (lf 9002839851673342902292) (lf 101716973658265) (lf 101716973658265)) (lf 7852564517) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 774702703623634968) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 85221278859272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 972878680488017976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577650871)) (node (node (lf 95117487743115) (lf 105563585773596) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 90170356252708) (lf 130303739076749) (lf 130303739076749)) (lf 64327135043605) (lf 3244337)) (node (node (lf 29139004497941) (lf 95668786282536) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 7305739390291907379208) (lf 65424633159703) (lf 65424633159703)) (lf 6510321693) (lf 3219847)) (node (node (lf 119309428007063) (lf 100067638165556) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 11140726822) (lf 1466539) (lf 1466539)) (lf 7047274567) (lf 7084261372214724771856))) (node (node (node (lf 4764917767) (lf 7896071238244798824472) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 85221547294732) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 9002983993249698086980) (lf 44535120437257) (lf 44535120437257)) (lf 17181884606)) (node (node (lf 7527046286980976582794) (lf 8264898036627138740254) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 104465350082702) (lf 972878684984377400) (lf 104465350082702) (lf 104465350082702)) (lf 135804116164807) (lf 3178821)) (node (node (lf 810733704834072708) (lf 7084333445201925619756) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 9003056017858387312648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457315920) (lf 963862690173468712)) (node (node (lf 1269899) (lf 8265006136212335362102) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 13153992772) (lf 12684992669) (lf 12684992669)) (lf 15638257833) (lf 7527046280379342618640)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 14496415832) (lf 141300197728441) (lf 141300197728441)) (lf 17248919785)) (node (node (lf 79791760605869320014209028) (lf 7895918118056491204636) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 1107970730417373204) (lf 101716168335497) (lf 101716168335497)) (lf 130305886871693) (lf 3244303)) (node (node (lf 11745353871) (lf 98966650126366) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 134150821412944) (lf 16308953267) (lf 16308953267)) (lf 53332287332377) (lf 3375457)) (node (node (lf 100615985488007) (lf 1008900880974020652) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639465) (lf 135249460641806) (lf 3825639465) (lf 3825639465)) (lf 1925315) (lf 878307492667850806))) (node (node (node (lf 1409359877) (lf 702645110390882328) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9002758795676143108132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 134706416615604)) (node (node (lf 9597722763) (lf 8264925057125391384604) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 15570526312) (lf 15772016811) (lf 15772016811)) (lf 53331750395921) (lf 3195173)) (node (node (lf 79724123619464) (lf 963857187447930910) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 108860778528776) (lf 134702591025301) (lf 134702591025301)) (lf 1007711) (lf 3162479)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495894168) (lf 118757322850326) (lf 864792845495894168) (lf 864792845495894168)) (lf 15638241477) (lf 6420169578360718196752))) (node (node (node (lf 13221666949) (lf 6715398552731947221016) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 698139315498287116) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 1107986671322398776) (lf 44535120453701) (lf 44535120453701)) (lf 7986913337)) (node (node (lf 95117487743109) (lf 10469572636) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 882796796832153638) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1761367) (lf 3359031)) (node (node (lf 83418980840614172431630340) (lf 819747495990444072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 882780299124572168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101305037) (lf 10939924496)) (node (node (lf 119309428007049) (lf 8265006135112823734324) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 11140972582) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 83568521445400) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 738675560569667598) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 1098997064119550032) (lf 57730333810761) (lf 57730333810761)) (lf 2105569)) (node (node (lf 25840603766799) (lf 6715389548831227346974) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485265) (lf 107762542051396) (lf 3154485265) (lf 3154485265)) (lf 972895731106496662) (lf 3342661)) (node (node (lf 47830836387863) (lf 8264925065921484406828) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 118756651761676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17181712604) (lf 810742501865848876)) (node (node (lf 103914386137229) (lf 7896125297933001785398) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 135253084520516) (lf 4362592287) (lf 4362592287)) (lf 15906726059) (lf 94567664025616)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 117653516222536) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 134155988795496) (lf 140750441922748) (lf 140750441922748)) (lf 2097388)) (node (node (lf 84122371432581) (lf 6641584557038233780252) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160357) (lf 882790749182656534) (lf 128105521160357) (lf 128105521160357)) (lf 1062970472097464516) (lf 3424537)) (node (node (lf 1140973581) (lf 100066161770526) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 1062977065811017832) (lf 31339638579221) (lf 31339638579221)) (lf 6510288969) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 112161729380396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 140747018715150) (lf 3825541145) (lf 3825541145)) (lf 1876069) (lf 13691543628))) (node (node (node (lf 4630618117) (lf 711652309645639704) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 10402988040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163408068740) (lf 7231952430489609371686) (lf 112163408068740) (lf 112163408068740)) (lf 16443539636)) (node (node (lf 7453250302387237781643) (lf 7527082315773431414812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 747687708499165220) (lf 3020251149) (lf 3020251149)) (lf 5839167571) (lf 3326245)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 134149546344456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810587) (lf 3342703)) (node (node (lf 10330428896601853558792) (lf 918829987132964910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558540946620442) (lf 101166076067876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15906676901) (lf 7526974222785304559632))) (node (node (node (lf 1006706695) (lf 7084360455804573614104) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 747682759690207244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 1153055657374416952) (lf 48933703852103) (lf 48933703852103)) (lf 7852597337)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154436111) (lf 1044926383417786406) (lf 3154436111) (lf 3154436111)) (lf 65426780905495) (lf 3359035)) (node (node (lf 86321931657349) (lf 918826688061177896) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 891787498379329544) (lf 105015777091751) (lf 105015777091751)) (lf 6510338135) (lf 10940022812)) (node (node (lf 7969822186296669536392) (lf 12080185396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 12348686392) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 756683907067609104))) (node (node (node (lf 13355835527) (lf 112160387203096) (lf 13355835527) (lf 13355835527)) (node (lf 2751766537) (lf 85221681512462) (lf 2751766537) (lf 2751766537)) (node (lf 1679563) (lf 9003056061838852423768) (lf 1679563) (lf 1679563)) (lf 3350935)) (node (node (lf 9731956875) (lf 774706002963824670) (lf 9731956875) (lf 9731956875)) (node (lf 4362444841) (lf 107762542297156) (lf 4362444841) (lf 4362444841)) (lf 1777753) (lf 3293511)) (node (node (lf 87421443301523) (lf 810742495758942252) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813353) (lf 17181016076) (lf 31339772813353) (lf 31339772813353)) (lf 876647) (lf 107213927022636)) (node (node (lf 990895282651873420) (lf 123157516910646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 127556637229126) (lf 12953575607) (lf 12953575607)) (lf 13429720636300764741676) (lf 7527055287578597376016)))) (node (node (node (node (lf 1597575) (lf 9664266256) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 14362001480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 135255768875116) (lf 581699) (lf 581699)) (lf 16577896691)) (node (node (lf 6198790635083801870468) (lf 6641602571436743295004) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468516) (lf 1098963531296833558) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8707854107422429315212) (lf 3440925)) (node (node (lf 5435957263) (lf 7896071241543333707806) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 135250333057134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123709622509721) (lf 3211625)) (node (node (lf 7896026205551422750854) (lf 98967723868206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 9933013012) (lf 106115288719513) (lf 106115288719513)) (lf 7047258149) (lf 6198790635077291409424))) (node (node (node (lf 9463472261) (lf 92369177608216) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 882790748243132424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7969876236634862157862) (lf 1630279) (lf 1630279)) (lf 16577880247)) (node (node (lf 42334217707533) (lf 100066027552796) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 972867689868099620) (lf 59926403915789) (lf 59926403915789)) (lf 1089988771729391762) (lf 3309863)) (node (node (lf 12013723795) (lf 774711500521963560) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7305658325498614562824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 120960373571738) (lf 3424633)) (node (node (lf 84122774184073) (lf 123156980039726) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 129753378816036) (lf 1548443) (lf 1548443)) (lf 9003074085041038983332) (lf 6346391609265000529936))) (node (node (node (lf 1543626759) (lf 7084369463003828371480) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 85221547048972) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 972885277557784644) (lf 48933166964745) (lf 48933166964745)) (lf 1693418338862694456)) (node (node (lf 112711552966797) (lf 6715371534432717832222) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 140748629696550) (lf 96218744414351) (lf 96218744414351)) (lf 119311441748167) (lf 3440961)) (node (node (lf 6641530511650192507012) (lf 11274977320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 1098953083654373384) (lf 135801968418983) (lf 135801968418983)) (lf 12986944728738600517712) (lf 819747502097350696)) (node (node (lf 253979) (lf 117659824472116) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 12348932152) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 6641602564839673528336))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 747682760227078164) (lf 57727112224777) (lf 57727112224777)) (lf 1679437) (lf 3178761)) (node (node (lf 10671497359) (lf 783713201413275678) (lf 10671497359) (lf 10671497359)) (node (lf 1369119578441187344) (lf 108862053679174) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 48934106603545) (lf 3211601)) (node (node (lf 100615985504407) (lf 7084369473998944649260) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 8707691942095406694412) (lf 35737953558553) (lf 35737953558553)) (lf 1990885) (lf 810743601377476654)) (node (node (lf 10551960982613777399830) (lf 12885491776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 14496235600) (lf 12819292335) (lf 12819292335)) (lf 15906676941) (lf 6715425569931664982032))))) (node (node (node (node (node (lf 90117) (lf 819734301850910736) (lf 90117) (lf 90117)) (node (lf 87421510402190) (lf 12885590080) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564831) (lf 2097232) (lf 1564831) (lf 1564831)) (lf 1648378493627318318)) (node (node (lf 79791760605864921497911300) (lf 7084261378811794538524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 972862741596012564) (lf 101716168335525) (lf 101716168335525)) (lf 100344827939109294114947140) (lf 3195149)) (node (node (lf 96217938911367) (lf 7084360459103108497438) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 127553751547984) (lf 12148170899) (lf 12148170899)) (lf 5973401625) (lf 3359063)) (node (node (lf 100615985488019) (lf 8265006130714777223212) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 9530114062) (lf 35737953542185) (lf 35737953542185)) (lf 1892547) (lf 11678277678))) (node (node (node (lf 7158066364012550996100) (lf 117657408552976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 1008923970718318676) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 17181884534) (lf 1613893) (lf 1613893)) (lf 2007157)) (node (node (lf 756688309946753156) (lf 7895981168451274506268) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11611234443) (lf 13288824902) (lf 11611234443) (lf 11611234443)) (lf 1654926) (lf 3490079)) (node (node (lf 79724190736521) (lf 918821191039942686) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 91268592222216) (lf 103916265447589) (lf 103916265447589)) (lf 778333) (lf 3244397)) (node (node (lf 31337759301641) (lf 7527136368864564609070) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 1153055654958497812) (lf 106115288604825) (lf 106115288604825)) (lf 6778560549) (lf 5829873768000938803216))) (node (node (node (lf 11074117765) (lf 7527046284777389129752) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1098963530357309448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 1044936275599687736) (lf 15503909063) (lf 15503909063)) (lf 1112522164304265398)) (node (node (lf 112709673787531) (lf 918820090991411228) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 1098968479434702884) (lf 846771849111306380) (lf 846771849111306380)) (lf 102762974726248130400632900) (lf 3309873)) (node (node (lf 46731190542357) (lf 810740296735686696) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 828737103596027912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241820749) (lf 3416479)) (node (node (lf 101715094446217) (lf 864790089333997620) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 118758396592166) (lf 1466523) (lf 1466523)) (lf 7047274535) (lf 7526983229984559317008))) (node (node (node (lf 4765048839) (lf 8265006119719660945432) (lf 4765048839) (lf 4765048839)) (node (lf 3825541159) (lf 1098963530625744908) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745221) (lf 9076770969544670511172) (lf 57730333745221) (lf 57730333745221)) (lf 17181884606)) (node (node (lf 7527046286980775231620) (lf 92369580261406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465350049934) (lf 101165472530488) (lf 104465350049934) (lf 104465350049934)) (lf 118211661586583) (lf 3195205)) (node (node (lf 810733705035423876) (lf 7527055302971760164908) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925158) (lf 78074720927756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401323098192) (lf 11275624488)) (node (node (lf 10478164998020038606868) (lf 105565330604086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 118760409858116) (lf 1564735) (lf 1564735)) (lf 15638241449) (lf 774698306382430224)))) (node (node (node (node (lf 1138821) (lf 7527136352371890192400) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 112155823800392) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 134154915053656) (lf 106115624304824) (lf 106115624304824)) (lf 17181802728)) (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 10403102742) (lf 128105521160359) (lf 128105521160359)) (lf 130306960629957) (lf 3277077)) (node (node (lf 6420178585566483398790) (lf 7084369466302363254814) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 135250333057104) (lf 16308920467) (lf 16308920467)) (lf 5973385289) (lf 3408225)) (node (node (lf 118208171532423) (lf 11543314476) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 17181032462) (lf 3825639449) (lf 3825639449)) (lf 1990851) (lf 12886237248))) (node (node (node (lf 2483101701) (lf 8264843990133075312664) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 698134917183275016) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 8560118002699601379364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443654324)) (node (node (lf 11476770955) (lf 95667980976156) (lf 11476770955) (lf 11476770955)) (node (lf 15771984011) (lf 15838961772) (lf 15771984011) (lf 15771984011)) (lf 53331750363153) (lf 3227941)) (node (node (lf 9731948684) (lf 10603888670) (lf 9731948684) (lf 9731948684)) (node (lf 103915996881045) (lf 9127460872) (lf 103915996881045) (lf 103915996881045)) (lf 680011) (lf 3211631)) (node (node (lf 48929945329673) (lf 918829986596061230) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845361676440) (lf 135249997512726) (lf 864792845361676440) (lf 864792845361676440)) (lf 15638241445) (lf 6641530507245635469328))) (node (node (node (lf 13221798021) (lf 7084333434206809341976) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 698140415009931276) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166964805) (lf 972878681964478520) (lf 48933166964805) (lf 48933166964805)) (lf 7986815065)) (node (node (lf 112709673787525) (lf 112160655638556) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 891803996086911014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254343) (lf 3408183)) (node (node (lf 86321931657363) (lf 8264961092519480180776) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 7969876220142187741192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101304989) (lf 10939990040)) (node (node (lf 828746454143238280) (lf 105565196386356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 134151559610406) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 6346436645261274316816))) (node (node (node (lf 13355786375) (lf 963853888912949272) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 747682759824424974) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 1108004263508508752) (lf 48933703852041) (lf 48933703852041)) (lf 2105537)) (node (node (lf 9961448974183116652550) (lf 7084324430306089467934) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362461225) (lf 972885282054144068) (lf 4362461225) (lf 4362461225)) (lf 1108004270019068054) (lf 3162439)) (node (node (lf 47832447000599) (lf 95669054717996) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 127552744914956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17181712600) (lf 810742495423397932)) (node (node (lf 846763051944411276) (lf 112162400469046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 17181474884) (lf 4228309039) (lf 4228309039)) (lf 129758144315562) (lf 6715398548333900709904)))) (node (node (node (node (lf 1138823) (lf 918813493921644560) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 123151745450056) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 135255500439656) (lf 140750441922744) (lf 140750441922744)) (lf 2097384)) (node (node (lf 92918464454789) (lf 756690504137375772) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 891797948437413910) (lf 128104447385737) (lf 128104447385737)) (lf 990904631520952460) (lf 3490073)) (node (node (lf 44531361898509) (lf 864777994706092062) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 127553751597160) (lf 31339638464533) (lf 31339638464533)) (lf 53332287234073) (lf 3539297)) (node (node (lf 7896026205551489900690) (lf 11543412780) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 91269397528596) (lf 106115288719541) (lf 106115288719541)) (lf 7315726437) (lf 1335380))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 738675560167014408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 828753596270444582) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023543)) (node (node (lf 1155085) (lf 810733700471226396) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 828752501791981604) (lf 3020201997) (lf 3020201997)) (lf 16309215443) (lf 3162407)) (node (node (lf 10134659219) (lf 6420241649148895789096) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 135249057988616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728715) (lf 3252619)) (node (node (lf 10330573028832560988180) (lf 112161863598126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 11006509092) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 702640712344371216))) (node (node (node (lf 1543577607) (lf 810731500642664472) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 828747552983023628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 1153056756886061112) (lf 57729796874311) (lf 57729796874311)) (lf 7852597305)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1062940781927301158) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151174) (lf 3350935)) (node (node (lf 99516339658901) (lf 963862685005971496) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 1153030365385375752) (lf 101717107859607) (lf 101717107859607)) (lf 6510338079) (lf 10940039198)) (node (node (lf 972878684850667656) (lf 112162266251316) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 118759604551736) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 756683907872915472))) (node (node (node (lf 11208417415) (lf 1008889885857841176) (lf 11208417415) (lf 11208417415)) (node (lf 7046766629) (lf 698140415546802196) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 1153055660595642472) (lf 15772262603) (lf 15772262603)) (lf 3449251)) (node (node (lf 87420906365063) (lf 7895981169550786134046) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020234769) (lf 1098986071620747332) (lf 3020234769) (lf 3020234769)) (lf 53332287348821) (lf 3342663)) (node (node (lf 100615582834835) (lf 7527082324569524437036) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 6789140486433576091660) (lf 31339772813337) (lf 31339772813337)) (lf 106994141370981130044981282) (lf 918828892922937388)) (node (node (lf 8117414155484147122316) (lf 918839882200711232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 134153707094086) (lf 12953575599) (lf 12953575599)) (lf 15906726093) (lf 783705505637187600)))) (node (node (node (node (lf 1204363) (lf 112159850332176) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 15033172040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 16509747310) (lf 1614019) (lf 1614019)) (lf 16443662515)) (node (node (lf 684626317392527492) (lf 7084324429206577840156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044928033423917192) (lf 11007123492) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1062970472097415308) (lf 3522845)) (node (node (lf 1140957193) (lf 8265006123018195828766) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 76974940848136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15034163414) (lf 3309929)) (node (node (lf 1253401) (lf 7084369475098456277038) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 134150351650836) (lf 101717107875993) (lf 101717107875993)) (lf 7315693637) (lf 6420151563962208682000))) (node (node (node (lf 10000343173) (lf 6420241640352802766872) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 85221278613512) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 91266847735846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 135805995245751)) (node (node (lf 42334217805837) (lf 7527136358968959959068) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 972867687720615972) (lf 95119232770189) (lf 95119232770189)) (lf 64327403610181) (lf 3326247)) (node (node (lf 14161207443) (lf 8264916056523206393896) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 747672310303211528) (lf 1499191) (lf 1499191)) (lf 1810525) (lf 3449251)) (node (node (lf 101715094462613) (lf 7084369478396991160372) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 135250937036836) (lf 1564851) (lf 1564851)) (lf 1892455) (lf 6420178585559972954128))) (node (node (node (lf 2617368583) (lf 8264961083723387158552) (lf 2617368583) (lf 2617368583)) (node (lf 2751782949) (lf 972862741059141644) (lf 2751782949) (lf 2751782949)) (node (lf 57729259986953) (lf 1044942872669454404) (lf 57729259986953) (lf 57729259986953)) (lf 1693418338057388088)) (node (node (lf 6346382602072256233604) (lf 7084306415907579953182) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 882806692436803640) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804250415303) (lf 3506497)) (node (node (lf 702645114753925252) (lf 8265105207707556298792) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418967) (lf 140746615816200) (lf 135801968418967) (lf 135801968418967)) (lf 12986944728738600517712) (lf 92369916067880)) (node (node (lf 1286299) (lf 123157382692916) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 134152767569976) (lf 12953559197) (lf 12953559197)) (lf 15503777959) (lf 6715389541134645952528))) (node (node (node (lf 40133315338247) (lf 123155503644696) (lf 40133315338247) (lf 40133315338247)) (node (lf 3825541129) (lf 828747553519894548) (lf 3825541129) (lf 3825541129)) (lf 59928820162629) (lf 3211529)) (node (node (lf 11745239183) (lf 7527055295275178770462) (lf 11745239183) (lf 11745239183)) (node (lf 1369129474180055056) (lf 1044943975603830854) (lf 1369129474180055056) (lf 1369129474180055056)) (lf 53332287348809) (lf 3244369)) (node (node (lf 118208171548823) (lf 7527091331768779194412) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543159) (lf 7969876222341210996748) (lf 4362543159) (lf 4362543159)) (lf 1876163) (lf 878307492130979886)) (node (node (lf 10551960982613777399822) (lf 918839882737614912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 15570108496) (lf 12819292319) (lf 12819292319)) (lf 15906676909) (lf 7084360451406527102992))))) (node (node (node (node (node (lf 90119) (lf 819734302656217104) (lf 90119) (lf 90119)) (node (lf 104464276209814) (lf 8265105220901695832128) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 127557845188696) (lf 1581121) (lf 1581121)) (lf 201218077835310)) (node (node (lf 79791760605869319544422404) (lf 7526983236581629083676) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 1044920335634071572) (lf 92919941079177) (lf 92919941079177)) (lf 100344237589254090412032012) (lf 3244301)) (node (node (lf 10671480967) (lf 810734799177547806) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 129752774836304) (lf 16308936883) (lf 16308936883)) (lf 53332287332425) (lf 3424599)) (node (node (lf 118208171532435) (lf 105564659515436) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 118756785979406) (lf 35737953542169) (lf 35737953542169)) (lf 1892515) (lf 12080930868))) (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 14362001492) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 6789149506826970382372) (lf 46734412161093) (lf 46734412161093)) (lf 7852433461)) (node (node (lf 1138699) (lf 94568469331996) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 1269840) (lf 15772000427) (lf 15772000427)) (lf 1622158) (lf 3522847)) (node (node (lf 79724123619464) (lf 7896125284738862252062) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 101164197019656) (lf 101716973625493) (lf 101716973625493)) (lf 761939) (lf 3309933)) (node (node (lf 48929945346057) (lf 864786791604420654) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992488) (lf 101165136543766) (lf 864792845495992488) (lf 864792845495992488)) (lf 15906709733) (lf 6198808649475800924176))) (node (node (node (lf 13221601413) (lf 7895981166252251250712) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 1107970729612066824) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 1062950674377605176) (lf 14430036103) (lf 14430036103)) (lf 7986913385)) (node (node (lf 95118293049483) (lf 85767544700956) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 1107975678689460260) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 102762974726248130400632852) (lf 3391797)) (node (node (lf 46732801155093) (lf 8264952085320225423400) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 7969822176946659196936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241820701) (lf 3383707)) (node (node (lf 119307280490633) (lf 7527136372163099492404) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 127554489745446) (lf 1400987) (lf 1400987)) (lf 7986864231) (lf 711647911599128592))) (node (node (node (lf 9597689991) (lf 105563317338136) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 1107970729880502284) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 140750776565830) (lf 48933166948361) (lf 48933166948361)) (lf 2097342)) (node (node (lf 7527046286980976582788) (lf 6420241643651337650206) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154485289) (lf 140749837656120) (lf 3154485289) (lf 3154485289)) (lf 135804116066455) (lf 3227973)) (node (node (lf 1237015) (lf 783720898799976492) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 101164465455116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140752589652184) (lf 783720904101576748)) (node (node (lf 10478164998020038606860) (lf 963870381587365942) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 127556503011396) (lf 4362592311) (lf 4362592311)) (lf 128108541542568) (lf 7895981161854204739600)))) (node (node (node (node (lf 1204357) (lf 864770298930003984) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1008918473160097864) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 135254426697816) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17181802728)) (node (node (lf 92918464454791) (lf 6346436651858344083484) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 738675561106538518) (lf 128104447402121) (lf 128104447402121)) (lf 130305886822541) (lf 3162391)) (node (node (lf 1187857) (lf 819741998432305182) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 17181139024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 48933972287513) (lf 3440993)) (node (node (lf 118209782210711) (lf 918828887621337132) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543145) (lf 1153012773601722382) (lf 4362543145) (lf 4362543145)) (lf 1990819) (lf 112163272884296))) (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 698136016694919176) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 8707691955289546227748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 134706416615604)) (node (node (lf 11476787339) (lf 6715425576528734748700) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 1269870) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1513254010118275088) (lf 3260709)) (node (node (lf 9731948680) (lf 8265105202209998159902) (lf 9731948680) (lf 9731948680)) (node (lf 134702322458773) (lf 118756383326216) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3244399)) (node (node (lf 48932092846101) (lf 1008901980485648430) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 17181098006) (lf 499763) (lf 499763)) (lf 16443613413) (lf 7084252365015470014480))) (node (node (node (lf 7231862348606289805445) (lf 95667712540696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 10403020812) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9002983986652628320312) (lf 57729259987013) (lf 57729259987013)) (lf 7986815033)) (node (node (lf 95118293082253) (lf 1008892084881096732) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 91269867634726) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 48934106488855) (lf 3424567)) (node (node (lf 99516071190675) (lf 8265006128515753967656) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 8560172030501967134728) (lf 101717107957927) (lf 101717107957927)) (lf 14832738461) (lf 878297595318222876)) (node (node (lf 972861642219094152) (lf 918833285130944564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 135251071254566) (lf 4362575917) (lf 4362575917)) (lf 7986798631) (lf 6641584550441164013584))) (node (node (node (lf 10134610055) (lf 1008889885857742872) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 882790748645785614) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1099005860212703312) (lf 57729796874249) (lf 57729796874249)) (lf 17248821441)) (node (node (lf 87420906365067) (lf 774706002158518302) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154452497) (lf 1044942876092203076) (lf 3154452497) (lf 3154452497)) (lf 1108004270018969750) (lf 3211591)) (node (node (lf 47832447049751) (lf 6715425585324827770924) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 129751768203276) (lf 1515577) (lf 1515577)) (lf 843877) (lf 864785697394393132)) (node (node (lf 990878240020267148) (lf 12214501430) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 13288210502) (lf 4228309023) (lf 4228309023)) (lf 1941613) (lf 7084333429808762830864)))) (node (node (node (node (lf 1204359) (lf 79170474934288) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 688200) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 17181769832) (lf 140750441906360) (lf 140750441906360)) (lf 17181802728)) (node (node (lf 92919001325701) (lf 8264898035527627112476) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 85222218137622) (lf 128105521160329) (lf 128105521160329)) (lf 1062962225558880396) (lf 3375389)) (node (node (lf 1140973577) (lf 7527136360068471586846) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864357) (lf 129752774852716) (lf 64325255864357) (lf 64325255864357)) (lf 6510288921) (lf 3162467)) (node (node (lf 7896026202252887867526) (lf 117659287601196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 107762072190996) (lf 101717107974313) (lf 101717107974313)) (lf 7852597349) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 756688305114120216) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 747682759421771784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125357547602052) (lf 7969822193439333613606) (lf 125357547602052) (lf 125357547602052)) (lf 7986667575)) (node (node (lf 24740957921293) (lf 8264952078723155656732) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234853) (lf 882795697320525860) (lf 7315234853) (lf 7315234853)) (lf 14430134419) (lf 3211559)) (node (node (lf 12013707411) (lf 774711499716657192) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9002749773083725561864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728667) (lf 3375481)) (node (node (lf 10330573028832560988168) (lf 11677630510) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548467) (lf 118758262374436) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 8264952076524132401176) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 882790748511567884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 891820483728162884) (lf 44535120453641) (lf 44535120453641)) (lf 7852466233)) (node (node (lf 112710479093893) (lf 6346436652957855711262) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468943) (lf 91269867880486) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215151126) (lf 3375425)) (node (node (lf 99516071190661) (lf 1008898681950765096) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 972852292208951304) (lf 135802102669479) (lf 135802102669479)) (lf 6376054815) (lf 774711505823563816)) (node (node (lf 972878684850651272) (lf 1008905279020630068) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 127555697705016) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 10201235480) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 10403086356) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925323) (lf 1153056760107286632) (lf 1925323) (lf 1925323)) (lf 3547567)) (node (node (lf 9731956871) (lf 94568603549726) (lf 9731956871) (lf 9731956871)) (node (lf 4362444817) (lf 1107993270875504708) (lf 4362444817) (lf 4362444817)) (lf 48934106603593) (lf 3391821)) (node (node (lf 118207768879251) (lf 810742496564248620) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 738667310071709708) (lf 3825655861) (lf 3825655861)) (lf 1892581) (lf 918841537910636588)) (node (node (lf 10551816850382935736334) (lf 105558754000960) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 135253218738246) (lf 12953575583) (lf 12953575583)) (lf 15906726061) (lf 8264925050528321617936)))) (node (node (node (node (lf 1335435) (lf 963849490866536464) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 13690896460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 2097262) (lf 1630403) (lf 1630403)) (lf 16577880275)) (node (node (lf 756683911430455428) (lf 774704902646890524) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 11141341222) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 13624729743) (lf 3359007)) (node (node (lf 44531361882121) (lf 105563719991326) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 7969624018563054534664) (lf 101716973740197) (lf 101716973740197)) (lf 123159866687640) (lf 3342697)) (node (node (lf 13745439023113) (lf 819750794525327406) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703145) (lf 135249863294996) (lf 106115288703145) (lf 106115288703145)) (lf 7315693605) (lf 6715299469142098378768))) (node (node (node (lf 11074084997) (lf 6641602569237720039448) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 1044920334828765192) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 140748629327910) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577781975)) (node (node (lf 81000834017446539126980612) (lf 864776895999770652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1044925283906158628) (lf 130303739125925) (lf 130303739125925)) (lf 48933972254741) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9002758780282980319240) (lf 31339772698647) (lf 31339772698647)) (lf 6510321749) (lf 3539321)) (node (node (lf 101715094462601) (lf 819754093060210740) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564843) (lf 17181212708) (lf 1564843) (lf 1564843)) (lf 7449944167) (lf 6641539514444890226704))) (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 1044920335097200652) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 140750642348100) (lf 48933703852101) (lf 48933703852101)) (lf 17249001663)) (node (node (lf 7526974222789667537028) (lf 756691603649003550) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104465350082726) (lf 891813891691561016) (lf 104465350082726) (lf 104465350082726)) (lf 119311441649815) (lf 3522881)) (node (node (lf 810733705035423890) (lf 117659019165736) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802505322663) (lf 8560262102494514708488) (lf 135802505322663) (lf 135802505322663)) (lf 1585320401457348696) (lf 918826693899681832)) (node (node (lf 1302683) (lf 864791188845625398) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 135252279214136) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 7084324422609508073488))) (node (node (node (lf 40133852274697) (lf 6346391615862070296604) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046897705) (lf 882790749048438804) (lf 7046897705) (lf 7046897705)) (lf 44535388872717) (lf 3227913)) (node (node (lf 96217938911371) (lf 783713202218582046) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 1062958374113345606) (lf 1466419) (lf 1466419)) (lf 6510288983) (lf 3375445)) (node (node (lf 100615582834823) (lf 100067101294636) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 972854491232206860) (lf 31339772715033) (lf 31339772715033)) (lf 1876131) (lf 95668450951214)) (node (node (lf 86441664369572064459407374) (lf 112163071557696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564855) (lf 901200) (lf 1564855) (lf 1564855)) (lf 15906480301) (lf 7527082309176361648144))))) (node (node (node (node (node (lf 548871) (lf 8264961079325340647440) (lf 548871) (lf 548871)) (node (lf 104464276209806) (lf 117660629778496) (lf 104464276209806) (lf 104464276209806)) (node (lf 1441187619047702584) (lf 129756868477016) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 201218077802542)) (node (node (lf 79791760605869320014209030) (lf 711654508668895260) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 85222084165652) (lf 128104447402149) (lf 128104447402149)) (lf 130305886871749) (lf 3162383)) (node (node (lf 11745222791) (lf 8264952079822667284510) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 10402775120) (lf 12282388627) (lf 12282388627)) (lf 6510288981) (lf 3318163)) (node (node (lf 118209782145171) (lf 918828887084433452) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 129751902421006) (lf 4362543157) (lf 4362543157)) (lf 1990891) (lf 864791194952532022))) (node (node (node (lf 872488965) (lf 702645109585575960) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 15033172052) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 8560036937906308562980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443654372)) (node (node (lf 1006739467) (lf 7084333436405832597532) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 14496784472) (lf 11745452171) (lf 11745452171)) (lf 53331750395977) (lf 3178789)) (node (node (lf 79724123619464) (lf 112160789856286) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 107761266884616) (lf 134702591025317) (lf 134702591025317)) (lf 778323) (lf 3342701)) (node (node (lf 48932092846103) (lf 8265006131814288850990) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992472) (lf 108861718052886) (lf 864792845495992472) (lf 864792845495992472)) (lf 16443580645) (lf 6346382602065745772560))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 140747891343368) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 101162452385848) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986913369)) (node (node (lf 86321394720901) (lf 1008892084880998428) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 140748495478820) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 102762974726248130400518164) (lf 3424565)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 7305793433487435923464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755165) (lf 878307490117713936)) (node (node (lf 119309428007061) (lf 864790090139303988) (lf 119309428007061) (lf 119309428007061)) (node (lf 855787295240175770) (lf 129753513033766) (lf 855787295240175770) (lf 855787295240175770)) (lf 7449927751) (lf 8264852992934283558928))) (node (node (node (lf 10134560903) (lf 918817891968155672) (lf 10134560903) (lf 10134560903)) (node (lf 7046766631) (lf 10403037198) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 1044953867785797712) (lf 57729259970569) (lf 57729259970569)) (lf 2015422)) (node (node (lf 1171471) (lf 6641602572536254922782) (lf 1171471) (lf 1171471)) (node (lf 4362461229) (lf 891820488761327684) (lf 4362461229) (lf 4362461229)) (lf 1108004270019068102) (lf 3293509)) (node (node (lf 30238650343447) (lf 7895990184446622285868) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 9395896332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101296856) (lf 878297596391964716)) (node (node (lf 85837127663780156267462668) (lf 12214403126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 134153572876356) (lf 4362592303) (lf 4362592303)) (lf 7449976939) (lf 8264916043329066860560)))) (node (node (node (node (lf 1335429) (lf 8265006115321614434320) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 13690830920) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 17181638744) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1933544)) (node (node (lf 92919001325703) (lf 6420223628153316507676) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 747682760361295894) (lf 101716168319113) (lf 101716168319113)) (lf 130306960629901) (lf 3375385)) (node (node (lf 9346855575561) (lf 7527091324072197799966) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 118757658574936) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 3490145)) (node (node (lf 6715326495144419672198) (lf 7896125292435443646508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 78072708202510) (lf 4362543129) (lf 4362543129)) (lf 8929278100447367282850) (lf 10939433032))) (node (node (node (lf 2483134469) (lf 7084261376612771282968) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 698139315229851656) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358017388738) (lf 9003056033251550101540) (lf 125358017388738) (lf 125358017388738)) (lf 134706416615604)) (node (node (lf 13624270987) (lf 810733699665920028) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 16510050422) (lf 1417261) (lf 1417261)) (lf 1728595) (lf 3309861)) (node (node (lf 9731932296) (lf 117658348077086) (lf 9731932296) (lf 9731932296)) (node (lf 6936804533563976614036) (lf 127552476479496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 3285391)) (node (node (lf 48932092846089) (lf 11677532206) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 91270471270436) (lf 516147) (lf 516147)) (lf 15906676933) (lf 702640711539064848))) (node (node (node (lf 1105927) (lf 6715425574329711493144) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 738675560435449868) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1153049060304551992) (lf 40136939708425) (lf 40136939708425)) (lf 7986683961)) (node (node (lf 112710479126669) (lf 10469670940) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 972868789379727398) (lf 1433647) (lf 1433647)) (lf 65426915254295) (lf 3506487)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 1153029265873731592) (lf 101717107957911) (lf 101717107957911)) (lf 123160135041180) (lf 810737553593761820)) (node (node (lf 972878684850667668) (lf 98961684234292) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575901) (lf 17181229094) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 7084306408210998558736))) (node (node (node (lf 11208351879) (lf 10201137176) (lf 11208351879) (lf 11208351879)) (node (lf 3825541157) (lf 85221681266702) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745161) (lf 1108013059601662032) (lf 57730333745161) (lf 57730333745161)) (lf 3187075)) (node (node (lf 96216999387275) (lf 7527046288075924013086) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461201) (lf 1062957274601717828) (lf 4362461201) (lf 4362461201)) (lf 1108003719927611542) (lf 3227975)) (node (node (lf 84023517546404981246148614) (lf 7084360466799689891884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 135249326424076) (lf 35737953558581) (lf 35737953558581)) (lf 876645) (lf 878307491996762156)) (node (node (lf 990895282651873428) (lf 117659958689846) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 118760544075846) (lf 4228243487) (lf 4228243487)) (lf 1639370194860933164) (lf 783705504831881232)))) (node (node (node (node (lf 1335431) (lf 1008885487811231760) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1008923970718318664) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 134156257230956) (lf 565315) (lf 565315)) (lf 1990771)) (node (node (lf 92919001391241) (lf 6420241642551826022428) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 85222218383382) (lf 828755251310133384) (lf 828755251310133384)) (lf 1062970472097464460) (lf 3391773)) (node (node (lf 44531361898505) (lf 864777995511398430) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 134150821412974) (lf 64324987297813) (lf 64324987297813)) (lf 5973286937) (lf 3178857)) (node (node (lf 7896026205551489900678) (lf 123156845821996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 118757188632596) (lf 101717107974297) (lf 101717107974297)) (lf 7047258181) (lf 15033983072))) (node (node (node (lf 4630814725) (lf 8264898033328603856920) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 828747552714588168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 8560118003799113007142) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577880279)) (node (node (lf 42333143965709) (lf 98966515908636) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234829) (lf 891802896575283236) (lf 7315234829) (lf 7315234829)) (lf 16309182611) (lf 3227943)) (node (node (lf 14161191059) (lf 7527046293573482151976) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7231871349203642138632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1663131) (lf 3408249)) (node (node (lf 10330573028832560971784) (lf 117659421818926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548459) (lf 127554355527716) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 6198817656675055681552))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 891797947766325260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1153030369411907652) (lf 57730333745223) (lf 57730333745223)) (lf 7047159865)) (node (node (lf 112711552835717) (lf 6420223629252828135454) (lf 112711552835717) (lf 112711552835717)) (node (lf 25841409253391) (lf 1098969578946330662) (lf 25841409253391) (lf 25841409253391)) (lf 103367511432038939215052822) (lf 3408193)) (node (node (lf 99516339626117) (lf 11274879016) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 1044909887320621064) (lf 135802102669463) (lf 135802102669463)) (lf 1843297) (lf 878296496611885096)) (node (node (lf 237595) (lf 12080283700) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 129754720993336) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 6420241635954756255760))) (node (node (node (lf 13356032135) (lf 8265105198911463276568) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 738675560972320788) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663115) (lf 1153056760912593012) (lf 1663115) (lf 1663115)) (lf 3383707)) (node (node (lf 96217938927759) (lf 7084333437505344225310) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362412049) (lf 140750642962500) (lf 4362412049) (lf 4362412049)) (lf 5973401685) (lf 3178833)) (node (node (lf 87421443301511) (lf 98967589650476) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 7969822179145682452492) (lf 35737953558569) (lf 35737953558569)) (lf 1925349) (lf 11544059948)) (node (node (lf 10551960965571011592206) (lf 1008911876090298432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581247) (lf 17181491270) (lf 1581247) (lf 1581247)) (lf 130307900154029) (lf 95667175669776)))) (node (node (node (node (lf 1597579) (lf 1008885487811330064) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 117661435084876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 135256305746036) (lf 1663171) (lf 1663171)) (lf 16577880243)) (node (node (lf 756688309476966532) (lf 7527046286976412385308) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044936279962452104) (lf 12349300792) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1654982) (lf 3408159)) (node (node (lf 5435957261) (lf 963857187447832606) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 81372987424776) (lf 101716973740181) (lf 101716973740181)) (lf 14564376728) (lf 3178861)) (node (node (lf 31337759301653) (lf 100067235512366) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 17181081620) (lf 106115288703129) (lf 106115288703129)) (lf 7852564549) (lf 684626313029550096))) (node (node (node (lf 13221568645) (lf 6715389545532692463640) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 1062934733338279944) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 7969876246530466807864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781943)) (node (node (lf 86321394720907) (lf 8265006121918684200988) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 1062939682415673380) (lf 130303739125901) (lf 130303739125901)) (lf 64327403610133) (lf 3211569)) (node (node (lf 1220629) (lf 8264925063722461151272) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 7231952413996934955016) (lf 65424767508503) (lf 65424767508503)) (lf 6510321741) (lf 3187075)) (node (node (lf 119307280507017) (lf 8264961099116549947444) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564827) (lf 101166210285606) (lf 1564827) (lf 1564827)) (lf 7986815079) (lf 6715326490739862650896))) (node (node (node (lf 2617434119) (lf 864774696976515096) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 1062934733606715404) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 8560262135479863541828) (lf 57729796874309) (lf 57729796874309)) (lf 2097398)) (node (node (lf 7527046280383705464964) (lf 7895963155152276619294) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218677297294) (lf 101165472284728) (lf 96218677297294) (lf 96218677297294)) (lf 135804250415255) (lf 3547567)) (node (node (lf 810731505810817156) (lf 123156577386536) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 9002983960264349253640) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457348688) (lf 92369916166184)) (node (node (lf 1269907) (lf 7527136373262611120182) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 17181376568) (lf 12685058205) (lf 12685058205)) (lf 13282128667113555558440) (lf 774698305577123856))) (node (node (node (lf 79790579942186610048679940) (lf 6420178592157042720796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 891797948303196180) (lf 7046766601) (lf 7046766601)) (lf 59928820162573) (lf 3293449)) (node (node (lf 10671480971) (lf 7895990176750040891422) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 108862053924934) (lf 3691421747) (lf 3691421747)) (lf 53332287348761) (lf 3391829)) (node (node (lf 118207768879239) (lf 7527136367765052981292) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655849) (lf 8560262104693537964044) (lf 3825655849) (lf 3825655849)) (lf 1925351) (lf 107214061240366)) (node (node (lf 105014031999119) (lf 963875879145603136) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 16375513168) (lf 12819226783) (lf 12819226783)) (lf 1067481769849749676) (lf 98965710602256))))))
set_option maxRecDepth 524288 in
private def p23787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70c6c64d979a3601fa6a6c0751a99365620e807509ca111a390c7410e411cfe23885388d0f1cfc343472d8e661cb26c9c2b70b3612046be4d918d660be2687c20b1a1d363e0e28d8d8076027a6c5c6030d761b4c39840eb8b52344a052c0a501d51b463348568814303ec05043b18e8a1b441d84d898336147a6c3c3f70cd610426b6c20b04ca35b26c2c56d087910ee34086d30de6106421d4d6f838a00ec04d4c8787ee321a40ac063102a35ba6c1c20f198535ae0dc809e902b35ac35d46ef897a205221ac41b08691a2607586890ddd343e12082fb0d67343c3594d598b9e018c6ac462d8baa0a3431646e1806a12f4098842b02de1b84346c73f0d19360619e8242886f106c21b4d7f88e2128a6bec5e70be135ee194815c9ac704c40b74d4d8ba610746a644d188320d042688d6f1ac61bc26bcc41d0b4a10de022843698df10742e88c6e86bb171c21e435986b20d741e34255841e09526bbc5d30c5b16a42f24089865218b2043c087000202226bac35504a935c620b802d0855344e20d8d708dc7344c3714d7383d205826b8c049086935be10585cf0485338e2ea8ce29a3b082c0d1833d1a3a021a6b6c2d1048135ae36986f31a4135a60208cf49acf100c1024d65998a1bb26accd590d75358e38386b89ac3341438b4d5f85a609026aec5870c4d356e20b859f097610aa6acc6d30de610f2684c41d1a11324625e842a96eb106c64845cb8056009c5ba44d18b96134421f4d57810a19fe383867e9aab06fc033809e86d3175c035844686cf0d9c1dd83689aa700e40918d369aa3169c2f24cf7841233da659c3f71965353e0ca8193001a03e404d46898e661a226a6c4dd088d352e0068009031d0ce614a80a0866b0ce41da8334998701dc6614d49880219920cbc3cb079a25da0c9c197002a064a58fcc21177a0c5c5cf4631963e2cc418b8b208c5718c42bc862a9a8f18945014d45894a127c057810a9a8702a406d4d4181fe008a69fc18302720cdc1d3425787f60ffc12b4d3d87f20d8269dc13303211c76369871c8cdf19bc38b421b841200bc15c821a9a7302a40854d378152037a09dc1dd027614e269ac41b0b5e10de24684369a67083c698c5d904ad34be2a485668e7714bc24f46cd8e761b32696c2c5059a0a8c06e420787fe081a0f8c1db03e134ae05480dc9a5307840ed80dc9a4f084415180229a17172c02b843d1a16021a686c0571a19349664383a302b11bae1f9840a8cdf19bc375843c9a47005c2c74d218b9e10f620c843c885f106c2174d1f86020f1a68ec2431a371c5433c4d198ffe18944104d17841a163a68ac0830d531aa4689c7410cf51b0639986c09a23177c12087150e2d343e39f86bc9a1b106421e80831a171bac39f86789a1300fc21a461b8c36189a39cc3cf080d19ce33987388853105c2144d078d4e341639f86ea976f34145e2825b176d34161398267175d340e00280bc9a03082410d4cff80ce026a67ec06500d61282553caaf154e192c5544cfb882e165c22f842899f31a143554cf786261664019821c97070a84056810a96c72d8c08f811117052d8e5b1811916cd33d6099815a81cb100c33240e181c2002c072417987f605e2679c6410cc533c6330835505c533be0ec83ed02ce07e2676c70f0e221b6a102c1dd040933ae29e85050ab1105626a81638e0a1a820aec15d001a058a209c20d007a16d4193828f046d028e20a83b3082502860518009014133a602484308d231cec3484ce78802199a672c5a9085d338e107835305160952670c5990435337e1fe866098df136c2234c6b815a0b640854c4986120f1a621c30106c5193e3278c411886192c624464f98d6319c3278c6e98d7195c3268c6a99bb106c106804b00451ca639f872894e329c429c44338b6e012c21946e78e0e1b9a66dc7410d51333e30c86428d630c3c1d346718ce21ac2058c1e101611a9623884928ceb1a942af86750e251a76667869c99b3095c2ec866699af176412a4cd5841e095a669c139031d3346099818e999f1d143844ccd85420b82103c1dd0212081a665c20f0bb6095a397c66b14111a1639986848d171cbc34547238e661c8a664c54b1195331e30c8626998b1d043714cc38bb60952003c0070002166c2f884290e461ccc37247038e8a1c0a660c6970e151c163398704997f1b9c38386ae9903153464046c78d8e1cec34c4cbd8dc61d0438c4cbb85420b72323cc051822191c6094cb9997219443298bd299732f5432a8c04996f2f6c6058657182132d61ec840a99670e7c6424cb181aa07c2657c21104260f1a656c2a105910c7e0e6831f03a532ae1f28c9299531b5c34bc7430d2d329e11083dd058504ee09d82048d8b1d0c3624ca5883e108429c4ca389ee12c42624ca18962135264fc301193532761e788c899370a841ee83c699330f7c64bc15303dd19de33b870309a9057e0f881ed07be057a64ac3e707ca2672649c2ff068d05e60ee8179040932462d984348e2b1cfc35946dd8cea1b722b9c66f0e2a15ca647c133004532360ee820699171b54644c7450d391a8e38886a2990f0e74642c3d70815320e1ee82c49903076c06c83e103e131fe2c3857f03ba08140bd81790c8507be0ed81ee98fb075c2a083cf03c5158e0ec855307d207e22b0c5630a46158263dc5eb078a14e263cc475093d) (q (ReplayFast.packedGroup 6 0x75a738c33718c70f04162441187ee19b420844f5884a13d46314e6f87e61042736c54b1b8539ae0b5834683cf051c0f34e6981ee3232733c3a3014539961f883931909398e12282da9c1f168c7074d3b837234ea730c5ab007a08d272fcd850302027a72ec1a91c1a1aa40434c8f80da323a72dce0f0236345272cc02b023634547234e578236021a72ac5c31ca716642ef49e5898227926b9c0411ae605846578cd89beb00a42328df49ca3010c11a4e4f86260862726c2710b420c5c03f86a90439388e0238e229ae701046b94e4b808e16d419682369c9301142184e478b32383a722c6c105f1390e2e0845b00561c762cc871c9c830ab41e34e3f805a021271ec5990b7a37ec7074e3b8506330a71cc4dd196d38de01385bd023a1c7638e80829c6b16dc02584349c67136429c414982920872718c479085138be15d83c6887b16f421e4e2d8b4637d2715c5a30852340423c82af1a6d2dd60248b749c530acc17c4df1850e37c2713c49d0a71357e2e48d5e9c4b12b437d867c9c470a442d58607864a08da302c6050ae2181a710c4791c3f168c21449438626250a6a7c5a31a9d1a2e2e38027023a3432239c4730bd5052634581489c3b174c6a84e1b8baa179270cc5db04a5385e034809e9c2b114c2ef4e138df612b2708c1bf19fd32f62148cbd0bbd383e01782b31a01383601a83130439355601e82931aa9090e02f833d0485382e2da82369c130c041fc83649c0f16ac702c5d30bc9380e0ba813c9c03019c0de809e9bff0a4c01e80691be137f62d582349bf7336c38c85de9bf316a46844df7806e168c6fa83130dd219c410e4df5897a10aa6f9c27308c6168c6808cbf085537c62ea85ab1bdf09541298237193e08d26f6c5b7046d37ae01f84309bd300f411846ad80d60272345c68b0d59379e0a983df0a9a07ba6b0c0370b32177c38c8cc519b610a46808479055e354a24dc5c31ac109b62e1826d0415125624a852f093537962e7806305a61bca213c035084d378e2ed80fb04a537862fe860e859b04cc1668d3a9a7f008c0c1810a9a43348467045e9896e187c09e40ab8bd202aa37bc3f108191a26018847d095a1be437b8cc51a0a34fa1aec05d06ba0b543444ddf86020cba6eec5d904a5376e154858e9bb30b841e082a7004604f429984a29baf04f40114dd58a6e12826b2cd6506b902ae05582ac9b5f338423e8dae903b13f4283881c9ba711ec67d4dd199f636be6d784ac884f12f42134dcf87fa0f1a6e6c69718f90d3e1a781949b03017c6c04d618b2e177c38b87151a2110f66b0843c9b9718743214dc9813e00e40954ce1806233824f2c59f0855237646e891f02ce279246ec16b02d22432396c83512a605a446e456f84161adc38a872d0e2e15bc3014dc786020cc26e2c5d10bc9370e1ed81ee902b0cf440a4dc1860604f2615c28d00d20272613c20f004530966138c2b04ce30926dfcd65048136be37d86e49b0b01ac6584d6d807e16a421a4ab7956e14e26a7c47d085134fe6c284289a4332f46784d1d99e2165c01a8719198a10aa435c4fd0a2a21aa688c05b05a2170c1054cf18b2e177a670c47d19f51bce3798cf699b302fc01146f38de61aec1054c2784fa098c6134cb98806323265bc5db088d32c62e984468dc306843704cab826634fa648c06d1a9d1d161348d1c8e870ff4678415f83b6057a3a0c5c31a211cce2c98dae8e5f083c66c4711997232da387c0511ad9134603184d08e0f082467041e38cd21cba0ebc1d703c507d60ec81f483f707640fd443f8a9a32c210fc209043d08661048218843b082410e41e583ae07920f3c1d703cd109e20b8426885b105c216441986de32aa0fec1d903f907e60ec81f883ef07640fb4241883210fa105c20b048108fe105823e8883106422046df88c6324234dc6df0d351b4e388870e8d271c4434946818da61a02378c7070de11bd63a186f48d931d1436446fb8e661bea341c7410d050d7602e835c8673072419c4369883a0da212bc20f04ad086e2ce821a99ef018c6904ce984ee33da672c41b19d132d61f98cb49993106c6724c6b80de31aa25cc549199104f60ef813c855b08441564253841e094a0f5c1db03d507b60ed81ec83e7076c0f94239841a08e211bc20d046d08ce1068232846b083411a4251841e0942218c41b0861111e20e8446861b084c1864421884212e2118c20d0461080e0ee8202840307741004cd780e6335a6cac5d71b29338e0398ce299e70ff46794ccb80ee332a219c41b086536f61e083bd06c536ee0b88022859b03b401142c7858e0edc1664db98a5e128a6dbc5b31a11324601a8c909a23099c6884db5883a136c1b44db38a5e128221bc5af086d327e1fc8c9e9b6301a41448d748d771b4c35d4daf84fa177a6c0c26b1b010d361a683c69b5b11c424b4d1184160b4c6884cd7841e0d7c66b4d619ac2177a6d5c471093d35d61078d749b531c2c37fc7430dfd324620b85971921333e2ec8355199d369e09b85388857105c21542438416090a6c0c20b0b863602698c073041e0d7c6984da58b5a331a6d1c5c1087915be2b785de9987083c6614da1805206ac0424d9f8202008a6afc20b1abd330e1a98cc29adb170c6b64d9d8b2e16f42ef40898c3216cc0444d758bb235d238ec6810e3a177a6cdc71d0d0136662a4873e9b1b) (ReplayFast.packedGroup 6 0x31ec1dc83bf0786183c14585a919622b7c197858f062606a431d8ebb107915ce2a98edc84131dfc1dc83c50592125c2c98aad1dfa14c429b853518f600945278a2b0b3a09c468086a70e2a1ccc1048a5100aa357a104c5e7149e167401282711a021aac39185f119b61c64353868d0eae29742ea828b19aa3c2c5298a4f0412003c00883b9078601242d48a49065e163c18986170ed615cc2e2863914c91d5e2de85df08ce116c2378a5514ae296c0248e39196e332c5248a4b09920cec029819d1ac51cce1dc83c505921ccc3ab8a508eff29342988537092e00fc24c83b9078a0b242c98aad0bce3bf43bf88430b3a086c3558723145f3c2c2f8496385aa044417c4843807e07840ee8ab50902258c49b82d50126042c534477f807e09643bf8ab50902258c169875715611dfe12c803f04e6096c3bf848115da1acc564477f84b6167412c803b0bce00940ed8963113e17c417687270fc219c40488757043e210c0a08a788e9b025454381431085164e2c98aac8d67175412945938a6214dc0f081df19ba126424b803d004a0ee41e282c90bce1acc2c98a551456166c3a68a5104a6176c2ea8a5714ba113c02b827f08791d36132874c8b270adc2c984810b36364c4b1872505a61b9c2148757146a1184566475784a617543074593856e28e43998ac904a6176c2ea8ae715da015c22d859304fe38dc574473385a6099449946b3808e00f40f081df19ba009412c82270eae0adc3bf8a3914fa046c3998ac905a6172402a82f90d66082a399c25903c2077c66e8283050e2b6c57681a90b7a1e043998d9b1cad1e062368ae88eff0adc0ed84810b36364c4b1889f12e61c9416986e7085210b40a38a79145e0a1c2338a848eaf09642f3803d03c2077c66e802514aa28ac3a68a5105060a1c5298a5d08ce16f43998a590e3233146e9474d85a6172402a8d8b0415125e1dc83c5059214dc0ef83bf0a62078424b820d042a33747868023093210743ab874d056e3c045308a5514ae294477f82dd05a629741498a2b089e1dfa3a6c41d0a6214dc24c83c503b60efc52f8b1515de2bf451f82dd15a60b4c3c080bb0e9928fe2e3803104b20a141438a3f1622046c227877380ae1dc60418d9b19e11d5e55583b9078a0b24298853703c2077c24b8cdd09321dcc1068023042a0efc78082dd184e3c4a24bc3b9078a0b240ef83bf03c2125c77e87730eae0b74107802308363c2c20d8a5f160a2bba3abcefd0ee6077c0f087671e26309c58a8abf05a62b4c10780230b061dc41298b1104b21d5a613c7670ee614dc0ef81e108fe2c1c24f82d3083a309c5664f138ece077c0f08a5f14c20b4c528820f0046106c7854efd9e263bf452f4f1385660adc55f4a7194e20b541688ad494e314dc298853514d60b4c53844a1883a1282786c1df03c23c32788c4490f193c3e68d80829e1b08d4106857b00451dd61f484068ee7077c0f087730eea008a785cf0b08fe11ec52a4f0b94b212045744f099e12096c1388a349e132ac41328a329e0f3c1c139826715613c1e55e825b15a1125e29b8531092d3c0e2e08d0c960b11f4582475788362bbc2d182b30062107457e8757051a28fc2278f028ee3107457e841b15de11343b84f0584e637ee6fd87069e07015c72d4f018af6107420d8f01056e1dd4240847f15d13c060ef81db14aa295c527859b046a09641418285050e294c5158a5d005a119c02b85c10bbe1c6c33f8085033606a40ad8a489dff298452f859307720f1416481df077e078452882dd05a61d9c15a8a4f041a33740118a55083a295c031844d0e811d9e0ef81e10ece1d940114efd856a293a119c32704653bee05d81e49df309141cd829c9def17cc2fc858e9deb1fcc28287ee9de71b3436c4ef18422083c16d4eef8a8239ca0c2c1850316008a171c32d05c53bb615382e0831b0fec0c682049dd705ec1024ee987f606241004ee78a823b6a772c5411db633042ae4ee38a823b6c660855e9dc303540f94edf8a6613aa76ec1fb0d3b1a742ae4edb87aa02d40f24b41889211845a04ed9848a0b7a76bc0f5088a129276ac08d02593b4e25884f909893b460a983349d9f025c09742e38b6a08e216fc2e3077a0b7a75bc3df1d6d3b3607d82e09d9701c42234ec98cd23522763c6411d7526f61c3837b137936f61228dbd05b939fe1c38e7e9d8b152c64c439f87ee19b41cf41fd85fe07f2761c14b1d8312d409e4ebf8a5a13aa1cfc3d7073e103a128c06f04a13af66c184a49d7706041b24eb988ee02c275bc15303d53ad628388689d670d4c0398cd09d6301cc1284eaf8a9615a2756c3b707663aae12282dc9d530bfc1ba83189d4f36542524ea58a0e1312751c0fb09453a4e23b8e929d43093469e4e9f8c7218fc74ec5fb0bea163a74dc22106060cba741c3e1019a07ac0a581510116025c6938e829d2b032474a4e99854203ec74bc40105c13a5606080229d2703c40584e9184420a5a747c62b18993a362d7843488331b2431a84189d17092c1b04e898cd215aa0fec3ed0aaa05b431a81fd068e3a1e36686a09d0b332c252470188020b7403782e08d371a6c380473d8dba1cf2741c0cd03d60b2416181510b6208da740c221066139fe31286589cfb110c2c74e7b847a0d1273cc625142939de28c85669ceb17f406882c89cd30ffc7344e738282))) (q (ReplayFast.packedGroup 6 0x77c29881e119ba124c3998f0315cd1cce013873315f217043b94733841a077c0ed81e119c211f469086e90f1a254446185c10d02008c1138e57008e27340a08a7e8e4f28c4141872504fe14dc0ef81db0a62078420e872716021ccc55c820d19ba008c5758493008e338423e8a830dd2230c50581430d02395a399c27f1c7a2c3a393c28314621c943938a9b14620a0c392863b0e4e107413f81df03c2083466e8023008e1d345788a7d0b7a1ccc2ef859515e6001c0f081df19ba369457a864d15b60c9c3154733804e1c6438d8cc50cfe395c119819b03221cca3a6c41d004e09fc3ab87190e36331433f874d19c2395c119819b03222a523abcd9d1b5e2c1a3a6c1df03c2083466e8023008e2a046708a7c8e67077c0f08a8d152a33746708a908e4f09fc7238e591c7a1abc029867f1cae066c0c88a968e4b18ec13f8a5b0e4a1c9c527859900561ccc33f871b0bbe16f453047338d86020c0cd80530e651c9e13f8725083a077c0f0820d19ba008c52a8025008e292439386c30466066c399c19114951c9e33f871b1b3a2982392c1df03c2295c39285c100ae337452a802d0ee11c965278a570e3f015c72146e78a6e127a328c0630e81164e1398e468653136c667428383be07841418329145628e466e8a3304e638f452041a5804e077c0ee8e570106066c0d781a500aa2acc546859315610ca613f800703be0784328864b065233743738da514c62b0c71e8b168dcf09fc5328ac51c7a2c62361c0871cae048452c432995e6369457a4283800e1944325832904fe0a0a194ca431b4a2912141c0070cae1b0c1418cc50e32367432586510652001a361c64b0ca219fc38d8d9d06532c646d28b168483015c120428384fe00b421186df1ab62a7c194811b1cae020c0cd828300aa076c56b8d7b14f10a0e194811b0106015c72b81a50336077c0f0820f0dce0a0c38f8a7f009a1b0a38fc1db03ba1c7a194c1db1492298c194815d033606ec042805314951b9e0ed81dd0236395c041819b034a015c373871f9d6605741948a988dcf29fc6618a728d871074011419183be077426e81908c0708ac16145c584d206bc04244998a6e125e2e9849e88ff16a470d442d823e11f43f04007800e2aaa119c053033a01fa10dc0a7022202f2104c6e30105001e24b800f00220ee41e282c90a6e0efc298853518f6082416e800704b2086c138827f04f610b41e18535149e297452985ab0baa35d4119442d8a6214dc24b853518f60f141df820905ba001c12c821b04e209fc13d842d09320b841dc82c902363c2c15b80fb0fc108ce2c782330c4110b60078011078614d40258abd156617542d48d750b1e3544310421b800e09641e283bf04120b7429885370a6a31ec24b800f00220f0c10d842d08461b0c139826f147a28dc2ea85a91aea163c3108e1d093d10b610d8a2b056e0ee41e282c9077e082417085370a62126451c848101f61d343f0421b878a0efc10482e101f6125c01e8efd0a6214dc01f849907720f1416483bf04120b740038aad03b614d410d86c314aa09cc1378aed15b636c4671833915ea2a4457584eb099e228c4c780b70fc9086e1e283bf0412125c01e8efd0a6214dc01f84990076001c16e82cf004a0ee4164821b149e12043f0811f1765086e12c826f1e16166c2f381db113e17c438f87250e4e1ca437386710c0610b410f85bb0b8a051c12a8a7b06aa2a22003c3c504120b3c24b802507720b24003821b08fe1b0c15a859d1a021aac3918733148200fc57847338d86167415a85e70be21d3401f8f0a88ff0ee41e282c9059e086c29b85310846126423f87330e9b28ac08f8a3a8e6700f454d447f8b3600940ed82b51a021aac35787230dce11fc5308a41090200ec44f89370e9a10b223fc59b0846179c517421b804a11fc10d8a2b007e00f452a8efd149e166c17c8d010d7f336c35f421b856e0be435f872119b6364c10d86c38d86012c01f8a328d8728e401e8ab488ff14dc2988a6114820adc01f849915e2120449b80930fc1001e1e283bf04120b741678497004a001c77e847f0b3a340435586c10c760be2003c3c5077e082416e849707720b2429b81df0a62078466e8499000e18ee090811b14b1001e02381e103be3374167802503ba001c31d87570e660adc17c86bf0d861c8433f8d9300fe29f40cd819d03522a4456d876b86a6352a3abc1e103be33743ab80828c77298457882b7090224dc1138245050625cc4bd837515c5001e0f081df19ba18ec00380870eaf19ec33e8cc50d820be415b8a550b363c2c214400780a6015c0f081df19ba07740cd8757000e06440c7876b06a629fc0d48adc8ed7014c0038e3b0ed613740d481af1505001e2f38a4b000e2a423b5c5e714a62b6c003c2b70902001a3abc05300ae2a1c57f8a97035238ec571463b800a18ec399ca5508c2296231dc2b705f21afc3418f0b017911fe0128efd149e2b0408d82f90d7e1b0c39086830cfe364c55a804914ee185c03f8005017a11fc5d9461783be07740cd81a9033a2acc546859386a6063a104c59315361dfc2c9820904b23c24138827304a6175451e42098efe28c41048593155a179c77e859d04361aac39185f108fe1b0408d82f905a62a747858efd092e003c00883b9078a0b2429b8049093e176c66582530bb62a0429885370a6a) (q (ReplayFast.packedGroup 6 0xc5c3b385a1000e1ebc0378dd4892f14dc24b82590b4a17922d0c0430b410c5e18b8a308ecf2a6c13c8aa88b9716bc2174099837202622d0c5b1058208d218bc5a1153a01a418b8259000e1d9c2e545a1862e098c54f431784b216840e483170fae35d455381c9037a14d46ba84eb0a6e361424f47d78b4206f40e482590a6a1b9c3eb85a5139a3612519c123000d28be01c809e8ecf0b043b345a18b4228ae0048039000d12660ef81e10931168612c809f062f14dc67e41498b420c5c0a44971852238124b1c3c50772076c0f080dd01c2010c162493383be078410780770045230e2d180371a2a340212fc25f0105224e2e4845f04c234823b8c7570ee22ba2420cb071abe2b32409cc8b080d1f9603b8e188faf2aa41338a9c8f5f099413f8ad08e67164c35fc6bf05f11bee1698d911abd19f60038a4d0222046c5338065146102f601b85a3017a383a24cc57b0afa008a05eccbf0851001e05e8499041e1bec0ef81db000e19f412c8289050a1ccc3d78a4f14ba298452a8a53006e166422f8d9d0e32336c10e8ce9061e292401d81608f5f02f424c820f0df6001c33e825905120a1439983b9078a0b0c29b85310926127c08f8285041e1bec29b81df03b607840ee841d0046024c36184a302160b3c409842d08be1eba399ca5915d22c1c5818adf176638f4231844d16022be46da864d161519f600385370a6202f424c820f0df6124c1e281df0772076c0f0867d0e66296458186e7083a386401182cf007a0b0c5d982730b26223449b86ab016e3912399c0bd0932083c29b81df03c21ccc01e87d68e6702f424c80070cfa14dc298820f0df6124c1e283b9077e0b0c3f2802500761b9c70c82cf05c21ccc08f881301f610b2409caed156a204c46186bf0b251cce52e8a5508be1cca409caed04e62ad23f2c53703be07843ebc0230d07107424f467d855e1d9c33e86828ecf00f4786467d841e1bec33e876708be29743d7c2b315791d9e10786fb0cfa077c0f081a50f5e1074011802500761ccc08f82b308fa374455e473383b6293c52e8a611492168c13985bd1a3a367438c8cdb043a051c4494007817a126400385a5051a386a341ca5905662eca33ec67d14a9001623e80048b972a6c1378a9e893302f400383c507720efc0f081dd0b960b0c37c877f05ba042c34182591e0e169424c85e48d070434399868314991cce39987668f5f14dc298853514ae0acc55b477f953a0b4c55647338fae024c49946fb83be078420d803f00451be629b84a28d87204c3d780bb0fbd1a0e1598a9a8cfb0acc55a45cb954a07840ef8cdd0a6e14c4249820d017a00f401185cb149a07840ef820d007a008c66e8aa108fa3c422e5c41d154512b61e283bf03c2077416e810a834b10e437340bd834a1b9a002c449006212b434486f9000a1a0c05e428387420a5a0d2c283034a2aa2206c4610fca172a0d2c733034a0a2c6ba889c834b001c30481a5081a291c57b8461161918ee31d8aeb08c22c0231dc46508d62ba2206c00712c614dc25187330c7610341438a2f04f62a7a206c733196e06941e283b9077e0b0c2068d950ccd103631d8537094619f452682b3081919f61df83c30fbe03ec665864106c910363bf863b17662acc5468ab5034611f471286c2834b001c2d281e103be1074399820f00460f141dc81db0786337402482c3196e258c31d840d107a28ac3bf832f113a36540e88a3310820acc5d98ab9034a29dc33e86170df6209c05d84ac913b0efc333484183b622744b88841028228d654181af14f528ce1dc83c3065e293c5248a5303520c4c4294a2f9c3228b607d87d0945714d41458cc3139b3714275483d877e176e6378666881b001c39983b9078a07840ef8cdd0586258c31d8cb7099210741078023009200942ed840d14b2293c524846b04e2296c6378d4d14ca292c0298131033a08cc726867914c61a346a8816f05160cfc529440d8a6e128c65b81e103be107410780230092337401283b9078610345d98a81056628ac58081ab139a338c1978adf06261f6441e80fb0302332a4e6c271152a08cc33d8cdb1c9e27346bb4a2b84e2176c6a68a9500a606741198e4d0cf62c2466d8d511c9e27361458ade881b32dc0f081df083a083c011804919ba0ee41e1846b081a332c70c828b065e273455c8a8315c20acc0d48313107a06040e849cd877e0f0c6378d4d06c9103607d81e103be10741078023009233742ed840d056625ee3048ac6881b169430485e507720efc1e1828b048a0cbc20687db0fb21f741b78ae492c7182452349518106346c6af47338a6e0f141df81e103ba0b7439984a2918738a455a48a3959a1184564484380aa365c6af47e5997e353a3c6c027005a29523c0c5c71a191dfe138827b15651dce67c80bc8b9709c470742838506077c0f085cb19ba1d5e3ab84670f011d5e51d845f1471172e14181e103ba172c5158a41146628ec15982731c8e047c35586c112c60be451682cf0e6704bc08545cb83be0784237827f08ce11b422d863b15d22c0452c85cb160e2ecc57c841b0566391c35586af0d8219fc17c82d3159a083c71c8023152a01241198a808e4f2c3c6ce8aea8e4b06445484283946209fc141863b0e4a009c39387331e0609fc29b85310a6a2adc71e8afe8e9b2b9c38f8ab48e67009c31d827f0a6e) (ReplayFast.packedGroup 6 0x7845608af10056230c04182af0cf6038c6628e20867f076c0f0833f055e038c23c82091abe384c35b420995622b2401582091c3d0cfe37d8ab111862b220d2c537000e0694193c0710945069618b81a5000e19f40278a57004e020c33c87151baa01bc5658d5f15fd0bee14385a0835704841a940198032348a0b7c429197e3402044c47906b901f619381a91aae1aba012c0250dcd01ee2e786f2804b0024003804500060f141df807b047600946378d4d05ba01f45528461154101f61e183bf04760dac3bf8aaf15160d044ce402580aa0104022802500120c5c31d807d01122a0409080830cf21c546af8a868113011431d8055004a0c5c044867b0cf2331438a8d5f02de37d4587416f8086168c5604089810636840908b0080fb0c5c53e8ae905f604844218af080f7000c555807b02421824586407b80060024003804300f62a7403e8045004a0c5c044816f067e06ac043867b198a336c20d8adb1c5a2aca20dc009000e01140218aab12f60c5c55583270c122bda19fcaeb15722b84194c5a31cb90c9e2d18e0c82df002418b83c503b60efc1458d830fca0b846f187d30f4a050c0a38799072e1f32044c009000e010453a407d801220f203dc0030012001c0218041008a022403d88a3000600240038043008201140128aab0b4a0c5c230863b15022ecc6a683270b462a5456f82330d52383203dc4611556169418b8acd150201ec03e84611962132431d8bb318de35342d18b0b152a04c41938adf1c1a0cfc353868d02dd0c9e1458e04811300240038041008a29f456482fb0112048457442fb83560bec57540898012001c0218045156a010453e8003004a0c5c31d8cb10992174c6378d4d15ea2a4402982330262393433c8af30d1a35440b7828b067e2b6a001c0791556022400184370eae2aa217dc19b033a1c92171c20d0086008a001c003155106466628e3101c5000e0448aab03b6078417d8003004a00b401582e301c60b045d940038112000c17d8191083a0c9c499804515d10c9e00182fb0322106c18b81df03c20c9c66e8bb3160e2b342cc8328864f2b24193805514da04540418a71092d106e18b804f00ee14d20c8c2fb00060c5c0c8841b009e14d60388acd14de0454787870e883706442cb842305f60c5c1938a710836014424b8531822a020a24bc6790cfe1c5438d826d0ecd106e5358b07065301543a0432780f212b4583810d0b7a2b3402a877083230bec00180890322043420e893300860c5c55581db06521c646628cdb064e0384157870717650d4e08a8a6e83230c5c001808905f6107449980410086165c0c883299b3a2c1a17dc00301120c5c1a9841b001201140208043092e04842988597032236746788ac1150e16fc72e8b1915c60d5469982cf06521b9437486c10d0219c417d8087043a10140cd86b0865336744f286df162e0ca439341918012077438c871b198a336c33f842b0106021c029819b0a6a29cc3b58191146914d626886168a63077455a8a7d0b322bc42de85df0e321c6c66d867f19d2021c1198adb03361dac54844d1828a087224bc1210112106c020800906a6000c18b84970106021c02a8053033629e4547819103562b3a24bc0890836010c02283170cfe1c6c24b84d10cfe1c6c18b876689a30c5c33f871b1ca9125e55a8ab10b2e170c2ef441b86a6000c20e8089062e2aac0ef81e11266106c23c848d0242125c29880830cf619e4662871519f62ad4564820d0e1e008c03884d08a63077c0f0804f00aa008c1068ab0892f02241a9841b0242000c20e8933062e125c555848d08f20c5c33d867f198a1c6c67d8e551591106e001841d12660d4c044831703b607840718d29055e043420d87070d5e19fc24bc083087b015454e441b9a52043455581e103b6038c16082af083a24cc18b8ab100aa1bec560435380061074044807915560094016802b005224cc69a8ab514fa16c42d082c104720c9414e432788f2273417140038112000c086812115f22c1c2e083171556076c19382e31a520384012804500860abc55a85991bf50c9e2e08057062e19bc6ce400381120c5c0ef81db03ba0c9c1078003087a2bfc2de841b1b3a1c6c33f8083010e013c029819b1526063c1a98add035235a453f441b862e2aac0ef81e115ce106c0228023092e013c38e443d862e3c0a1aec2af01c50b8e2468ae88007083c18b8aab03be07840008025000600b401580290ade125c1ae84d100de008c20d874d14fa0b04171843d15e5125e29b81db0a6214d40f08ab7092e2b9a2b7c1db03c22bc424b8ac089a3076c0f08a6d14d2125e24682c101c50c9e1938aad0b86015418b82d30add0c9e0448079062e2aac5658ad500ae1c7c55885b10b420b04021829d04720c9c56b843d8b2a10f2044c317000e125c3d7806f0fae02245288acb15aa1a2c5664089862e001c3d7806f092e1f5c4a8806d009e19f42e18a370f1a009c0148a57149613445308a490ca21d142ca8a530112298a51bc007009e19f418b80830cf21c5413682d3062e170c33e8d0d15fd2546003804f0cfa29745688b13004e2542268ca5d14962944532845b09a127362cb84288faf1f5c22d845516051f5e57d846d15f11ebe24b8dd48ecf2b4456a8d9d1591125e00380710df10c5e5558259092e0c5c3d787670b42001c03b8259092e)))) (q (q (ReplayFast.packedGroup 6 0x2bc23a8e4095f716b42d3860a95f319ac2074ae98cd61992135c26b15d22c9257bcca9080d2bd631a84b1082b155420a4aef8a8a2bba579cd39001234aa578c17704052bbe0a181d695db09845df4aeb82fa3a82190c3c106420b12574c27f04ca30da573c263166d2b9674e8a550b1d2b8e2588414864b0c940f54ae199ce17645274adf86020d8250bc067142d2b762128c5895b708140368c8c95b30f740ab80d303d52b5e71781ea840329ec1004acb87ba2b2a56acac500ce063a569c5d10ccd2b465c18d3905912b3e3138336959708b42d383308503002c085425d84ba09d41348bae84bb2c8c12e8b2084d70a041358269165d0a065e2828116452ae61028ab919192a361ee822b02ae0cba3cacacf0f2a2824565839d15192b3e3ca8a0915960e745674acb95961e545048cb5159f257c17689b8959b00340ca425580d20952565c795190e2822560c1891d151f4e2fd87d295230ff456047978a9a36b23cac2f707ba2a4415087950f2e257c11082c50bda17ec2fa800308020922564c3e506f2101a563c40314c52b161818133065d2a4e54989f095870f0419b4ac18c82199a55fc3fb040a0d5c33344738be611ca55ec221058d2ae60b88a7a956f17f41634ab585522952559c53309d12ac61de86669557089c1974aa788020b742ec89e4954718cc6734aa18c66197a54ccd7709292a5e17a8996952b05541974a9392be08f44dc4a9185de26e2546c2a10e0210045468ce6951f019403681cc951b35d465d4a8b8782293a544c1091afd2a1e1098a52950b093c65d4a83854a0f1a540c1771b7529fe53d8c8c94fb010c06f4a7b820a3502338cd7f08e204143384a7987de07ea53bc1071b3d29d60ef8303193503f608180fc94e708ac0aa83348bd30f7c181814f066617a43134a7182ae3b82128c2511d0929be69c80091a6d29b6313833085970f742fd822d059529ae039825294d3189c1994a67829e055c0114a4d83b611c42a68a4d093d29961f4838f102616fa531c72f00de3232530c3fd0ccd297e1e083b7078a292a52ec3c1076e0cc207ec0fd004512860a68022883f107c2504a5b860a188252cc3310666011c11a4a57880204246664a5588ea17aa529c303004529464c182e9134d25ee31f897a949f0b7452382e0949b339c29c85d70c3a13843214a45880218fc31c8a4a83df07bc52281f0949732bc6ed83c694930bbc17a8968862f08ec18b4a4780de0952522c04101bd290e1fe8e9f0ccd29065e28bcd0c8a2f2a51fcb831a72329a51ec401199928ee18283c6947305b40fa4a378af215d4321484190820cda341c41f0d0528d611682c69467204c6774a2b8036065250bc065040527d605682ac863b0c741e349e58806199a4cec7290c0925ee31c858e92a30a94239493386ae081206cc3e101b20b22451c3fb078d21ae110843d065d210e114829e90830f04165483d87be07ba3ebc221053d1f4e1ee822d0f9b0a8416247af84e2396a3d2c66f1d051a262248688864f1134193479984ca210a2e2c0550b891e3629e8ea48eff00dc6f947718b8238523b5c45f1a41126e22f849a895b1544256440d805610323b3c3fd1d8d08ce01482328eaf0f4c739474d87ba3a023a2c2731c791c9e03b8de2869f00bc6a7413982720d3a392c51110d51aa61ea86a88e3f15246d6471d806e387a387c03513c91be60338d3a8de7099c688443f83b610fa1a0c5b106811ba61498e608dcf01dc65b46b187ea3baa354c5471df51a362a3840719523bea345c54107a614542ae8cc11ddd1a061228d3c86bb151c1ae467d87fe04241004671893e14e42eb84e1088d0926124858f060a326a337c0cd1d6d09261248cba8cc3100c29a46519d4e080a30bc1670ac5176e2a885410ab9105620a81f88b9f128c29785648b7f15540b481f88adf0334767456d81ce07ea29ac0f9191912b62798ca0892f0fe4731448b8806198a21ec3c1076a0884162441d87ba318c198441b80de34ca1a5c34b09450f0e2a681f0875f38d424a436b8cea07ea1aec0b703c90d4e28389f4869734e4038849e86931004330434180860b0411c433f890e122c29c4327805a165c2e08327010a19ec33c8cc51a0a10ac27b8240864f170401685970a1e140c6df842a862f0d2c1d7834884af095c102426d80aa09b2171c5170a2a140c50b420b83be0784171419980da0662104c06d021506ae1d1829682df0194519404f8b4605ba001caab0dce000c515806b000e013c00186e700d6001c29b81230945069604d809d03920a6203dc06300f505be01b816e8007000c5184089806e168c680404f83b6078406d85fd01b9000e373853700060c9c003402580e212b2001c025155610dc00183bf0df201c42ed863a804b1b9c0d2802500060c5c555841d126635e402781ab095a043421e8aa1083a24cc0f081df00460834044802d010619e438a8d5f068102260448ac8835710740128933035601540288a6a83571074012893303c2077c0278023041a06940018aab1af20c5c19f408983b6078455882090112230a027c1a500062aac6bc841d004a24cc18b81db03c2013c03a8071035629c419f85a105820a44071847906a600b4041867b0cf2331438a84290ada18241058ad886a72a445648af115b617243a2433f83560d0419f8ae9108200b4787434183b6) (q (ReplayFast.packedGroup 6 0x298c4f2866b0752194411083df03b6100c65789e50cd619c414d8ad30c120c94341843d0c3a29ec0a78619195604f2338c3df03b6100c65789e5052a1a0c3078a7b1b4a0c0c338477b827601ec1ef81db080632bc4f283010c721dec1e38105157e1d1c36cc14f0b071a0c693413b95b201ee103813b07be076c2018caf13ca01ec18083c70b061dec49986d88ef7107c51546d981fe27d42c4857714f606242f44671829e0cda2c1c30113ca18e4330877b072a08065668dba80f7076c03d854d0ce101ee09d83df03b6100c65789e50cc201ec1b6813915c606166d8820482730e3c09c837b0f3904e61bd883f05d2212203dc403191a100c531813b13ca198403d8d371d6e04e41008a1718fe1fdc3e580ff07be076c2018caf13ca0a5c1148683030a17a453d420187be076c6578c2713ea28ec1e386430606160c53d417b82f61e8209cceb70806298c4f286610cd60ea409c863d0c6e080450b83250535196653d830318c50c961ef81db080632bc3418a7b029e17aa100c3df064904e608283df03b632bc61389f514760f1c32183030272160c100407b880604ec4f286330cc2055c03d8ae318fe1e843fb83e70fd2101c36c86730f96089c19a86230a2a19623f4c3cd0fd131fe566813a95c70f7c7758eb715c628dc30d8bca80f7100c03d82048bd7178c304858f0c4e11d456185ea959b0bbc3b7c2f512d505ee17782f5107501ee0ab800d020a03fc4f2866107be07bc0f58d53008a010c03d876f032901ee2018a63027627941ef81db1dd631fc0bd83a1038227d451d864315a6175c5db807b14d313f4288895280f72f0c5968bef17c60bbc227807a9457080c0c4879588ee128a3bdc3df02ae1d1e5838a688027004c515413b9b7e0f7c0ed8403195e2794330866b1972081c1028adb027603fc3a3877b1a7e0c0431c835702ae2c1c3ca8d568ef70f7c0f78acd0edf139439d47478ef61dbc17487469b7f2794330840307be076c3358179040e3bac6f38eb718fe32e451b8d3713ea28ec3138ae3074225820bdc66107be100c65c80ff040a279410381db195e05ec63f8db1146e0ab451d862715c60e846ddc7f70f970b9c17587ca9b6305ec55c8daf8b16160c32149619022253c17982ed12c12b361ef8195159a053c0f54d9f9336200417489788f2b16242bb87951a7d0b5e1f781d905ad366e04b812c87330e64051431b8c4a0c6a6cbc50302d22c442df43f587ea14d216bcc890d920ec40fa82d70685356e6ad89da80fb00b403e4c6b98d60d6200ccd690032163a140c0650502026a0cccc1503312c0e60a8b0286ef0ddc4a5894506de253269ecd3d13b5364e069815182a207aa60ac01b002a042a00fc5ab1829006600c801f021536461d08227012a0a5a186c61f06191b1e1f686c683cf0f4c2a281e681ab15340a880d499f705cc67d4d8b87ea0812466c141119906c60b381b103f1035606a81ec95e329ec578802294ff12c421284c2934f051476940d98bfa036221fc5750b62269a09dc1db195e153421f8471027629fa6bdc2ff07ca330c77983449af3051c5cd4d75844a0a6218dc3d3063633326b4c01d002e042a6b1c63509ee19626adc625144d355e4bd86669a9f0dbc6614d119a9e34444e44d4f870e0dd44f0436386120d8a18cc2ff0631352e12283f91975350618583c6966f08341058023078e0c2c59b48cd828a233269ec36f13e134ee1c28af70ead088e1118095053d34d6106820f05310c6e0a3831a9a53088c06b82c69a4700e406e4d218c82339a68ec4f71cfd34461bd89be892f344424b4d158cd63522688c3c10d0133fe33580a29307260c4cb4b0f961e1a6267ec387080d33ee183868099f3093416d4cf1858a337602182378b5608da667c5ab058d33361e98545028e075a661c3e5080d2b861508ae1197532fe0258dec8d8f05b42aa83471d0e07e21c1c5a70c510dde1bb89bf070627821bbc37106ee272218dc6c7063532de16482c50086382a5eac01d001e0372576caed17a932d602083369797010c020832e959b2f2c56680de995300ec14b4bcb8026002406f4a95844e2a52509c3df10d91e563138ae2873b1e544cb839d13070bd4504439d8f2a260c1ce8bca90db054c5848eb68a2f21b428b850f142521b6439850b10d932966a5809a990b352c67f4983930610046424ca18b56169c19a4c8782120b7a631c14f1d8130de75e82de984f161c2bf86429797265c179895e8bb317643214bb3854e3ae25d7c211041e0b72590ca7716412cde55a858e831306240c1802296430b7c776824d00452c66020804306692c5e582834b162b14bc23b81ee9447143c5114a17942e026a538c54d07be29c2338c67113c92c4e31a8e6a8a7312d429c4aab87be055c5554a7f994a29fa588c6a1161f1a440d94b0d8c4604fc7694b0b8946129423a8e7c96132c1c728832e960f0cbc2da8332960b11c41a54ae387be055c19a804303d52b0637a86ff090a14ac2614a5187f62b02451c301114529265248a5094b3155427c8ae286630cc42d88a5883631a8434881b0934f0a6414f806919a9260e3ca8ae9134e0bbc4c149a795d21e5452489a693070ba44c14b0380da063a574c3f715d12c0669c80091a852bfe201820508e227946ca849e95fb11ec38e44d58c6a12c427b816d09a92be61fb8af8815f) (ReplayFast.packedGroup 6 0x2a3c49e8d3885971edc06f8ad90d060b2c2008a75175e29da165c4f101be053c008807b16060b2c038849f0a6613a439242cb80f6037c0a78011160613c41ef8b831a720b2c0f8852d09d61c92418c5150a0e20c23dbc0df029e1efc07381850271053e56c83df019a03d4078868303d6053c5338d27041a0b0a09cc7bf01be004403d81db0cd604e475b87b7127b10045708c9b0fa6088449e47b781ce34e4032806f05061eda09cc0df15b204e42008a75175e1a0c53b413981be01ec3358557027209642908bf9181228fc032807100de2cb45f78bc308aa3792165cd690d0634e46a282cb12f125f6283892a92f30f7c0ed865d0bae28ec572493d8c360e8476848db9366129c4d748d784422af46538609077a1cbc14d486d878204ea3dbc13902bf057c2b9479585d61f521e1c2ef123d0a0e110828282bf06141f783ed133504e60af813905de0bdc46b415f8f761f0417587b6827323dc17688da81bf004403d83df0cd6037c1dd83e3080204e40af80cf07851d4e2c6857d14d90d16106858d0afa2b3a0afc7bf01ce0f7c0af81531d6e325c6a9852f093e332c2f5886d0ca20db4278834502ca0d4c366c32503ea322436a8407079a24f4175896a8ca315cc2f4c5e911b623dc17288ea8bd70e840ea829d1a9a072a0afc0f101ea039c0af85878d9a1cb20afc7bf0d06155c2b9875314ce20f4297849f199614846048bc30d420b4c47b413981be100403d8c150272379c538854d160a057a09cc0df0cba10041f180e7002201ec1ef866b0aae1efc5378eb703e22c0c296852109d617ac39685150b0e194409c87948d9b25e4366898a92f30b9c494c9af0a262132366c513108d1a8647a82e7120117ae2b9858b1b3e24a447b458b8b16239417787b88b170b9c17a87ba8b0f1b5464482fd0aa607ea17ec4fd125d037e1ef81db195e199c17e80de868b054c75b8d5303990bf61ef80f501e21a0c533883d03d614b429780c7093e008c6ca8dc081bf199c1ef801101be160431b8587149a041c58a8447093d07be2a983e906d5037e008807b07be037c526854d162e07c206fc1ef09e2199c1ef8b15093e365417e81531d6e0734054803901bd0bf61ef8b15093e004434181ef03b632bc073807b0cd61cb4499855307d207ec3508c890d9a1b5417e8d3703d6053c53b81390f2a2b3442442fd8cd607bc39680710cce175c341863307be076c657801100f6002c0ab810b03d600e4021858b0bd60a7c307829b06da369411d833705fa0d143ca897c926724cc17a85070f89162e1d48a8b161107be33383df03b632bc00889f5149a041c08081ef0b1628aa0f7c01107be076c657866713ea2934083810103dd15de4bc8bb70aed07be1ef81ef0a5e1a0c24f8a670bae36540f5864301be011401c84db039a2fe45f18b2d172e2ea40908461033a1e7a515c3050c32299c19b8a7d03d527d6333801100f6106c1ef8557162e3adc0f581f1050214840ab854d165a30245fc8bc316d210c409082d317c611f43f8458787be076c2c389f5147525e64a78a2b0ae60fb440082f312f128ae47582f30f81285e1f283448e5b145439649ab8aa60fa449cc81303f524d61f7857286ff236c1bf890a926723b428588f092530fac2b987c105d223aa491c37b11d11e6661a8c4b187e2ddc5a2803102361e6248fc4ab095226aa1a9c51106a523561f58e7a9093141c3f1483f926a142c49c47bf8a7e14f450e4795879a101c66182f507d21efa3bdc5530aa2247c28589288af7141c4914577830a23540c282f50f6d00462bd8795083e0ff4333877b002218fc31c83df03b632bc18083c70aee053c0118b2110920ab44bd82af1d3a08b441f8acb0c1d20fe1fe866715220e541aa85570a3a1294307806b1aee20fa424c57b108b11d425145778f2a107c1fe86670c7e18e41ef81db195e0c041e3813b072a0d5416f857715063a744bd822d0b1319c419b4577855a15dc117457b83b60f7c1fe8301078e02b4333877b002218fc31c8caf152201ec2bd814f0f96162464f8a8310920064635822d10892126066812e908b0abc2ab851d003217ec30785a9107f1c94027cbc3165a2f8c6038bb517f20994230847b009d1f2e032879d8d06008a2bdc1db07be0ff418083c7015a199c31c8caf027615ec1ab8c9f0f3a07ac41e852f06951e7606680f50d0607cc011852d02791dee18083df02a60e5c09d458980220ff4333863907be076c6578301078e15ec0a785890d062c822c4c3fd0cce18e40ed83df06020f1c65780110af6053c05682ad0b12008c0388c788af70c041ef813b06ae0e54117857b0aee27d4590813d0a5a20f2117c235159d00460ab801101a7128c297883c802300441fe86670c7e18e41ef81db195e08bc74e822b01a60b1a117c3df02ae29c41178d5303d51cb6283885e8ca313f4422422f87be0ff4333830102ae18e4008863f03b601ec3288a4b045e0cdc6d286718b4e183a32ccba917c630145db8bef089a1cb2328c0090016042c063812e8bd30614192c32511ae0b9c46a432585d60bc447241858aa60fa476e407b80f632e209dc3330c321d1a03dc07b02761dec0c2840313ca0f7c0ed8caf064a17a43418a7a8bd30f7c0ed8303029e2b5c5624325864a1a0c32c4325946e17a46d78a7a830b100c4f283df03b632bc0c2840314ae))) (q (q (ReplayFast.packedGroup 6 0x2da43b58bf8855711c424f80710d0618242f182ab0032339c582810b00160662155c473156a0aac08545778aee2d9c08d8b2a8aef047c0908b1a883f30244498bc28493057c3f88670841319ac0088107004a11c424f86830492183c2f985f904120066038865d0bae006431b844687872a441fe84470c7e199a124c471093e01c43048cb10ba617946bb8a910b56169c24a8b011a861004527804107820edc19b420999ce0802083c02508e2127c20189e5020e139410241998c12178c21a8494820f0094238849f13ca03fe2eb8eca809b13f428389fe804b1a0c00885570a9e041c07f804d07ba009424f8c790a6614dc23b81990492339c10484ee84930f7432e863d0c6e32bc74e80190d8608b457982c68333004434185570a9e041c07f804d07ba009424f84770cd6039c28d819919ce2bcc085806f083e0d4c1e1881c8333004434185570a9e041c07f804d07ba009424f84770a6e31e4335865d146e32bc12485570a362bcc20d810b0332107c03283530e4a1e540e9402580e215dc22188d719ce35a46658ad1004a12cc74e48d7888621b430e863717aa3a744b1457780e2111c37385d7004a339c60a817a8493092457043c38f7e25f41e181ee837730245e182d30e890136335801101fe155c08380e1009a339c33383bf0376127c6a2853300da01bc277851b083e034e06983528377305407085570a9e1efc073849d00e2332c713817b1c66107c1a9876f126607bc25584a9123e0b9c4c3417b888e1604210404d8022038433580ff0aae041c2a780e70d0619744368c7911ae18f431b80190afa013420d8a47059e178c114860f1b4a16bc0dd8521074205ec19a41bb8f7e1d141a9893303de1dbc25584a905ea261a026c68301fe1974335801101ce041c2ab854f01c221b463c88d70c7a18dc00c849f0a661efc026860f1b4a16c40dd84e909e214842bb83a1053106ee03681bb05360a641d08ca4809b1a0c07f865d0cd6004407381070aae153c070886d18f2235c31e8637003215f424f85331992178c2d585a7037613a4290820105ba0f0452e81c70392013409e8a76837701b46a282dd07820edc52e833703760ea246bc0e10aae1efc51b851b085e17fc2168353103a24cc0f784ab0952283a436c0710bae001c30e84468fe3061447a87cf85ea1f2200cc58f175e00620bdc14d02aa29da012c0251c4d03fe2ab80110a9e1a0c0ee840313ca05ec1ee8caf01fe18f431b861d1d3a31e4307858f0b5604ee2d38d2d058e0b140208ac281ff100c0ee817b07ba32bc083810914c6279400886830cd603fc55c822b1b2228dc2178dc50aae146c5db875302761f3a2c4c3030f6d04ee1a9813b05da253a09dc91f1346269456e89a0820b0bbc4a040ff87ba041407f810913ca100c33582051922065400683030266037409d88d7075105ee20181070212298c08280ff00221a0c33585891dd605ea3f7c58f0c4e083419a461d89c2389a0bdc0e10aae148420f83530a2a05ea2c4c40314c627946138a370bfe183c56985e50c861634182861d0b1236440118a810f6f053409e45898aae146c07087b6820f004434183fd0cce18e431f8589020e1b0c5798d691d3a183c1638abd0b563712361c2a10fa62ebc5724107802216242ab83fd0cce18fc548868301c2146c36182cf020e2ebc2238c7912f61fc43048da50b6216bc3f787458e8a2fe45f1845f18091fc65d785570a36183c66485ab0b4e10b43f7c725072e0cd40a68155164110b66038b6917f22f8c15b842c8d871fbc00487bb08620e5c36147ef888e35123ddc06d00de2b7a361c5570a3603841408725165a2da45fc8be308c2047c361474596d22fe46048c050c0a1d143958bb5198a10cc6708be28b130ff4333863f0c720c04341801103ba1eec0708d2b17aa0f74541804104563a742c4897a8f7704241fe86671522155c10281791a6214743dbc725083f2da45fc8c091786047c16987ef094e1fc209cc7f105ce1f8206fc53f124d034e069884905ce3bd2069c2f505de13f44b3407b8a7e27f200bc4ab141d004606f841f02721294251852f08ee19ac00887b7002e0f7c06681f3194e08443dd40178022037c09c8557094a128c2978c990a4211dc23a841f1afe01ec1ef81db01a61eec00b857d195e33442ff865d0c1e3b7c65840d381be034a41ec3df03b61fae65787c194a60f1a3dbc4a30a5e32641d484a308ee14bc252841f07be053c3dd81f3019a1eda3ddca6700d604b23dbc3df03e62c2406383bb06060c1433380230bae3b5c321413981be0f7c09c8db9192d1e561d087528f0f0b7c3c383a11b051e2616a82d11791080610089608f0f1004673886d05c11dbe28388208ea71d4c17787948ea71fdc17b89408ce323ac47b82e90f81186e3b787f683632f2c58c861b0b5a19c209cc0df036204e2165c5810aea189a0d8c41f094612942978477107a06c453385150e9506c62228724829f08341098752827301ec33580df002204e41578a3d0aae128c252852f0a42332c41e8c0917f22e145e1813f02320b5402d86fb0f361fac3dd87ed04ca098c1f28553036104e606f8d7f07be2c5425140df81be3204165866b06a60b2c06f814f15b21efc07380110cd604e42b983ed02be0f8c3c3878914ea29da165c0df029e004403d81db0f6e13c416581531d6e) (ReplayFast.packedGroup 6 0x8a424f85330c1e172c2f6800301e203d407d868303620c7c12885ed000604340318bb701a602441ab865d09ce29a21abc667195e1fac6d2841f15850c7e18083fd0be602ba0d8c00b0246127c2998c790b9603c407a80fb01f2039c3df8683021a19ac10685b10bfe17cc15e82510cba018c273835312fa07bc53482eb11b502ae005816f0c1e03ec07c80e70f7e19ac2ab812f0b4202ac278851b152209440af8bb711c502ae005816f0c1e04bc2d0866b002208a42e580f101ea03ec07c80e70f7e02ac1d983dd0cce038c6ee8da516320db41bf8bb715220e5c1ab80d30cb102ae005816f0c1e04bc33580110bda000c07880fb01f2039c3df831f01c602ac0d8810706da0dfe1d4842d06a60c8a18fc00b02de183c09785a10cd60044114849f0a66172c2f6800301e203d407d80f901ce1a0c08680c9057e17cc1288bb70fd60f8c32e84e7063e3a543b0875b0eb21d7427a875e863f139c1bf8a69180a17045f742298c1e172c2f6800301e203d407d80f901ce155c2a787bf0d06127411483c31c4e107433383bb07660ef41f18619063e048c0dd835312fa154c0f781fb19121b5425b8bb7058620fc271c2e711b512de106803d083e008c25a84b70e8e0db420383cf193a13ec468431f8aae153c30785ed0006127430c80f50786107433383b301e203ec07c812f0b42138c18f46199c66146a271c3b3077617ec2d68cb501c5107671385d70c3a372a18fc229176e155c2a7860f0bda000c713831f0b02110c313817b060604dc19b431f8f7e039c1e183630aae153c30785ed0006389c34184470c3a138c333831f07c61d8c20e43638752034c5e9815f06c50af61ee82bd04561f022f9c3fd195e290a2ddc913122a242c48b891909eb18d427a441d8f7e111c2598e9d0c4e0cc41b6865106a60c9409d8553127105be00580f101ea03ec07c80e70d060434008866b0c1233240b7849f0a6616ec20e8123058e17cc2c085850aea2b4c313841f07760ecc19b45f38aae094c2f2857d083e32841b685f300c6072429045f386a60c942f4c13b1355107e01d84a1013d107634180f901ea03c4664816f093e14cc2dd8c7901f6039c3df812f083a16042c2857515a6175431383b3077a17a4162841e883b04bc34180f901ea03c4664816f093e14cc2dd80fb01ce1efc2ab82530bca15f42d3841d0bd213c42908397038e0c8c1ee8e9506060cda2f4c0f1025e10741b680f501f603e40738683009e0d4c2f4842d07ba3a54181814d066d17a63928a91075116ee07385ab0bca16ec56985d10baa0ecc1de83e30bd2048c16486e88bd308340868557025e010c011837f0a42146c24cc17509dd0dfe273837f06a61dec392814d03aa0db424c85cd880e144464e44998daa32240fd82fc86ff2fe45e18bef17c62cb4230837e82df332407a85570a9e1a0c24e82290786174c65885e50afa16ac2d3816f093231bc44e8e3282df03c407a812302de21b47138667096a0eec1d9802300760cda24cc57d01e203d407d80f901ce155c2a7812f009e0d4c20e836d075210b40648e95093212d4713442d81c60c9402083e9039a0594366441d96321074071441f89e2038c191800f07fa355a1bfc02d04ca34321b1c37f071a0dec46c406397f22f8c5e18bef16d2018c344432382be17a218ec3fd0c720d8a027c04f180e0ad45da424785360e5439742298646360a09dc3cf079a2292087c13b16ce043c595413b8226045c58d40dd80d600f404e400b8016128c23a80111afe129409d80dd059e339c51e82df1db2091c0708b630ede08a430785ff0b5e28dc26d8744845318246648c6f0859037609d80dd0022002c6bf84a308ee129434182290c1e107c18e8bd51a46290c665829a863b183c2fd83dd094a35fc341855716c60b0c3b782111486332c14d8d090639107e30784a308ea12946bf855701c217fc5b185af0ede0c74665832395221b9a18ec29903760e84290422982760374008800b0aae35fc2518475094a1a0c3048cc90ba6178c114832307ba2af421e8d2d058a2f54020831c864703845b1876f085908a6290851b07422a4422284db1996199c14b83bb076635bc197413b81ba19ac008800b1afe129411487e5040204ec5db8753129d04ee1ee86090ba604ec2f2431d877a163c19b86190ccd08a618e84a481bb004400585571afe128c23a8533094a1a0c106843301ba088411480e10bfe2d8c307876f0ba60a1c374842d0b1e148428d85eb060a136c196862081bb002c25280dd063b0b7c61b82ab849a0f0a06ec00b1afe10cc106866b0022155c25184770a66129434187e5040208b411580dd16c61dbc70281bb0a42146c2228b0b09ba008c18287b68493154c34e81f8816b02e405a888484130e840ad410b86460c72083c3011b9d035e6e0802281a714542888834804b2ed45b48be3180a107c5fc401987ba0114024884080171a0c0128471093e01c4083800b07ba37842fe8b830ba62b4416482c508021f4c08080d7166d002e3358107004a11c424f807101ce1a0c104825907860aac30785f30bf200646738b050216002c21a84930a5a14ec06985cd09e209222c5c58b0ce1173612c8ccb09d62c0c1d0864f0c96047c3b78c0d17861734239464b96d22dac3258b6e81a701c4085800b086a155c223851b0b76034c239cc0517c6)) (q (ReplayFast.packedGroup 6 0x29cc0a7832e83ef0f3c0f241cf84220b120e2c53f0a7a26c2055c4b5015506ee0dd889b05de225a0ddc2f505d2229a0d8c4ab0952141c50541998bc233520c9c5ad1aba17fa09cc1391015063e25484ab14161424433415f8b92343a0adc53d1405012e0a181b28033012c00c414f87ba0c8206bc20d06fd034e05b887c819723ac3548882815f032c01140ab8606380a049c5530d3a07da031c5410a7e232a027c06f063d009625489f2802327942018d950409002e008866b0aae002c341806308e235fc751849f01ce03e407a80f100ee02bc1e180250126032c068812301a61484027860f053610dc247820d041602ac7138023096a1c92027c6090bc632c421a84910a5a013a069c3a10bd60a5c10680d2809f02cc03b8557009e0a5c1068023032614840558353106204ec2a983e903f61a7c34b81e501ae144c282882881af145441340ab965a2f8c5e18bf91812057c23082d311f1013e2ab836d07420a4429080ab009d024e005802504b2018c2388ea30cd6155c0978ecf012614840cc860f1bc23a342c38c0508e616f460440ab86a617a441840258016018c6bf80f508e2127c1e18ea3015e004403b80f101f2039c341866b0362048c05586090bfa17e468484930a5a00940a7844701ae024419184f102b6107c0118175039d035e2ab852106c6027c01e8bb6804b0ea46c681c90122035c0c7815b004906c600580631afe03d4238849f07863a8c057801100ee03c407c80e70d0619ac09780cb01a206ec30785ed091e000c0d88e270cce0eec1d9822f096a0c8c0ad80228377155c30485d31aee17946588dfd092215f42968023032614841b183a904ba2c941388bb083270c0c0698e02829f16042eb86270cce0eec1d9833081572a6430740778a8214f4467406380161a0c008866b0aae018c25184a50a6e11dc330814f04b201dc290812d0256023404983c30862038c1ee8e990442332c055860f05320afc1b687eb07c619740c983530e4a20c476f855302ca07e464486d50b99064e5fc8bc3180a2e1424d8be2815708841ee86090bc60a546c2843d0e9a2b546638ede80ef128c23b84a50d06025c09480ab041e01dc06983c3015e100476683b70f0d035e1d481bd0122035a0c7c06b041a08d420f80230aea0c0c701844682b71444283878e829f002c03184a308ee14cc2528683002219ac0ad806b0786064c3078dc90122063c1ee812b0b4208a41dd81bb029e107c19741bb837a36341a28dd6832701ac30485d30bca15f42d585a7083e0cd40b783a9031f0244071812a82b7018c096800a81a7010425040af8786332a055cd910506038a031c0ab001603c407a85570022153c34180630cce0eec1d983bf015e148428d82bd07422a5424f814f0a66126401140af80c6199c1fe83e3077a002c05580fb01f2039c3df866b01a6025c0918093194e10c4057849f0a66139c39285730d4216ea057c011001603c4031866701a602ac04b809302b610c409183fd077e03d407d85570a9e1a0c7138ccb015e12d430487250375056e1d983bb0f96056c1a240d380c6199c1fe83b30776002c055825901e203d407d80f901ce1a0c08680110cd6155c069849f18f214cc273818f0c12172c0c983a1087e0a7c11085fe83271c940c98bef17c630145d48c0d165a113446e8d0a831f1efc3078cc90bc2178c66a841d029e3a4414b858f044e296c01180e3065a04f40c9819b064a0d4c21682fd03de129c271898a81a70efc07880f501f6153c7138ccb015e182414d822704420d5a057c3bd07660eec3078a550bc2178c65884b50966163c00783450412053a031c00b015603d407d86830aae197403185210a36025c1d08a9109b618f431b872f18f20a7414b85e31a2d018e32e800b015603c407a80fb01f2039c2ab80110a9e1a0c33580630bda18242e58da5000606c424f8c790a66071405780970246034c144871081a706ec14c83530e4a20c41b6839509d2154c1f481fb19a2334c64483370daa0f2420340af848e0a7a031c5570a9e04343078cc90bc6331c057809702460a4c1468295012621b40318335093e1c9467a8ab2815f183c2f185e1199203d407d80f90aae153c34180af0e5e0cac24f8c790a66034c31b84e90b1e083401082970742063a069c49f0a6e03ec07a872f01e21a0c321841d052e034c097442d86a61efc2bd81ef11b60b9c4c384fb131d0c960af8799085a2474192892301760b9c5bd8b1d16fa118447c442d91de23ec1738914883b0e841488725009d0cae30780f501f61a0c24e8cb10362138431b8aad153a28c463d82d30c761df42c740af8bc6331c2f0868306020e541e186390e9a127c63c87ef0a6e02bc4bd832b06ff083c14b435781c604ba192c87f05ce21f218fc2511bba2982117c44702f616042ba800d026e08ba15ec49d0c3108a62f6800307ba08a409780c9057e1faa114c09106ad071610685b1057a17fa0d8c3c3083905be1ee8e7081a7163402180e300460f7415d8d408157002c34180110cd6155c0b7860f0452127c63c85330156034c290851b039206fc0e284ef1b4a18dc31e83350b621fba069c00b0156048c335801102de08a463c860f0b9603d407d80f901ce1efc08680d307660f7433385ff1bba16c40318bb706a620fc19282e711b607ba069c00b0156048c335801102de) (ReplayFast.packedGroup 6 0xf6c204815f0c5205643b2874b17461e140a0875082bf33fc00e83d70eee0e8c3b2857d0b1a18a42c285e50f0a1d8c10b815e803b1ddc00e821104260f1c10682b51535056600780210386056206bc01d01ae08343bb82b51779035e00e82110426035c1e3820d15360ad43bb40d788120f5c107858d041a035c3108383041a083c3b282ec81af102406b876285db144c2c0401d800632bc176801c82bf083c106815e8357117c65e415f985e099c61440db985a0acc5bc401d803a083c108877705ca0b743c1401d82be1d8c1ed83d70356083c00782110b1a083400e8d3501461da41c1860901b6048c5eb8bb9178e305c16d8b87062a0b443bc41ab87b60f5c0078021081234943c2857d0b1a18a41068b1e82bf0f6c1eb857d041e003c010858d041a1d8c14b81ab08123494314815f041a2c7c3a7415f880a1d2c3c2820f041a18c40a08b9300aa057c5cc42ed800632bc17683db001e007408680db0aed06ae107820d03550bb617683db001e007408680db0eda34d42048b71023e300a3b6c3db001e007408680db07ae0a543b4c0a30c1216341068b6d17ae2ee43b683830ed20c5460b451384e2096c59e435186a2144a3bdc09701ad1d562aa81690ef50bce1e98d3a85db0bcc176875485e70bcc3b1476d856e0acc5dc47658f0a18943c942ed841e084417b82ed0eda1d941f982dc903b1b3466f48158c7a197a409c24518851fc636986ce8fdf05b41ba863507da324a3f5c4f715e91f2e40981f88f83151c05b83208f6f05a427f8248840703e4101454381ce28f2286c4250a1a2f8a263c50b084a150c26345a78b4e331a3d2c5070ea51e7e27f855c8f3315443a947958c7a18dc2c745db89fe176a3c7c5530579040615080c502023ae23c3c66d0cc70fdc331477d9912158a3bdc3e9162207e22a2c3cf071e2bdc57744c58a8a051c262476182d229623afc461004d17462e8861f0b1d1d761328d5e8eb702a4020868283e332341d981f089a3016c6af442b8066331466d84d1085514c602885308eb330045c4811716651d4e29e855c8e8f15242b446838d06323a21ec68308790976341825c8e8b1a0c54347398d061faa399c6831079107e341841e8e5f1a0c53341898d060622388c68315e11bde3418a808dd31a0c6ab46e38d062ae207ec68301f91b863418a5e8d9b1a0c4bd46c78d062912361c68314851a863418e9c8d3f1a0c77b469d8d0635ca346c6831d291a2634187a4866b1a0c19a406d8d0601b22c7c6830b1d112e2308afc808f011c6f84351889611941a8467180d20a346c74027869e1b8c013425f80aa097a32ec2890901166e2cd8037056a3c1232cc1110185194673c89d089cb080c27284a4854b0fa41e78541054a07922f5c3850bd5008e34183f905420c0464f8a7503c20d145e580230f7633e2327c3c1076e0cba061c27305661cca057c683018602ba105c683018e3362003c6830416001a326c64d165e09945e2464d84fe099c591464b872e3822324c3cf092519166e6870a8c870f2c1c284068c770f2c3ba407d84ea01f2313c0cd05851886612826f15d9187607d82de8c3314542ae45ad87ae16b211cc239053d0c9634b83248c0f072409745f98bf2181c63a8649189d181e322865318a517e66288c770c9a31ca2f9c3db081517ae1748c8b0ee917a667684068b9b002c33245bf8a3a303a2ddc3b715f116c62a2862519451316666869b098907ce2a680cf03e516b61c986f68b3b100c775458785fe0dd431a86c68b0330a41328b348af70f6c6c34537847a30e224ec59d093914b61ec8d868a272f8c5f7844f1659116640a8bdc88a30ffc646444b88962d1c2288b48889711742258b5086a311ac22c8c54869b0d441a644cf80d23632266c051022e11b404144cb80a600ac0d18275010902f623e80bc8063166c018445788ae30145fc845317dd12fe25f8ba7099e2fd225fc4cd09962eaa25dc4bf172a12ec5cd44bf897e12f45f344f58b3a13d222bc51317f6115c5f6451388d211445f844fb8b3209cc3b8442b806e10aa27ac2b504de3402240c1c9013d0266033809884db0b4c136405d80ba368a018c0310901139e023860689c7165c2338d70823b26f44ee83751385009e013811d01051206240842889ab119c71f44b789ba06fc64844a180d20a2404e449d856a340224dc069007a0a1404e449982862c3c577449386f6330a248c067007635aa03fcd0300fd097e015825e88ef0a4c2d0421f806e087a239c5150ac111360b383ed049110f61ff8cb9040a05c407e442d880e33b42b0441d879633f220bc55109fa15721e2c06f0d650f0e2aa84d4864f015c19343b984ce126a191c3cf06450ea61f68a3886ff0e6c67d436387a63bba1abc10117650d161e280030bda0ee416443359de23762166c0371c5501b603682cc8663105c3704321879e0c8203ac4dd00e90cb65a5845f16b90cae6348c6108c22d7a192c3d503c90c8e1ea898486432bdc0f240ab829a02aa18fc31f1862099459f431f84f62b9a181c0e912690ba61f485be857f0fa439c42bd81d229e203ac075088d0a962a986950d2e322438581fb0232157a00cc019086109762c782a515c9091e2ba8446846b054c0ea41cf841a073a117c5110a2a1e7a115c46718b108a60ee88a284130f54346415f85a6057a0a7c3dd0456))))) (q (q (q (ReplayFast.packedGroup 6 0x388c5dd802f078a1acc3f2806917ea2ccc2278271010d00be03a802f099e2cca017cc0100562fa403a8e231776168c01b8ce317561754557805308c206945c48a4705b20d34138802f0242020c4618b6f0cf60abc054804103d206420d2c27101d7300408b80e700562fa42308079023101d60158be917ba01d459980eb18021d64230827b023304b43e840eb80ea2ccc5ee83c504f63004061c02b17d211840908a2c810f2ccc02b802b17d200b43ac843b010501d624880690d66175412a83f91c120d9401d820f00d2175412a83070f3a0f0435983f9155e30ac34e8e9280cf0a4c02440338caa307a015c033005603ac609404980b62eea015c03316ea307c329807517ba019c0198b75183e165402480870186016c5e68289166600ac6728e8d08f2306424e82b50d56336c39187190be215c42ef40c3810e01fc14481a51665021e0438b33034a019c4ab40878066133c03fc05b1799019e019825900ce2f7403f8bbb04f2098459984cf179901fe2db84e680cf09dc03a405d84b209f403f4033806601d2014c27f005211b409087810466021c5fa8bab035238ec5ee403380ba2e240338c13173a00cc08c81ab1832030c38c8cdb0b2610dc5b740c39666304c13980c283572ccc60982730066127466d87190187030c0d2c46d18010466609859902321aac66d87230e32069460c82b50355086627d8c008357306401f8c1b1afa11e421841a584e616642d78c010ee234245fa411984e6164c383849d16de0abc60c848d1aa5030e60d85bd1ca5017671a8bbb00ce304c5ce803300ba0b5460d405d80ba2ccc08a80c3183210dc32c8b6e818709cc24e82b50d7d017602d8bcd04e600fc32c8b6f086e017460c8bf5093a0ad43558db70d82307c17c810d0942189a02ec273086e306424e86a71a0a0174600407f89022f72033c06700eb38d45dd406798022e7402d8bcd006616a43168b3304e2048423f828b17ba019c189842f086a11e40228b6f0566086435586af0d0a19fc03f4067835203ac5ce405b88b22fd412f8b3300b62fa46fc8c1300ce2e2460d82d300ea043409180c316dd01d602d8be904be2ccc22c8bf5183630046fc8c13007e01ac10a823b034a18c42348c0c80cf097c599845917ea016c5f48df91826300412d82d10de6196408c86b716de1b0421b82f9056a306202fc7210bdd016e6008c1b00b62e2412f8b3304b6172402f80bd16de00e40918d6100ce304a02fc1ab00b62e2422c8bf504be2ccc12d8aaf08be11746098c0d0ba6361403a84d91756389c02f86fb055e0ad41598c1916de123c6a941ab80b62e242d1803704be2ccc22c8bf504b62abc0868c01023e2dbc01c823f093a022460c82af1a6e11e424784891836172412181ab08ba304c6068e331b0908fe35387151836300402d8b8904be2ccc22c8bf504b6172416982431abe08fc22e805f0676303425b8baa80b7016c08c8c0080b730041dc8c1300b6096c60d86fb056a1ad660c86091845097e35a8be90dc2097a35ac05504b61cf460986b51abe306a35ac02b0d6a336c2c9849d16de10dc60c473d8e7a097e600825f18351cf622c8bf50b52174c02a825b1802306c090846b1abe303435c8d1300ea19fc5ce823317551b862308c0088b311643708b3308aa3002370c4590dc21ba65f4844918011b866b684591826114c600445984b60b366f28c1a80cf096c166845900ce384404e809b181a0a540dc86e117b911665fa825b08b20a5419c8c0d0d5b13b425f895288b32eac12d8458859b096c11d806b0d5a026c14a8bdd0dd22eac1b3833d1006306c600824384b637945fa825f166601ac2e4810d0232047c5c48b6f007218c45f48d6118261ab404d829517ba1ba45d582430d6a331466d82cc8dd335340dc8c0d0dc337dc5ce463180d6085411d8df91826027404d85990e820a640de805f1755097e090825f0c5f346c2e844d184b20a141608bcd1aa613445c446278ca62f7203ec65717b9009e013807d16de1d6c5ce4195801a00240ca4621807a385a1a2c1df0d1a0d121b1c3631982176a2fbccbf0929158e1c381ce83430f3c36a86d719121a5c2b181a103ad16361e5858c87070fb41c145eb879617aa2d8c1470b61174602a875c8427084c2e8409980760262267c289099d0176229805c843f168c10f45ed877a1b822f4c5f712a116361b78d7a829f05540a740198b96006221fc3fd0dd10ca62d2843e85870e04589402f805e1eba13ac275065108461d08a9481b30a8406c41cf8bd21572007c0d1156d000e3bb8003001d035e06b8b9105a230f2001c3d9039e17b4001821104260fdc1e3400f8eee084410682c3039e320c1f0800e858700843bb878b0b1a0ecc1f18211041a0b0c05985fd0c5e084410685850f221d442be836d0f060bac3b1877b0c4116363178211041a16142c686268c5f1e0c17787488c4f17b40018cae8c430e3c3a5458d87ba003a2c2c3e10c4d160601787731a0115f62a383208aef10041e34021841e0844010435d87a60d72289c3cf0a8e075a010c40105b9003e3c28021001e05843a887650afa16343178d790f25122e334848a8a130e5440944998cd20392204c2b30efd0e0e0b687ea862b140c3aa41c38a1e12620afc5090ea50566203873d0cb5035e16a82d3171900761fb857d0b1a035c67f801d07ae) (q (ReplayFast.packedGroup 6 0x11e42718597183616f42ef87170e361c5433f84cd171201c40548037177608341a080430582038c397826d173a00a45e6403799b600ac5f480051826165c10e8625006e307a01ac0051826096401a4031800a304c0158be900022ccc2cb827f064e303401885c100ae1c5c38d8d050cfe090426a84c91b1100d613c85a1177500ce38c802b17d200045998005182609fc6ce8c1a800300ac5f480051826165c0198bf5006a000438c80318ee23002000c02b17d200c40008bcd00d201046c78b9d006a00146098597198a336c3878c1f008e2f740e48413106a10ac5dd404780d200146098aaf19d22eec01e85b5059637ba020c001179a00cc5fa8035000a304c2e0802b17d20a145dd859b18320a245ee8653183e00dc38c8218806f331466d871d011211e41578192806300146098001179a3034018828900f900c66068031006a001460980330d5a380403e4035800a304c01a8273177500d612c803300022f340348005182600ac01e827d00ba2f7460684131c02133c25f84bb09da2842019c001179a01a40028c13006600d4139805d007a2eea01ac001179a1b9c01984dd006e360c3f28035177600f424d86211d32192c1184035806600045e68069006e363c5ce87e51b061b9c26e803516de00e432e8bdd1c12250a01bc001179a0a145dd803516de306c0028c1300562fa42de8d9d1ac21c5c5c4872905aa181201ac02b17d202f46004033981a00cc0008bcd05122f740028657182500ce606803100022f3437384c900d2083c0158be9000a304c2cb8aaf1b061f9419d83f9013e02740c0864b01f62eac2758b8900b212d4198879d173a1a741ab4031800a304c0158be9007200ec01e8b6f173a2eec25e8408805f0c1c7604027807612443ce813709d500060028c1304ce00041668bf48003016c5dd80051826170c0158be90002009c018400180b62eec0178c19000a304c2e1802b17d2165c60d87411b3a000438b8cbd0e2a11e4268803196de1dac600402f80b62eec01e820d000a304c2e1802b17d2165c2ef87190e2e331438a803116de0b345fa8027051e2f743798d8117122eac091875b1c222e7436f8c0c804f0014609802b17d203740918c0107722e22002c005179a01240138035005e2ccc0158be9007a381c5fa8033181a01045ce80370392104c04f8c1f00ca1c3c5c48d65183500de0178b33006630346aa8bab004e00d40028037179901060178b33006630346aa8bab004e00d40028bcd1c4600de5ee8367067a098c4a44033806e2e747118032806f30040178b33006a381c5fa8027000a2f340158be919ee1bb4662842708f611f460c847716dd00ce5ee80351c9600ca013c027006b00bc599800500ce2f32013c027177616ac01a8e0517e900d601586e8805f00145e6802b17d200bc5ee8035089e2fd402d8bbb0b5625c201ac005179a099460d8035005e2f740028bcd00aa009c5dd8e23173a18bc6d04035800a2f340248037175600bc5ee8005179a01540158be9005a388c5ce819d04ca021433c8715006900de0028bcd006a30346a68bf5000a35645e6402f800a2f3402a802b17d200b41348041006e1ae433f86f10b8a021460681a317563534017404180561b845f44037800a2f3401ac5d1183500be67b8bf4804f01fc002c02b17d200141468b330dc200ac5f48005051a2ccc016828b17ba0a1c5dd80270cf6336c27a86b4804f009c5ce802b17d200141468b33005a0a2c5ee828717760964107853109962e245d5875b180202f45b7402780562fa4002828d16660a2c5ee828717763004017846104e900160028b33180200bc0138bdd04f600d406183c4806b3004002802f004e2f74599827b00562fa42308118805f30040908b32804f00145998ce31756014c0158be908c200bc0138b9d006a1754040867b198a1c3c01b402f800a2ccc0138b9d035206745ee8ce3175500160158be9004e2e7401a8aaf1bfe2eec017800517122dbc600811300562fa423e80a70b460acc10d812b0b021a1413786e517ba0d3c19c845d181900160178b6f155e37fc5dd80690d66175412a8027173a3004159802b17d200d408f800517ea361405080fb033606045d58131008230346a881c9183e2f74260826f0291010622e86ee805f00e40178123185500be01c80690d66175412a83f9004e30040178334806f354460f402f807200ac5f48aaf1bfe2eec2ea825500d2009c5ce8ce317ba397c5fa8449145e06fc606826f1bed009e2ea820f005e13240138b330ce201a412a803b1b0a303435983f9097e06e404c86f900da3232013cc0100562fa45578079005a11840138bab00a600dc5dd8e23008e392c5ee806f183e068c3ac859f010219ec662842908f611f460c82fb16dd00de1388c01004e2eac0288bdd00a600ac5f48461005a1754557875f16de010401b8b89078a291c16c8c1b069a04843c081e911862fd415787271a8500de0158be908c200b408b8037010501460158be908c2132c01bc67b198a112c35a402798021754107802b17d22abc0998ce300e629ac5ee8047059e09ec5dd802717ea353460681af006e2e243ad840d16dd00de0158be908c200b402881170ebe02145b7867900821a1c052879c804f2abc03980471776338c5ee827b00562fa46008461041e015c01380eb171100be0158be900ea) (ReplayFast.packedGroup 6 0x4762f48ce70802021452785e31bc1041657f80a1814204143b78330820b005c0508a910c56089408e8353004a158408289a8823b047428884ab0ac21c24389833919121b742a982bd04fd089654882a119ce100431b863d149e01d402882250bc60d92050ca91002e018c4f2863301421dbc1ac8819069e1b5c2b0855d069a129c2938d190f6213143fe40a195221674050411d823a327464a84070dae1a5c1ae40a18aae14841d3805f014206c2123c4a9048d0d7650788c906ba27421b2c2c71c9216e21acc6970f6a20841abcccd0ffd0d3e385870d0e261a5c33986dd069a0d3c3d68ccd0ff50d3e1a78ccd0c921fe21a7ce7f0f550d3640687b30c9220121a2c495068338d4163433d83be14e219bc2a10aed0aee1f4841c802f0aec2ce801707c21dbc19881530016173432f8815077618dc03a822d15f60cda198c2a50f92154c2ae87130dba20441f48327883a1ffa183c24907d20b661f787ec84cb2d0c1328c328577005c1178a91064e18ac02f83a71a322f6a0d8c3a700be2f4a0c7c55306d502860c78bd080bf028416c401787c2005c64087bf00be1674002830715220d4c0d883310abe154c4be405f99021efc00b83e10e5a0c1c02f8831000a154c5488331031e157a02fc307002e1cb402f8a910141017e15d8403060e005c64082af14ae2a443338ac7074e18dc31e80750b22063c6228c471866179c2e4860100be1caa19dc5cd0016197c40a83bd0c6e014403a822d19050ce61778900820b1c24644878f123902860508104864f155c0058521181d005e00b83e1060e0c9c0028a9119020cc43df85610aba12a42a9892686631c4c36e82ef06610cd632f88150c6e014403a85e30c190cc613f8900864f0c1c31582cd190200945ff430787c2002c2e6865f102a0ef431b805100ea08b416242fb8442320a00bc4030b3a0bec01a80170142199c3208105871e0e1c4274017806a0bec2ce84030cce19041d38c810c7a18dc03a8a570c822b1c3198557020a15842548016820b1c34339865b05ee17746ba810485f716742018557006a0b34333864105f60b6605082d885f7100c3338641074e18ac179c52118990b6642c838b13750b366a389ca857717d42fd808513c90ace3d086430ffd0a9629e88208527389c274428f8a0a1582012c4ab004902c629780b0851b389c27742878796353a142c7130dba107213cc17f04f109fe4cf899906de18ea11ec23d068509f62538cea800b0a842008ce7152218dc31e8a4f00a2001403a427982ea0072074c583078d00b61f780e9005909de3928a2310ed005600a844684eb1c942df42438c4a05143c6421f9a0e087a083c1dd072a088418081070c9e294454686d880fb2ba44118a0705de26dc7648a07104628a417b895d05de26dc17a89950486352c4f783e506f609b446885410f820c8450f81110bfa24bc694807c84e70fe475542718cd215a43098db900e21cea137c2ff06ea0c6a136c3e103b609a61508401078e32ec333826186b2187c2ec405787fe097402b425f82e208120c8c5e303223be202dc40300b609761f08d9284ab10042e642478aa619d43c742438046208c1218a0705de3b244db4243804619b41fb866484830fa41f388fe847f0a4c30a423387fa08c633486648047008c4118ae9140e0bd4177899514ae26da10ec3e705e5086e17f88d4843318ac605420f8a7a2892105c54111a1008e0118a2883d30de4519402395d2208c105892f140e0fa42a9887905ea26541508e9701ce07ec64486d50e12190c0f489d9080e0f741b68379004627ba106c0e71afd082e4118a0705de26da0f4c3cf11a2320450f87250f7e12a42ad411f854a0446088811f03dd06fe28a844c80af1144102817100ad06e60288042835f0e3c0e741ab859e199432f83fd183a0b541698b8b08362f3a0d4c6d5191206962b68d7e82a3020c0a841a3812e04a20cec3cf02da15543e5419387fa18e43334191812a0dfc047801c8313054c0558eb7010605fc04581cc82fb04fc0f9414982e605f4041413781e603b400e413380ca359a098c0f31dd1048e28f856a82330354201805a81ff19a432f85cf0aca03fc39d4117886210bc004824682271894262410b875a0b0a07ec301072e1d9a075c3d71a3d037611285e3053d030e15d810a817b0e74412404385420ed418382c5195a010c00e4017802e2882057ccc106b9029e1fc8dbc814b0f840668cac81430dec1c0837510a101c60388cb0813f052c041409d84c62ce2013c027013a209c0a38868813b05040a288c4804f22bc4298143139d000e00180268133000c1a2408980061d6a043c0031039021600187948047000c01140838006082a040c003015d01fe001868280fb000c21e407580060972039c003083d01b6001872e80d3000c0c4406780061c42032c0030ded0176001843e80b7000c3714057800603f202ac0030d99014e00186c280a3000c350404980061a7a023c0030d190106001806c8043000c2c7401d8f3a000e00e878b00060b9c0108782806f18d400040358016039200ec01d055e000a019c3bf0cc900c6067854d01f207c2016c5070ae500ae0678796805319a47574005844a1f32000c005182600ac5f4800108be3002000c001166600ac5f48005182600b40198cc5139a300423e8b6f1ba6306401a803117ea))) (q (ReplayFast.packedGroup 6 0x236180839504420cbc586874c80db03341ca8221194e193c151806d011a092c748410387ce0162062c301072a2aac03486808087069c15083fb07c2076c65682c5018a001c1e382db0206010a07bc633038902c61be823c814b12c4121407f81ee0b8201dc3fb191a0814076807f007604ba02fc3ef0f6d001602f88710162046c02f828b03420e3c002830d033d00e61e683cb12e500160028e6900be046c1458039000a06841c78ce70c6e18f4052819f8022067a0d0c3e507d2243a0cfc4070daa32244f58617124d04e61f481e88237001410381b700be145448a828b00f611344ef4039823600e402f81390f620c3417a889e8273017c01c811b000a04ac103830d0f860bd4477411b836e00e4186805f000a202c4bf88bb0a823b6c34b870b040e046c48a412b879e15042a983e9034215740e7819f0491046e2a986188163081c002405f800a081c058805f106502c6002855300be3454690811b061a02c425487a0823700146908d150aa6017c0958139016314fc2af88650e261b7442383cd0926217202fc05f061a02c408d81b711ea0bd448e411b8162017c3e440b180be0c3429f8553016212a42af87090e26322436e81b70aa633bc00284011a42046c1f4864305ea06fe2e6896c8163017c0028d15061a14fc69081bf0aa620041f480b0836f3454002412987f2347a058c7db0162200208ac1b701c701e4094405f800a0454145824d00be1004673863308e6129c07d82df0b9a08ec486858d1209017e126828b022a00e407180050e261b742008ce70c6e18f4052883101f6173425283a700be065c26d8cc31882129c486425981f630da126c0e3022a24720d6c3f903b60f8415080cd195a069e6248a8500a1045608a85530a7e001430c840107d2154c29f8709191207ec0738a3d0b9a0fa42a9819700b104562a980e3000a3484126870919120452052c051014906861e781ad03421dd434a81a70ef906b663e83cf034206b43ba424d8aa614fc30c40cb8e160d3434b838f019500e60958005080200e2095c24d0256038c086800505420abc167840119ce3a5c16e863d148e096417d805f17b20be44ce86bc849b04ac0718005049a0e9a1a6c70b0e261a5c36e80cb0276330c44086a911d10bee15087d305f617d40428ce6849b002c126412b800a03ec096812b1db23b5c517430781f63b62145cd210009038e00283f301c617cc07d8db9025a0b7c2678dc2849b03ec12682df0516184a126c0fb04990b66345890885ab1d5c35488e681c7001416a83f3007303ec776812b025a00e407142d587e60a8476642d3894e12a43ef42d18bc60a6a002cae90009034e05c80d2853b17ec51a429997fa0b4c5e042018a2a144475a4011879a2642002c0050022080454887bf0a2a0a064f5822f889a249a100c00510e1067e0cf8644820f0f74083419d87da06720a8c00d02a106862a081a0800b11e400241ff87ba3a6a0f8c4f30f3103ae1f880ea80c30f2c03041ef861a01f20e2c3f90a1106be1f487ca82af0f3c02c4005800a129c0ab80110a2a14fc5488921089a279a0c5c3e71201055e0028139894e21ba072c3e900b102c61e680598a2a06ba01ec541079e073a002c0e5000a154c01e81c50abe1c24644884d0c2e2a444cf403d8f7e039400281ef1522039c058400580222404072801110660f9c002805911e900161f3800505d6238c01e83cb079e24244458221019a0b1c2c285fb0bea0ef4042866681cb2a4408d80e481630b54058411b80f6154c2af87091912219408accef13c50396008891c81632e3c25282d1199630ea008c661152200440724059879a00f628a838f085900b61ef815703d5008664683bd016207c2008c00b00220c3402f83a70b160084073828114de2c945b2811b045e04e429f8573030a0b62010c011074e017c1868021040209640168ba500b22f6416a86050e621aec6af8e85177d00862c583a700be05945818c85005a2c9408a822f027214fc18340119ace002c14c81ff03160c343338ac7002218f431b803d18f200842f182008533100c2728666807b0e9c01e82008137065c0e7403d85320a7401e809a800f0a84003430d8a5a0012074c30d01d10c2616585f8849b184c30884a50b4a110c2f241b98bc60082003c24d0372001c1e341b98612093c0dc42c98b4a333a13dc3c1027a160a0c3c3d915f100be0c3802e84cb33c416440a184ca09ec05043398a7e21c2131ce8d0d4902861318b3a80c30f4c460402d80be0e9c5c0401788de118c5a44005800a204419c8d490672028400b834d08e217f419a834b069d005e002801700c60d3403084a913f6268c016891480c30ce46014005800a0284030800b06b3197c10fc4db1b5501860508005067200645f5830f055e132432f84db0c6e18f426f8c1d17ee01d45d685c7045a0184220821f1779001619c8c0f000a1dba19cc00b0141047e1ee886a803310bc2d98018800b02841ee8005023d0cc629387a4823f0d341988541023e0ce21a7c00b1b5612546bb860a869b00d405043458a0e233a198c01701420f74002800b066a0bbc17b888e857b141c0e7427f8a82047a112c5410a7a22f2082ca910542339c20086370c7a293c03a80510209047626f8d66820b178c30740a1820a02842fe8471152235fc24f8443088a2e0c08e834b0689) (q (ReplayFast.packedGroup 6 0x9a64e9807910ad093607c8d7e849703442fe83af001d0906110800e847308e401a8998847b14f44da4239806a08c617787fe845f14f443a422d81a217f42fb800e845317b416e41278326049a102c0f5088d079e0f38017840a005c02a420588ba11a42358b4c83cf0cb45aa404f8fca013c25241bf9ab631420dbc27909dd06c676b808081df03bc776419f8a4206c20cec2f105ce24fa011c141036600b4011868e832b03ec6bf4125871e0c52032c065012204920b1c3c302c60ea20a6c397029901fe150807e832703d400e40658a6a080c1de817102ee01940238e92824b080c07c817102ee011c092418383ce1a6c2d8407f87fe01fa0abc36f06310556045801c829b0c04509413b829a055400e41378736125a098c2a31d2504761bd819c821712c427b811282130b9c45441078f0e19b426f856a8207122c08e8e8881d719a43688e890cbe36e439d861301ea31ba051c3f10cd6028c1a440e581ea3b52046cae90119031603884a2811b21ec764887b011a03140728499105d039633482310cbe18441fe85fb0bea2164042885f07062182062c87b011a031442682eb10710316334833504e1023643d8ec9011902b641d82f50f350236432884705ce2132034c36f0339015662d8c6708ca2d5a021c1db07c20cda01dc35b0d8d00b608187568047149433b4013832600d42ab80050026008c016807913d600ec27f808d09fe08ba009c193005a01e4002805500d2287c4f580ad080603946b38e6915b6004c0ca80430e6502b60b584ff020e0236292813b01bd01a62bd805580f2001402a8a1f00d2018c04687130dba1c24364810b13f901a603c802d13d501561fa8063000a01e4016805509fe0a0202ac9e90a2a11340844043836e0ab201dc16b02d2243a016c06900aa055c0c9802d07be08a403c803b1366010c15380c510360bdc17a89368077055c034805503261efc002802d00fa01e401d82e7132101a6034807913f900b66b381311972060c041802d026d01a60ab805503b632e41ed819306020e4c07580ad00d22f2c0164193800a155c28e80790a2a18ac6058a1d0c4a274a043c575010d055e03c892702ae01e40028a1f0f7e1edc1f489fc82af01540ab83fd072617ca0abc079000a2ba450f810701be01ec2f589d280ab01e44658157006a01520abc063000a01e450f808d0e161a5c0c9405580c6001403c8055143e041e04687091912249c17489fc80ab018c03c8005143e0234385819f02ae232c37f869700aa0fd40834055847a0154311813f194628720cfc063000a01e450f815707260f5c03c892700be1bac4d9415780c6001403c8a1f011a1c2c34b815703271d5c4e9415780f2232a065c66b019504ee1f68635082904261fa8924820f264476d881a8207050458740cb9d2e1d0c2dd40a39cde028c1db835505b9029619485fe80870fec1f081dd0542010a04dc2e7136d02362a8879e80f3026c0cf8405011a100c33386330a7e0014330807d09fe15442ae870d0ce61a4401a8197071e196c02c85dd07ce186c33e8c8702ca0d7c66b81b5146e0e9c0ca80790471026e0cf808d0a7e032c52b80050cc201f427f85510aba1c2c37f8035007626d40528998811b032c0cf853f000a026c2a884ff0aba1c243898c890d921b74174808d0216087448088f505ea0bc43e48911060e238a046c53f07c213fc2a8855d0e12322417481db011a09a4480409b800a067c06581030a7e14541c7810700fa0ff42e6809b01f60b7c15584a4813714fc120809b0aa623fc17388f2820701f406685150a7e040c083c92f089a27ba081c3fd00a6064c333860f0c7e0b2403a403b89fe15442ae87130dba1c2436483e70076039402c83ad05de0b0c40440e587c20334102403b87ce0bac01d82ef0566041c3ea403b87c2033401d81ea811b13fc2a8855d0e12322417487130dba1c2c37f86c907ce0bac3218059075a238c484808d05862442046c3e10119032e0ab819f027614fc00280cb01ca23442a88103040e22aa072c0cb0806199c09d853f01ca15442ed870b0e261a5c36e86a90eae2b24116896b021219f416f835f037d08b609d853f02050396065807d01ca39a44db40e585ce2652065c13b0a7e032c072855109fe15743848c8905d2222a072c8890aa60392065c4050a7e04ac11685db0e16032c34b83fd0b9a0b5210ec2e711e9042e1f2810b0925055e0cf80050a7e08742a884ff0aba1c243898c890dba0ba40ab80350b9a222c1fe83cf159224420abc53f0aa213fc2ae870919120ba438986dd049a295c0ab88ab049622da0abc53f0aa213fc2ae870b0d2e1d5c0ab83e71331093616c888a843b01f4468822d1d3200d44db821d13b1092e1f3864282af14fc2a88156845b24bc09588d0833f067c25480050aae08b427f824a845b0434116424b8a3a2fe202ac3d900aa0e4c6ef423d87b201541c98dc6845b001403e408d811a24aa0d0c55704e9067e574819f0cc220420cfc53f03422ba4408855109fe15743848703033e247407d8ce702d21294319843909ad068657481a0840b359c65c8195008207aa058c3eb016107a62008a7505420f7474b870101de026402386030e7106de61389e480ab0f741fe830103ba2a0c116805513c9069e1fe85cc83430014503406980d2359a0cfc91d00be26a208dc2a70251) (ReplayFast.packedGroup 6 0x3ec173887e804b01e406b803d016a034c2a08d7f004a23ac3ee897f12de154c25480ae804b01e401e80b501a635fc48e85531022009477140d3816a00f43d6889b1afe038445d84a901722d9a05ac079007a035c0698541021e09fc6bf80b503ee1a5c36b870b05de0bd447788e711ca12a4143855f11d21544088cd2100f9043e0698541007a035c08785531afe04443f087d9047a0b4c2af4111807a035c3ff82e70fee0bc467382df0faa18cc11d82450b1a2022087c0d3007a06ea069c079007a035c6bf80e103a2074c1f482f51132227c29f84a9048e063c44b811101a6043c16f8289070e2d920e9c2f510f9074601e87b4837701e406b81618f7a044c3e2411b8d2a333441040c7870e0af201ec03d1406141c01e8a03007a046c2a982250aba1c2c34b80d71afe031c460411b80f2035c0e940c7818e080a01ec1bb03be046c01e820b0226264a01ec11b02c2044c01e8d7f07d207441b78209143907464f68a9109fa289201ec3cf0a820fa42a981d901ae00f4124855d06da0594384870b0d2e075c0f2813f06220c4c15881d10762025c6f48aba82c3046c06b89d701ae141c1e7854107d2154c01e82490aba0bc41b681650e161a5c0eb813f03a2025c4a3411b9afe018c0fc811b01ae058444c421d8aa6158a0fccd7f00c607e41a2816083f335fc1f4855301ae22cc10e816503f2322411c421d81ae22cc4588553048208740f0424184fa22ba10ec0d7043908f61f4828484731c243d2421d879a1c4c36e82f1112204dc24988ac83c30b9c03341bb80f2035c2788d7f00c6078411c81bb0aa615743858697043908e60f088c0843b031c4c08203999a25ba063c6a9018e27ec0a389c483c335fc03184f103be154c1f4855d0e261b7420e84f100c6154c06b81e10406082e06b89768407157438586970d52274a0f0c0d7116d077e03c81df03c2044c49541e180f2222a0efc0d71211074e44181bb9206044c48b416187d2154c1e5856282a305840ef8da6815f02bc2af4119951200d203cc0790b3a359c0bc8165023206ec0a8807d03a6081c2a887bf104226d450e89ed09520bfc1f582028377359c2ce815100fa059420186670c6612b4382870d03e10546010807982a206ec03c86b1140501e63308151104201f44678079132506ee10381510cc206ec3f182e70fe506ee17a82ef12c905460a88207006a044e66686970e16141c198811282a3054433086b103c2081c0dd87ac83c319840a886b1040e06ec10541518cc2035c10e81e100fa154427981f10e161a5c666815083c3081c01a866102f201f40f8870d0ce622e431281e0843b198441181f10e161a5c06b83570f69082e3d382e70f51080e27e83750c6a15643f8834683e7106436a41e186ea358a0e9c207006906ae17782a4831313f4181415585e2238a07ec3a107be0c041bf80fd15d62aac00e415382762c1a08dc5071141034e17b82f5111902d606980b511dd03f60f0811a81af0c3c12a800a819f15440ca807c818f0f542a081d6817f089c654864e815b15044164089923a056c02f40838156054c75b80bf018e020c13c808b039501262388dab0696110c0248dac80eb02440aa40338112074a005c067001606aa008c075015a019c01980110676001406b80fd0016197c76b8d330a7e033a06bc53f048e00143f480d705ce212206bc3ef0aa6073c173837b01fa1f6a008c075015a019c01980110676001407e806705de206c031800b0cbe3b5c69980cf84720fbc2b980e701ad004600280cf000a054c1f78553015600443df82ef1036062475b84f10106073c045817f06da072a056c03300ce01d4056807b13fa0cec2a981f31182261438580bb0649033e33781ee815b01ec00283ef0156280c28383030ae620440738c991d6e033c0414075806a019c01980750159045632f88150c2218dc02840cf888a36ca03ac92707ce0014067888b05ce23d407e891106f615f4059829d0016197c40a863700e9033e00280cf0cde0872067c30d043902b601a891c806700cc0568067040608f406781150b99033e105823907de033a11ec3ef0aae379c13b820f019f08342b9402b8a9a00ac0678262806702b40338203001635fc32f85cd01ce00cc6d584e1022a389c29d818504730b9c10fc5071325080e03380ad07de35fc073815b06a615ca0f9c7a5140504561de83b31cea07ba056c067006a02b403e891905d60b9c46f824111e502b648e81f3022a02b20f9c24b03dd02b600580ac834f141c47841a18a8214f444341158a0e0b9c47840679332019c6598115006a068448089a9136e019c0d3853b0a82326445541a787d209240b681a7133d068603380351202154c4d483e9034222ac01e837b01fa267a0d0c3e90aa602ac0a981a11d6e19bc11e80bf018e020c4b5827901160f340e5836d039d0686186861a822b141c4da406793322ba401a8067022a004c42641159352213408a81a1120104561ef80cf03e604fc49489010aa60e3c4da853d0ea6061438680e70d2204520d0c12b1155019e033830d00160682033c92900cd02b61ac8c0e80cf019c005865f0342087c607406780ce004c05640798a823b9c34b870b082d019e4258079134500d601a806702ef2ba44e54151916e3b944bb40678cc208e2010c0f90a6a080c1d9817102ee020c0a8802100cd)))) (q (q (ReplayFast.packedGroup 6 0x320402680de81970f2c0d0804d8a860042021c30d00fa0f2c02683e907ca1f2448882f71a96238a01bc0370a7a06ac4da40378796013402783e9120100ce574803713521004005830d015e076c02183e119ce00cc65d403795d2056c005830d00fa13f4408830f0606247420180af02f2032c01b89e2815f2ba405788c081a3035407980d115d20094432884705ea1e82079c02510662ba443282bb0aa61b6c36987a510e903a61b180ad119d035601280d700f2215a065c1dd07c22b6c12e825f01d1024e1b8821a811309e4761801c80c3175c102405f80c2022406a80d7000a242402f88b70af6272c5328125079205f202fc16901ae13fc2a0812b089a017c04989cb1382019c07380ca81ab001408c8089800a065403080d50af6001401880f3011226a2079c06101aa001401885eb01c302b449540d580c203541b1888b0bd62ba446040d5849a0012056c55102be14f43128da9134d0186574800b00c2035c42b40618016219403083cb000a002c419820d002101860688e6900c2002c4268865001602b402740d18062001205ac0d10bfa003c116823f025d01e6416811310e90016574800b002621940058005002621e400580d70026215c005801300f202d41f483cb009902d60058661002620ca031c92b03e224ba00dc01b01a9013e1f3804c8017009474c800a8023154c1f480628017009429680b5009e002c07980e1021e132400889d0821f27e450c811d13cd0386027800b01c103ce1fe80e10b9a2742070c113142902d600580e11241002e0128e99004a14b4005804f01e6043c05a40f381c22474012824b01e5043e02785410a22154c2ae87130dba1c2c34b83cf030a1dd40fb80e7070e0e3405981a3128d03ce07984a7124d03ce288856112121c4c36e818b083903860328024809f009405c804e80c70e1c49c404f804a092c46588c9004a092c0318e990cc214b4253804f1b36039c28888c1030a222a06ac3a1027607fa027c04f053222aa069ccb91ace03cc0b880471d9d031e15080fb1d9a366c1fc8c36818300e40c940b9819a0f840f5814b04ba1a2401c8126816f0f2c0ab401789e2005a043c2010a2d01ee2bf808680f30ce4046400b861e002a01cc0c10261004e0cd80128007363c001403387820982012cae9004900ae01981d4804b00e44c2803906a600e4015807b004a035c0638811059a02e4254856114061c2c560842513f10096012803906a500960128039005601e406b807b018e034c48e85530aba1c2c36286f50dfe27e425380b681a7155c01c80d7059a18ac28d8c0a818f00e401589fc813f027c0e540b79406272c1e884250c4a130c263852b027e121424180b3057207b40f583b51d52278c0c086410ece181c75f40498c4a29fa01ec3d1042e00f201cc0c7009200ac06b8039041614fc1f48553043e035c0cb8562807300e44b9898d0a7a02da063c04900f223d2024c0d7018e14fc02480d505ea1ffc3b780d28093031c02480d701aa03841e683e90aa6043c1c387750daa32240fd811b81ce366a087c53f079a0bc405b895881c314fc1f48553079a0bc44a380e113ae141c0c281cf01ce0b9c1b6837b00ce125c4e040e182ca06040d7837b13810356063804900f2035c48483cd070e0384495862b0c4a2f6c1cd89111242124c67680d481c30e1c495862b0c4a2f6c54883a481ab129c14740c781ae01e40158927079a1efc4e98a1d016f0fa42a980c6809b154402640498056035c05b87bf01aa276402480d281ab00ac3df80b701aa13f406940d587d2035c27e81e1030a092407382f102ca05b44a381371381034e1e683e9043902de03c892f01ae01e401582fd01be15442ae870d0e2619cc36e82e7121224ac48082871a3a055420089110c660e6c6de404d89fa158a024c5070a222842015c02b004a15340ed80790092013405b802b01a601f2026c02b004a15340ed8079009a012639f8a9109662934024404d8e121c0c64480b7005600942a681db00fa154406a873f1afe36ac25780e7087207ec1f186670c66013426940d5816e01e448e40d382b6105a05bc0b700f20354070810f0aa60fa40d480d2821f03840d3818f0ac103863848c8911ea154c1f481a481a7154c15d80d281ab02dc01580790f721f8c2a983e901aa21243a940d581ae0a143ec40b785ea02dc01580d50ede154c152855c81ab0fa406b87130dba0c9a05bc02b00f21f3a01ec371063100ae01280d50055009601e802501ae02d64e580af8226280a01ec8c1004b02d4057803d0aa6009407383e903f6322413f80d702361ffa05ac079015e00f408780e1016a23bc3dc80b709522d9a087c0af00f2162c01e807901ae02d44738161016a01e405787b9021e063e25588ec821f01e405a803d01ae239c14388e9031e15042af810f0e15063e69080ce82c31b5c087c697199a23c205ac0af007a01e406b82f502c102be01280af0aa6039c1f481fb19121b5407d80b5083a3224384855301a7035c3d28974816b0fa4173841d00cd02be01e807901ae02bc05a88e7022623c205ac07903c2044c17388fc815f03ec012403d804a039c06b803d016a154c1f481fb19121b5405783cd05ea1dd41c387aa816b01e401e887d05ea1e8a01ec02501ce035c01e855307d207ec64486d5083a22da057c41d113100f6012807910fa) (q (ReplayFast.packedGroup 6 0x14046412b800a0dda094c0051ab5049e0028a92824b00140f14121800a25a208cc0051441044e00289be821f00144f04109800a27c2082c00510e5040e0028a268203001449640fd800a281207cc005145103ce002890681d7001448d40e9800a218a070c00513ed037e002885481b700144e440d9800a216a06bc00510550356002887a81a3001441b40cf800a256a065c005128902f6002893a8163001447040af800a252a056c005129902a6002895e813f001445f409b800a231a04ac0051169023e0028894811300144aa407f800a24c203cc005143501860028a0c805300144d64017800a282400b8061140e14644328a0309e2040c01486691d9224744608cf31352050c4f181670702070c0d983ad06461a3c36483350162253a00bc017011100fe2fa8084802f00144fc8a091a5e27f450184250ace14bc285803f00fe3a8c4d4801701560b343158c60802f005c04b8075129e00e41728984802f005c096402b8bda0b8200bc005141204bc00b80790742023c0154079800a03e448e80f5141202cc07389cb00f2146450381630306278c460839b0292027a03cc00513f228246978e490c560b34285832a802f00144fc80fb141204bc4a78079012a34bc7248017078a337431582cd05d90256002808f141101e60028a09025e01e4047c519011301845034079800a03d4054813b129e27e407d89a9141234bc01581cd13fa39241cb842513c63ac42858536807f001450485490866108c2a588c113fa10c47248cc90b9600fc163898501762dfc58e846d00f101fe002886514062824697850d13f9018600284c914121b44334865f1b72018439d407998b239245be406b80d6111a034c3dd0742088c0a782110bc20c14028406381b60ad415b8b7280a70094024c005009228a402480531d92026a024c05300921984002805900c601a4033c00511a5018e002805900c6019c00282f1009e2252034c93100d227c2031c00500c6019e0858a2680c7001408440498cc2014c03180491d92042c17389b48093018c74486d109e214ec25c888b119e232402486fd0d921fbc11988b880c724244eb838304662702029c053000a03ac5144053800a018c075899700a624c403f80d313720bac4af4053800a161c4f883870796286c28083fd07d2199c02986330c1e17740ac4063800a03ac4ed4057808e04ba02ac005132d00ce02b800500660154003807d15223444057829507490156002862b1ab6018c0094033815a0154019800700fa2a441d28095011e0a24033840105ba0f04153808880ab0014019862b1ab6015403c8033000e01f402a80051ab618ac0338ce709b62cc4608845b17e502be3158d5b17b502b6002800700fa18ac6ad8a911a222f6a053c40119ce0b74154808480f301e40538b6108d22d62053c46f08d631b203ccb5f18e211b46344055800a27dc4c482f5102d005e0f3801700f201542308c5e80f311b41154077800a18ac0df406780ce00145244067800a203c3f382e70fe9018e5ff81211661017e3048264806714b4019405b800a34f2019c03300af152c0038e7700f9010e31485fb196d00ce0198007020a01f2019c01300230094177800b800a26e2003c011040e00140038ec5073a001c762800b002200cc07e814c801700140038ec507be0044150805700160e74019c30f0066010a003c0111d92001400389da80b300144ed40078af6001a027c401048a0e6c053831d05ba18fc15381910bd9001e0028011000e015c5048a971049001e0098007000a260a003c005000e27c42c38930800f001c008404d800a0e72021c005103d00de0028a00806b00144ea4033806600141ce87c70706201a019c005137e0e0c4834031800a02f2012c0051411004e0028824802300a400289b90052001400882ef10490046574800500522822005c1db0251001e1f081db02020a841fc8c491976093c00380510589001606b80110016001401a8a8904d10046002800b002600d2005c02500be002c002885713b214540084025800a24240218031004a00143ff827f00660bd44bb4033800a09a406c88b6806300140338231004a0014574890310a200cc2a98c890e12057c4e34025800a010c01280311211009601b8025061a09b2021c00502ed00de0028067004a07bc01b82ef000a1ffa01bc00515d21fec0ad8189120500ce0028ae90ff61e3c48140318ffe09fc45b401394ae0092008c19b00650016008804d0009004600280110026010c0188a89006e001403e80ad136a0bbc4104043806e00140098043019e013c070892e809f0f2c2f583e9041e0162021c037000a004c008854d03b6010c1f3841d0dae1b6c37f86d30e7e018c25785eb04862892021c9b70bd6240201bcae9000a145401b838b03360c3c2ab862b059a2a441d382f2806f00145748a07015a280a008c005006e02bc0088043009b14540cd830f00672ba42ab8032808723440958661125d00de574801100fa001428a819b0aae0c3c019ca91033d0046074800581a200cc002884d05421004574886507961c0465d8e970476039c008883319ce2a9c319858d10ba0d7c12b400581a200cc5748865006e00146408078806f0f2c0f7822f009d00ce01b8a57006e016c03b800b061a01f401983cb009e22ac08989b4806f00cc1e5800b061a01f401b80430196) (ReplayFast.packedGroup 6 0x11b400b4027821a00ca00cc06500310086098812105d602f2002c15d0c5604a404380051741006606c836f01bd005e00c801713f100760a08042802f005c00e88c90042333450a402193a2010403c401780f219b40108027002e1a6434883f713a228541eb85ad0a1e103c4f3836d003a23244908a1502ce012a010c0791b16041c33680210245009e010886e802f01e4336830f004200740ae8079002e2e7a010c079073e00843158651184100863368078803b01e4757866d13f2006600e801905de26ba00ec819003226bc03c866905ce0bac4c589570c2601e433480210466279c00e865e804317d4308401d8bc601e40428a19003a24841c18a14803b19a4069812280333b2403c4017827e39b40134005800a035c06f81470209001600280350129003e007810d002e035400c801b803600c402c401b821a0424187803300ce09bc08140198032005c06a866b1ccd00660078ae901520bdc012400f802e0354009803d001e02a4001805505e20092007c03d004a04241bd802d0026005c06a800f00b20064033801d003603e200ec021023607f200dc10900b20bfc04b837b00f2040c094850b0ade0154173800b19ce18cc73f87350e6e1b243628a17016e08ec10a82d1014d006602c802506f600fa007c097004a04241bd83a100b6019c00e8297053e01bc304807f00320afc07c86d701561a5c00d8055023e003c02b401b80c6006c0d88118803b016c0338221044e0154023802502120dec00c80f9003602ac08c8ed7003901be7348ac680b70e8404b82350106146a00ec081003a03c40d1402d807a004c00b80d5005a3524012800b05d602a404b805b011e0e8414187d700de066202dc00b05d602a41d080030c2235fc42280a4805b00f401280130212005c06a805900b600b4033803f85fe0c6c081402d804a016c6a4800b00ee023c1f080b5019a18ac08c8103025207ac01f80790a16071c016407585d602a2010c02100fd00f600b80d5002632cc67f83a30cd600f43198662807b0164084800300aa02a403a86cb0d8a00f203ac0a900ea042201ec129007901d6049808a802f2ba400b8109004a01fc03a803100b202241e5816b03e62b2203ac01700e9022602f80f8802f2ba404480911a92005c084800b05ce01540818383022a03e2044c66b01120246084816707da0094018837900b20bfc1e5864302721b5429486c905ae0d1c551800a811709640054089821219ac00b80890016022c047c2e700a9022e00b81090112002c0b3837907ca022c20386d5191207d40738e850f11022e084808902ce0de41f283ad079e0f2c0338059019a040c287808b0d9e1a8c34981f5036a039c071408b82120d1c1a18633024e2ac4653408981120f2c1e6805903d20152044c16706f20f9420386d519ce1b2431983170c39014e2008228809b01340294087810e0e2c1c480d0810f032c1c880de80eb198403f40738bc206e2034c73b0ad101961bc83850225017e574859d005e017c54881290c560e9c2908087189900d60a1803480c32ba4012405f8cc200c202bc13f026d014e06d809f021e09bc01b40519c6605ea023ccb901da04ca021c38b1b2d00b62128c608047008c291802c80830f5c208403f8b960d0201dc4f9070a05143aa40398a3a0b8c0948218805f03541c7802480530c041228681038a348401d82df00822c1a00dc5470176009408483e50641006603f811d0211000e01780030172014c021801900d204b4072801b018100661ee80b900ca010c001802f0032092c01c812d025e03ec07a80c9008e04ec3a281cb065e05cc2198251005200fc050826b063e11246588b4108c20272014c0e100520bac0444043812e022c01c802f0d12000c029807307ba0064048874506662c1c28d82cb088e179422b80788007006401c8043012201d405584b50006110c31e81b6808700e400c80430496072c05c854f018e04b409780f50192011c09d8099096a04d4094862b18420544146876708ea18dc31e8d33010a014406e805f0c1d010e01c827901220324097402f830e006657480b9005e014c1cb8065074200fc02180c7017200bc02983a1072e09441b6824b0072015c05980c9015a03d4060813b01321934038808f093e14cc2c481c1003202bc0b780c307c60d4404d80610afa0382057c2cb1aa102b6021812c811f17ec3048dc50cbd015e0978043818e02e4017805307420e5c12880650072022c04880751b1a06f40e48745027a14cc24f8d85088e0da4165803f1482099c323403f819e023c05880af023a02b2017c02f02fe06f40ba8056805f00fc125812f025a032406680fb01ea015c04c80ab096a04ac0e38ec1005e18ac094854f067a0a3423a8d330292183c0218291046d05262fd82c104260bb414d80a8825700fc09680f500ae026409780cd0496073425a81c70a9e0a4a021c4b51d8209ec1da82c4807f00e40458091012e01d46c681c9015612d4760827b09d20ed4185844300a209943074003807201d40488279096a025c04580031d8200bc13d83b507760c2c2058043025204aa001c03900ea024413c80c70292022c04b8003026a00fc308860f0b4e04a402fc05f07660f640a5405f80be0ef4205814b86c204ae0958bda807f17ec01f41498116025c12941378a260462002c005119904c6002819c811b))) (q (q (ReplayFast.packedGroup 4 0x641d3851d05c604a47474017804e3172009c013002e2c9c0218b2e802f00b45f28047002d007e00f8033007e2d3a00fcb53008e315a00dc0411655004e00b8b2a802337ac5f58c0300662fda002c0750015000e0028011004a2a44024839707fa199c31f86390006004c010809700361eec00f805d088e31e200fc5e31085006e422804b00e6210a009c397060203ec5758ecd01de00ac1db815280230044002c013040e001400d801300ce007c01180f3005234840804029821624aa011c02f057e1b546448d2100fa0ba4046401f805e03a407580db003e348407e401f8a0605a45518022800b006c00f83ab0009007e1838012803700bc00980311d32006c00f839504e6091454f8ead017e00a200fc12501520bc402a401b80f60d245ef863906aa0e540298bcf0152096c133801f1779004e012800b00ce03541f385450205004600880128033006400d80e8804f2d6c01a8c6480370064087837301b50046008810d0062009c031801b009a00dc06d810b0221006e032804f0035019617b80a880c70434018802700cd005e5fd801717c1006e086801a80b705e4007401d87de007202bcdb90ad1012e422805c802f119c00b404788c2005a021c45f002d010622d8016807f115400b403d88a6005a01ac44f002d00ce2248016805b) (ReplayFast.packedGroup 3 0x2e00e800a8007015c00140279b32000a012c0690005008e0918002804303fc001401f8e8e000a00ec519000500663348002802f15ac001400f8a92000a005ce890005001e38f8002800b007c00b400380460064007801d000e002c03f810301f2101400181ad0172035401d805900da0012003c061001e008c202800300fa001c0188020803b008c00c8027001703e403f800f004a049473280a3073215ec02c800b011a00740334027804603e4081801900fe01541f4800f05ce0bc400580a9009e035401d876101ee0162011ca91001d006600c818d0cc200c402d80218072023200ccae90cc2016c046803100be)) (q (ReplayFast.packedGroup 2 0xac5544003802601c400c8002801b00640e4801d001a36d40358d850611003600f8010800b00640024009802a00fc0168bf0800f003c003833f1d1a009c006800900a1006e5f6801b17f500ae23880c51b55009e24385ca802b2cbc01e8b28800f001c0138045086a15e42ba8015084100a6046801d022d) (ReplayFast.packedGroup 1 0x6455080030032005c011800109b60092001c00b0042003400e819b000600146d58cc90012006a001c0030052001c5528a31005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23787 : (runProg 6 (evenMask 217) (s23787,get4 s23787 0) p23787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h100 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4838,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R Z5733 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z163,Z5061,Z163,Z163⟩,⟨Z1009,(R Z6202 u104 104),Z1009,Z1009⟩,Z1943,Z3359⟩,⟨⟨(R u103 Z342 103),(R (R Z5233 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),(R Z6602 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2250 60),Z3715⟩,⟨⟨Z548,(R Z5457 u106 106),Z548,Z548⟩,⟨(R u60 Z1423 60),(R (R Z7071 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2512 113),Z4388⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R (R Z5809 u62 62) u126 126),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z192 u100 100),(R Z5095 u106 106),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u93 Z1070 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),Z3463⟩,⟨⟨(R u24 Z372 24),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1342,(R (R Z6779 u16 16) u80 80),Z1342,Z1342⟩,(R (R (R Z2294 u100 100) u106 106) u124 124),Z3811⟩,⟨⟨Z569,(R Z5532 u100 100),Z569,Z569⟩,⟨Z1453,Z7245,Z1453,Z1453⟩,(R u49 Z2531 49),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4956 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R Z6014 u119 119),Z959,Z959⟩,⟨(R Z1791 u39 39),(R Z7705 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u127 Z3044 127)⟩,⟨⟨Z276,(R (R Z5146 u62 62) u126 126),Z276,Z276⟩,⟨Z1140,(R Z6386 u119 119),Z1140,Z1140⟩,Z2156,Z3547⟩,⟨⟨Z471,(R (R Z5338 u62 62) u126 126),Z471,Z471⟩,⟨Z1380,Z6830,Z1380,Z1380⟩,(R u45 Z2333 45),Z3868⟩,⟨⟨Z601,(R (R Z5596 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2578 49),Z4773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,(R Z6086 u119 119),Z993,Z993⟩,⟨Z1831,Z7751,Z1831,Z1831⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z297,Z5203,Z297,Z297⟩,⟨(R (R Z1198 u88 88) u119 119),Z6506,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,Z2229,Z3632⟩,⟨⟨(R Z510 u106 106),Z5420,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1407,Z6871,Z1407,Z1407⟩,(R (R Z2460 u16 16) u64 64),Z4290⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5658,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u120 Z2661 120),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4847 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5745 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R (R Z7470 u16 16) u80 80) u119 119),Z1645,Z1645⟩,(R u120 Z2877 120)⟩,⟨⟨Z167,Z5067,Z167,Z167⟩,⟨Z1023,Z6226,Z1023,Z1023⟩,Z1960,Z3385⟩,⟨⟨(R u103 Z346 103),(R (R Z5245 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),(R Z6618 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2255,Z3758⟩,⟨⟨Z555,(R Z5468 u100 100),Z555,Z555⟩,⟨(R u60 Z1428 60),(R (R Z7080 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2516 113),Z4472⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4914 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R (R Z5855 u62 62) u126 126),Z924,Z924⟩,⟨Z1735,Z7498,Z1735,Z1735⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),Z5110,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2045,Z3489⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5292 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1349,(R (R Z6784 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2304 45),Z3818⟩,⟨⟨Z579,(R (R Z5540 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1464 u124 124),(R (R Z7300 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2551 113),Z4754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4967,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z6034,Z969,Z969⟩,⟨Z1819,(R Z7710 u104 104),Z1819,Z1819⟩,(R u60 Z3056 60)⟩,⟨⟨Z285,(R (R (R Z5155 u62 62) u100 100) u126 126),Z285,Z285⟩,⟨(R Z1145 u88 88),Z6410,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2189,Z3572⟩,⟨⟨Z483,(R Z5353 u100 100),Z483,Z483⟩,⟨Z1384,(R Z6840 u104 104),Z1384,Z1384⟩,(R u109 Z2357 109),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z611,Z5603,Z611,Z611⟩,⟨Z1500,(R (R (R Z7419 u16 16) u80 80) u119 119),Z1500,Z1500⟩,(R u49 Z2588 49),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5014 u100 100) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,Z6114,Z997,Z997⟩,⟨Z1835,(R Z7800 u104 104),Z1835,Z1835⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z308,Z5210,Z308,Z308⟩,⟨(R u24 Z1204 24),(R Z6538 u104 104),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R Z2237 u111 111),Z3641⟩,⟨⟨Z519,Z5426,Z519,Z519⟩,⟨Z1411,(R (R Z6939 u16 16) u80 80),Z1411,Z1411⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z4318⟩,⟨⟨Z714,Z5674,Z714,Z714⟩,⟨(R u29 Z1556 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2714 113),(R (R Z4811 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4857 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5768 u100 100) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7476 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z178,Z5075,Z178,Z178⟩,⟨Z1030,Z6254,Z1030,Z1030⟩,(R Z1971 u104 104),Z3434⟩,⟨⟨(R u24 Z356 24),(R (R Z5256 u62 62) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1310,Z6654,Z1310,Z1310⟩,(R u60 Z2259 60),Z3763⟩,⟨⟨Z560,(R (R Z5479 u62 62) u126 126),Z560,Z560⟩,⟨(R u60 Z1433 60),(R (R Z7169 u64 64) u119 119),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2522,(R (R Z4614 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4930 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,(R (R Z5970 u16 16) u80 80),Z930,Z930⟩,⟨(R (R Z1760 u100 100) u106 106),Z7578,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z244,Z5118,Z244,Z244⟩,⟨(R u24 Z1098 24),Z6350,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u45 Z2084 45),Z3496⟩,⟨⟨(R u1 Z408 1),(R (R Z5305 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z6790 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2317 109),Z3825⟩,⟨⟨(R Z586 u16 16),(R Z5552 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2555 113),Z4759⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,Z6050,Z983,Z983⟩,⟨Z1823,(R Z7731 u64 64),Z1823,Z1823⟩,(R u60 Z3066 60)⟩,⟨⟨Z289,(R (R Z5181 u62 62) u126 126),Z289,Z289⟩,⟨(R u24 Z1154 24),Z6426,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2209,Z3589⟩,⟨⟨Z496,(R Z5373 u100 100),Z496,Z496⟩,⟨Z1391,(R Z6848 u104 104),Z1391,Z1391⟩,(R u45 Z2383 45),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z615,(R (R (R Z5615 u62 62) u100 100) u126 126),Z615,Z615⟩,⟨(R u29 Z1505 29),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5027 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1001 24),(R Z6154 u119 119),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7820,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3328⟩,⟨⟨(R u103 Z330 103),(R Z5215 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1212 24),(R Z6554 u119 119),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2242,Z3649⟩,⟨⟨Z539,(R Z5433 u100 100),Z539,Z539⟩,⟨Z1415,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1415,Z1415⟩,(R u49 Z2495 49),(R Z4332 u100 100)⟩,⟨⟨(R Z721 u80 80),(R (R Z5700 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2757 u56 56),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4866 u62 62) u100 100) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R (R Z5777 u62 62) u100 100) u126 126),Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2921 113)⟩,⟨⟨Z188,Z5089,Z188,Z188⟩,⟨(R Z1037 u88 88),Z6282,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1975,Z3454⟩,⟨⟨(R u24 Z363 24),Z5262,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1329,(R Z6694 u119 119),Z1329,Z1329⟩,Z2275,Z3794⟩,⟨⟨Z564,(R (R Z5519 u62 62) u126 126),Z564,Z564⟩,⟨Z1445,(R (R (R Z7198 u16 16) u80 80) u119 119),Z1445,Z1445⟩,(R u49 Z2526 49),Z4735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4950 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,Z5990,Z934,Z934⟩,⟨Z1765,Z7590,Z1765,Z1765⟩,(R u127 Z3038 127)⟩,⟨⟨Z263,(R (R Z5136 u62 62) u126 126),Z263,Z263⟩,⟨Z1114,Z6374,Z1114,Z1114⟩,(R Z2133 u106 106),Z3505⟩,⟨⟨(R u65 Z446 65),(R Z5320 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z6809,Z1359,Z1359⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3860⟩,⟨⟨Z593,(R (R Z5579 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1487 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2574,Z4769⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4991,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R Z6070 u104 104),Z989,Z989⟩,⟨Z1827,(R Z7741 u104 104),Z1827,Z1827⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z293,Z5196,Z293,Z293⟩,⟨Z1186,(R Z6446 u64 64),Z1186,Z1186⟩,Z2217,Z3616⟩,⟨⟨Z506,(R (R (R Z5401 u62 62) u106 106) u126 126),Z506,Z506⟩,⟨Z1401,(R Z6860 u104 104),Z1401,Z1401⟩,(R Z2456 u64 64),Z4266⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5641 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),Z4800⟩⟩,⟨⟨⟨Z141,(R (R Z5045 u62 62) u126 126),Z141,Z141⟩,⟨Z1005,Z6182,Z1005,Z1005⟩,Z1924,Z3351⟩,⟨⟨(R u103 Z335 103),(R Z5225 u100 100),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z6570 u104 104),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,Z2246,Z3690⟩,⟨⟨Z544,Z5443,Z544,Z544⟩,⟨Z1419,Z6987,Z1419,Z1419⟩,(R u113 Z2508 113),Z4370⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5715 u62 62) u100 100) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2772 120),Z4826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4839 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R (R Z5736 u62 62) u106 106) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z164,Z5062,Z164,Z164⟩,⟨Z1017,Z6206,Z1017,Z1017⟩,Z1945,Z3373⟩,⟨⟨Z343,Z5236,Z343,Z343⟩,⟨(R u93 Z1286 93),(R Z6606 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2252 60),Z3716⟩,⟨⟨Z550,Z5459,Z550,Z550⟩,⟨Z1424,(R (R (R Z7074 u16 16) u80 80) u104 104),Z1424,Z1424⟩,(R u113 Z2513 113),(R (R Z4414 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4892 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R Z5838 u106 106),Z921,Z921⟩,⟨Z1712,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1712,Z1712⟩,Z2946⟩,⟨⟨(R Z193 u100 100),Z5096,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u93 Z1076 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),Z3465⟩,⟨⟨Z380,(R Z5278 u106 106),Z380,Z380⟩,⟨Z1344,(R (R Z6780 u16 16) u80 80),Z1344,Z1344⟩,(R u45 Z2297 45),Z3813⟩,⟨⟨Z573,Z5533,Z573,Z573⟩,⟨Z1456,(R Z7291 u64 64),Z1456,Z1456⟩,(R u49 Z2532 49),Z4751⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4957,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z6018,Z960,Z960⟩,⟨(R u103 Z1808 103),(R Z7706 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z277,(R Z5148 u100 100),Z277,Z277⟩,⟨(R Z1142 u88 88),Z6390,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2157,Z3550⟩,⟨⟨Z472,(R Z5342 u100 100),Z472,Z472⟩,⟨Z1381,(R Z6831 u104 104),Z1381,Z1381⟩,(R u45 Z2334 45),Z3875⟩,⟨⟨Z605,(R Z5598 u100 100),Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2579 49),Z4775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5007,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z994 24),Z6090,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1832,Z7752,Z1832,Z1832⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z298,(R (R Z5206 u62 62) u126 126),Z298,Z298⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z6518 u119 119),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,Z2230,Z3633⟩,⟨⟨(R Z511 u106 106),Z5422,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1408,(R (R Z6886 u16 16) u80 80),Z1408,Z1408⟩,(R (R Z2461 u16 16) u64 64),(R (R Z4306 u62 62) u126 126)⟩,⟨⟨(R Z694 u16 16),(R (R Z5661 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z7446 u16 16) u80 80),Z1553,Z1553⟩,(R u120 Z2667 120),(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4850,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5754 u100 100) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7471 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 (R (R Z2887 u104 104) u119 119) 120)⟩,⟨⟨Z172,(R (R Z5071 u62 62) u126 126),Z172,Z172⟩,⟨Z1024,(R (R Z6234 u16 16) u80 80),Z1024,Z1024⟩,Z1967,Z3417⟩,⟨⟨Z347,Z5247,Z347,Z347⟩,⟨(R u93 Z1299 93),(R Z6622 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 Z2256 60),Z3759⟩,⟨⟨Z556,(R (R (R Z5471 u62 62) u100 100) u126 126),Z556,Z556⟩,⟨(R u60 Z1429 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2518 113),(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4916,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z5954,Z926,Z926⟩,⟨Z1736,Z7516,Z1736,Z1736⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z5113 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2048,Z3491⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z5296 u62 62) u106 106) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1350,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1350,Z1350⟩,(R u45 Z2306 45),Z3820⟩,⟨⟨Z580,(R Z5542 u100 100),Z580,Z580⟩,⟨(R Z1465 u124 124),(R (R Z7305 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2552 113),Z4755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4968,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,Z6038,Z970,Z970⟩,⟨Z1820,(R Z7714 u119 119),Z1820,Z1820⟩,(R u60 Z3060 60)⟩,⟨⟨Z286,(R (R Z5163 u62 62) u126 126),Z286,Z286⟩,⟨Z1146,Z6414,Z1146,Z1146⟩,Z2197,Z3574⟩,⟨⟨Z486,Z5358,Z486,Z486⟩,⟨Z1385,Z6841,Z1385,Z1385⟩,(R u109 Z2359 109),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z612 u80 80),(R (R Z5606 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),Z4784⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5015 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,Z6118,Z998,Z998⟩,⟨Z1836,(R Z7801 u104 104),Z1836,Z1836⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R Z323 u39 39),Z5211,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1206 24),Z6542,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2238 u111 111),Z3642⟩,⟨⟨Z522,(R (R Z5429 u62 62) u126 126),Z522,Z522⟩,⟨Z1412,(R (R Z6940 u16 16) u80 80),Z1412,Z1412⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z4319⟩,⟨⟨(R Z718 u80 80),(R (R Z5678 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2731 u119 119) u125 125),Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4859 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5769 u100 100) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7477 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z179,(R Z5078 u100 100),Z179,Z179⟩,⟨Z1031,Z6258,Z1031,Z1031⟩,(R Z1972 u104 104),Z3437⟩,⟨⟨Z357,(R Z5258 u100 100),Z357,Z357⟩,⟨Z1321,(R Z6658 u119 119),Z1321,Z1321⟩,Z2260,Z3764⟩,⟨⟨Z561,(R (R (R Z5492 u62 62) u106 106) u126 126),Z561,Z561⟩,⟨Z1440,(R (R Z7189 u16 16) u80 80),Z1440,Z1440⟩,(R u49 Z2523 49),(R (R (R Z4666 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4935 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z931,Z5974,Z931,Z931⟩,⟨(R Z1761 u100 100),(R Z7580 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2999⟩,⟨⟨Z247,(R Z5120 u106 106),Z247,Z247⟩,⟨(R u24 Z1107 24),Z6358,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2121 109),Z3498⟩,⟨⟨(R u65 Z434 65),Z5313,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z6791 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2322 109),Z3854⟩,⟨⟨(R Z588 u16 16),(R (R Z5557 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4981 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,Z6058,Z985,Z985⟩,⟨Z1824,(R Z7732 u64 64),Z1824,Z1824⟩,(R u60 Z3067 60)⟩,⟨⟨Z290,(R (R Z5185 u62 62) u126 126),Z290,Z290⟩,⟨(R u24 Z1155 24),Z6430,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2210,Z3613⟩,⟨⟨Z497,(R Z5376 u100 100),Z497,Z497⟩,⟨Z1394,(R Z6855 u64 64),Z1394,Z1394⟩,(R u45 Z2386 45),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R Z616 u80 80),(R (R Z5623 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5037 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1002 24),Z6170,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1905 109),(R Z7841 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3333⟩,⟨⟨Z331,Z5216,Z331,Z331⟩,⟨(R u24 Z1213 24),Z6558,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2243,Z3651⟩,⟨⟨Z541,Z5434,Z541,Z541⟩,⟨Z1416,Z6948,Z1416,Z1416⟩,(R u49 Z2505 49),Z4334⟩,⟨⟨Z722,(R Z5708 u100 100),Z722,Z722⟩,⟨(R u93 Z1581 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2763 120),(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R (R (R Z5781 u62 62) u100 100) u126 126),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7484 u16 16) u80 80) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z189 u100 100),Z5091,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1038 u88 88),(R (R Z6294 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z1976 u104 104),Z3458⟩,⟨⟨(R u24 Z365 24),Z5263,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1330,(R (R Z6716 u16 16) u80 80),Z1330,Z1330⟩,(R (R (R Z2289 u100 100) u106 106) u124 124),Z3799⟩,⟨⟨Z565,Z5521,Z565,Z565⟩,⟨Z1447,(R (R Z7199 u16 16) u80 80),Z1447,Z1447⟩,(R u49 Z2528 49),Z4737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4952,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R Z5998 u104 104),Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R Z7608 u104 104) u119 119),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3041⟩,⟨⟨Z267,Z5139,Z267,Z267⟩,⟨Z1127,Z6375,Z1127,Z1127⟩,Z2150,Z3506⟩,⟨⟨(R u65 Z447 65),Z5322,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R Z6810 u104 104),Z1360,Z1360⟩,Z2329,Z3861⟩,⟨⟨Z594,Z5587,Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2575,Z4770⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4997,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z990 24),Z6074,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1828,(R Z7742 u104 104),Z1828,Z1828⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z294,Z5197,Z294,Z294⟩,⟨(R Z1195 u88 88),Z6494,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2223,Z3618⟩,⟨⟨(R Z507 u106 106),Z5403,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1402,(R (R Z6862 u64 64) u104 104),Z1402,Z1402⟩,(R Z2457 u16 16),(R Z4274 u100 100)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5645 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2617 113),Z4801⟩⟩,⟨⟨⟨Z148,(R (R Z5049 u62 62) u126 126),Z148,Z148⟩,⟨(R u24 Z1006 24),Z6190,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1936,Z3352⟩,⟨⟨(R u103 Z336 103),Z5226,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R u24 Z1226 24) u56 56),Z6578,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,Z2247,Z3691⟩,⟨⟨Z545,Z5445,Z545,Z545⟩,⟨(R u60 Z1420 60),Z6994,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2509 113),Z4380⟩,⟨⟨(R Z748 u16 16),(R Z5718 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 Z2773 120),Z4827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4842 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z5738,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1606,(R (R Z7468 u16 16) u80 80),Z1606,Z1606⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨Z165,Z5064,Z165,Z165⟩,⟨Z1018,Z6210,Z1018,Z1018⟩,Z1946,Z3375⟩,⟨⟨(R u103 Z344 103),(R Z5237 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),(R Z6610 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2253,Z3719⟩,⟨⟨Z551,(R (R Z5462 u62 62) u126 126),Z551,Z551⟩,⟨Z1425,(R (R Z7075 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2514 113),(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z4896 u62 62) u126 126),Z35,Z35⟩,⟨Z922,(R (R (R Z5841 u62 62) u106 106) u126 126),Z922,Z922⟩,⟨Z1723,Z7490,Z1723,Z1723⟩,(R u60 Z2962 60)⟩,⟨⟨Z194,(R (R Z5100 u62 62) u126 126),Z194,Z194⟩,⟨(R u93 Z1077 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),Z3467⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5279,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R (R Z6782 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2298 45),Z3816⟩,⟨⟨Z574,(R Z5535 u106 106),Z574,Z574⟩,⟨(R Z1461 u124 124),(R (R Z7296 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2549 113),Z4752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z6022,Z967,Z967⟩,⟨(R u103 Z1809 103),(R Z7707 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 Z3054 60)⟩,⟨⟨Z281,(R (R Z5150 u100 100) u106 106),Z281,Z281⟩,⟨(R Z1143 u88 88),Z6394,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2159,Z3564⟩,⟨⟨Z475,Z5347,Z475,Z475⟩,⟨Z1382,Z6832,Z1382,Z1382⟩,(R u45 Z2336 45),Z3881⟩,⟨⟨Z606,Z5599,Z606,Z606⟩,⟨(R u93 Z1496 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2586 49),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5010 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z995 24),Z6094,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,(R (R Z7775 u64 64) u104 104),Z1833,Z1833⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z299,Z5208,Z299,Z299⟩,⟨(R u24 Z1202 24),(R Z6530 u64 64),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2235,Z3635⟩,⟨⟨Z512,(R Z5424 u106 106),Z512,Z512⟩,⟨Z1409,(R (R Z6935 u16 16) u80 80),Z1409,Z1409⟩,(R (R Z2482 u104 104) u111 111),Z4314⟩,⟨⟨(R Z695 u16 16),(R Z5666 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2678 u100 100) u124 124),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4852 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5756 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z7472 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩,⟨⟨Z173,Z5073,Z173,Z173⟩,⟨Z1025,Z6238,Z1025,Z1025⟩,Z1969,Z3422⟩,⟨⟨Z353,(R Z5248 u100 100),Z353,Z353⟩,⟨Z1304,(R (R Z6626 u64 64) u104 104),Z1304,Z1304⟩,Z2257,Z3760⟩,⟨⟨Z557,(R Z5474 u106 106),Z557,Z557⟩,⟨(R u60 Z1431 60),(R Z7106 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2519 113),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4919 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5958,Z927,Z927⟩,⟨Z1737,Z7517,Z1737,Z1737⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u65 Z232 65),Z5115,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R (R Z6334 u16 16) u80 80) u119 119),Z1091,Z1091⟩,(R (R Z2053 u39 39) u56 56),Z3493⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5298,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1353,(R (R Z6786 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2314 109),Z3821⟩,⟨⟨Z581,(R Z5546 u100 100),Z581,Z581⟩,⟨(R u29 Z1469 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2553 113),Z4757⟩⟩,⟨⟨⟨Z87,(R (R Z4977 u62 62) u126 126),Z87,Z87⟩,⟨Z979,(R (R Z6042 u16 16) u80 80),Z979,Z979⟩,⟨Z1821,Z7715,Z1821,Z1821⟩,(R u60 Z3061 60)⟩,⟨⟨Z287,(R Z5173 u106 106),Z287,Z287⟩,⟨(R Z1147 u88 88),(R Z6418 u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2198,Z3575⟩,⟨⟨Z488,Z5368,Z488,Z488⟩,⟨Z1388,Z6842,Z1388,Z1388⟩,(R u109 Z2364 109),Z4136⟩,⟨⟨(R Z613 u80 80),(R Z5608 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2590 49),Z4786⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5016 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,Z6130,Z999,Z999⟩,⟨Z1837,(R Z7805 u104 104),Z1837,Z1837⟩,(R u127 Z3300 127)⟩,⟨⟨Z328,(R Z5212 u100 100),Z328,Z328⟩,⟨(R u24 Z1207 24),Z6546,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z2240 u111 111),Z3644⟩,⟨⟨Z531,Z5431,Z531,Z531⟩,⟨Z1413,(R (R Z6941 u16 16) u80 80),Z1413,Z1413⟩,(R u49 Z2490 49),Z4326⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5691 u62 62) u106 106) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2734,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4861 u100 100) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨Z181,Z5083,Z181,Z181⟩,⟨Z1035,(R Z6262 u104 104),Z1035,Z1035⟩,(R Z1973 u104 104),Z3451⟩,⟨⟨(R u24 Z359 24),Z5259,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1322,(R Z6674 u119 119),Z1322,Z1322⟩,(R u60 Z2261 60),Z3765⟩,⟨⟨Z562,(R (R Z5497 u62 62) u126 126),Z562,Z562⟩,⟨Z1441,(R (R Z7192 u16 16) u80 80),Z1441,Z1441⟩,(R u49 Z2524 49),(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4942 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z5978,Z932,Z932⟩,⟨(R (R Z1762 u100 100) u106 106),Z7581,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u60 Z3009 60)⟩,⟨⟨Z261,Z5122,Z261,Z261⟩,⟨(R u24 Z1108 24),Z6362,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 Z2122 109),Z3500⟩,⟨⟨(R u65 Z440 65),(R Z5317 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z6803,Z1357,Z1357⟩,(R u109 Z2324 109),Z3858⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z6062,Z986,Z986⟩,⟨Z1825,(R Z7733 u104 104),Z1825,Z1825⟩,(R u60 Z3068 60)⟩,⟨⟨Z291,Z5193,Z291,Z291⟩,⟨(R u24 Z1158 24),(R Z6434 u119 119),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2212,Z3614⟩,⟨⟨Z499,(R Z5377 u100 100),Z499,Z499⟩,⟨Z1395,(R Z6856 u104 104),Z1395,Z1395⟩,(R u45 Z2395 45),Z4254⟩,⟨⟨(R Z617 u80 80),(R Z5633 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2605 113),(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5040 u62 62) u106 106) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,(R (R Z6174 u16 16) u80 80),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7842 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3339⟩,⟨⟨(R u103 Z333 103),(R (R Z5220 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1215 24),Z6562,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2244,Z3672⟩,⟨⟨Z542,(R Z5436 u106 106),Z542,Z542⟩,⟨(R u60 Z1417 60),(R Z6951 u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2506 113),Z4336⟩,⟨⟨(R Z745 u16 16),(R (R Z5710 u100 100) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u120 Z2764 120),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4883 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R (R (R Z5800 u62 62) u106 106) u126 126),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z190 u100 100),(R Z5092 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1040 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u103 Z2016 103),Z3460⟩,⟨⟨Z366,(R (R Z5266 u62 62) u126 126),Z366,Z366⟩,⟨Z1335,Z6724,Z1335,Z1335⟩,(R (R Z2291 u106 106) u124 124),Z3800⟩,⟨⟨Z567,(R Z5522 u100 100),Z567,Z567⟩,⟨Z1450,(R (R Z7200 u16 16) u80 80),Z1450,Z1450⟩,(R u49 Z2529 49),Z4739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4953,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z6006,Z941,Z941⟩,⟨(R Z1788 u39 39),(R (R Z7629 u64 64) u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u127 Z3042 127)⟩,⟨⟨Z270,(R Z5141 u106 106),Z270,Z270⟩,⟨Z1128,Z6378,Z1128,Z1128⟩,Z2151,Z3545⟩,⟨⟨Z455,(R (R Z5325 u62 62) u126 126),Z455,Z455⟩,⟨Z1368,Z6815,Z1368,Z1368⟩,(R u45 Z2330 45),Z3864⟩,⟨⟨Z599,(R Z5588 u100 100),Z599,Z599⟩,⟨(R u93 Z1490 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2576 49),Z4771⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5000 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,Z6078,Z991,Z991⟩,⟨Z1829,(R (R Z7747 u64 64) u104 104),Z1829,Z1829⟩,(R u127 Z3244 127)⟩,⟨⟨Z295,(R Z5198 u100 100),Z295,Z295⟩,⟨(R (R Z1196 u88 88) u119 119),Z6498,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,Z2224,Z3619⟩,⟨⟨(R Z508 u106 106),(R (R Z5406 u62 62) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1404,Z6863,Z1404,Z1404⟩,(R (R Z2458 u16 16) u64 64),Z4278⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5653 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2628,Z4802⟩⟩,⟨⟨⟨Z159,Z5058,Z159,Z159⟩,⟨(R u24 Z1007 24),Z6194,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1937,Z3353⟩,⟨⟨Z340,(R Z5228 u106 106),Z340,Z340⟩,⟨Z1254,Z6582,Z1254,Z1254⟩,(R u60 Z2248 60),Z3707⟩,⟨⟨Z546,(R (R Z5452 u62 62) u126 126),Z546,Z546⟩,⟨Z1421,(R Z7009 u104 104),Z1421,Z1421⟩,(R u113 Z2510 113),(R Z4382 u100 100)⟩,⟨⟨Z750,(R (R Z5723 u62 62) u126 126),Z750,Z750⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R (R Z7464 u16 16) u80 80) u104 104) u119 119),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u120 Z2776 120),Z4829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4844,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z5741 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7469 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z166,(R Z5066 u106 106),Z166,Z166⟩,⟨Z1019,(R Z6218 u119 119),Z1019,Z1019⟩,Z1956,Z3382⟩,⟨⟨(R u103 Z345 103),Z5242,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),(R (R Z6614 u104 104) u119 119),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2254 60),Z3756⟩,⟨⟨Z554,(R Z5464 u100 100),Z554,Z554⟩,⟨(R u60 Z1426 60),(R (R Z7077 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2515 113),Z4470⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4911 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,(R (R (R Z5845 u62 62) u106 106) u126 126),Z923,Z923⟩,⟨Z1734,Z7495,Z1734,Z1734⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),Z5104,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2041,Z3488⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5283 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1348,(R (R Z6783 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2302 45),Z3817⟩,⟨⟨Z575,Z5537,Z575,Z575⟩,⟨(R Z1462 u124 124),(R (R Z7298 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2550 113),Z4753⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4964 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R Z6026 u64 64),Z968,Z968⟩,⟨(R Z1815 u100 100),(R (R Z7708 u104 104) u119 119),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u60 Z3055 60)⟩,⟨⟨Z284,(R Z5152 u100 100),Z284,Z284⟩,⟨(R Z1144 u88 88),(R Z6398 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2162,Z3566⟩,⟨⟨Z478,(R (R Z5350 u62 62) u126 126),Z478,Z478⟩,⟨Z1383,Z6839,Z1383,Z1383⟩,(R u45 Z2338 45),Z4008⟩,⟨⟨Z607,(R Z5601 u106 106),Z607,Z607⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7418 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2587 49),Z4779⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5012 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z996 24),(R (R Z6110 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,(R Z7797 u104 104),Z1834,Z1834⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z300,Z5209,Z300,Z300⟩,⟨(R u24 Z1203 24),Z6534,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z2236 u111 111),Z3639⟩,⟨⟨Z518,Z5425,Z518,Z518⟩,⟨Z1410,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1410,Z1410⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z4316⟩,⟨⟨Z696,(R (R (R Z5670 u62 62) u100 100) u126 126),Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z7450 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2682 49),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z175,Z5074,Z175,Z175⟩,⟨Z1029,Z6242,Z1029,Z1029⟩,Z1970,Z3432⟩,⟨⟨Z354,Z5249,Z354,Z354⟩,⟨Z1307,(R Z6638 u119 119),Z1307,Z1307⟩,(R u60 Z2258 60),Z3762⟩,⟨⟨Z559,Z5475,Z559,Z559⟩,⟨(R u60 Z1432 60),(R (R Z7148 u104 104) u119 119),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2521 113),(R (R Z4562 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4926,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,Z5962,Z929,Z929⟩,⟨(R (R Z1759 u100 100) u106 106),Z7554,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z5117 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z6342 u16 16) u80 80),Z1095,Z1095⟩,Z2083,Z3495⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5301 u62 62) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1354,(R (R Z6787 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2315 109),Z3823⟩,⟨⟨Z585,(R (R (R Z5549 u62 62) u100 100) u126 126),Z585,Z585⟩,⟨(R u29 Z1473 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2554 113),(R Z4758 u100 100)⟩⟩,⟨⟨⟨Z88,Z4979,Z88,Z88⟩,⟨Z980,Z6046,Z980,Z980⟩,⟨Z1822,(R Z7722 u64 64),Z1822,Z1822⟩,(R u60 Z3062 60)⟩,⟨⟨Z288,(R (R (R Z5176 u62 62) u106 106) u126 126),Z288,Z288⟩,⟨Z1148,Z6422,Z1148,Z1148⟩,Z2199,Z3578⟩,⟨⟨Z491,(R (R Z5371 u62 62) u126 126),Z491,Z491⟩,⟨Z1389,(R Z6847 u64 64),Z1389,Z1389⟩,(R (R Z2381 u106 106) u126 126),Z4138⟩,⟨⟨(R Z614 u80 80),(R (R Z5610 u100 100) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),Z4788⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1000 24),(R Z6138 u104 104),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1838,(R Z7806 u104 104),Z1838,Z1838⟩,Z3318⟩,⟨⟨Z329,Z5213,Z329,Z329⟩,⟨(R u24 Z1209 24),Z6550,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R Z2241 u111 111),Z3645⟩,⟨⟨Z536,Z5432,Z536,Z536⟩,⟨Z1414,(R (R Z6944 u16 16) u80 80),Z1414,Z1414⟩,(R u49 Z2491 49),Z4328⟩,⟨⟨(R Z720 u80 80),(R (R Z5696 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2756 u56 56) u62 62),(R Z4816 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4863 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z5774 u100 100),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7480 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2893⟩,⟨⟨Z184,Z5088,Z184,Z184⟩,⟨(R Z1036 u88 88),(R Z6278 u119 119),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1974 u104 104),Z3452⟩,⟨⟨Z360,(R Z5261 u106 106),Z360,Z360⟩,⟨Z1327,(R Z6690 u119 119),Z1327,Z1327⟩,(R u60 Z2262 60),Z3793⟩,⟨⟨Z563,(R (R Z5501 u62 62) u126 126),Z563,Z563⟩,⟨Z1442,(R (R Z7195 u16 16) u80 80),Z1442,Z1442⟩,(R u49 Z2525 49),(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,Z5986,Z933,Z933⟩,⟨(R Z1763 u106 106),Z7582,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z3037 127)⟩,⟨⟨Z262,(R (R Z5125 u62 62) u126 126),Z262,Z262⟩,⟨(R u24 Z1111 24),Z6366,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u109 Z2128 109),Z3501⟩,⟨⟨(R u65 Z441 65),Z5318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z6808,Z1358,Z1358⟩,(R u109 Z2326 109),Z3859⟩,⟨⟨(R Z591 u16 16),(R (R Z5575 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),Z4768⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4989 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,Z6066,Z988,Z988⟩,⟨Z1826,(R Z7740 u64 64),Z1826,Z1826⟩,(R u60 Z3072 60)⟩,⟨⟨Z292,Z5194,Z292,Z292⟩,⟨Z1160,Z6438,Z1160,Z1160⟩,Z2214,Z3615⟩,⟨⟨Z502,(R (R (R Z5380 u62 62) u100 100) u126 126),Z502,Z502⟩,⟨Z1396,(R Z6857 u104 104),Z1396,Z1396⟩,Z2435,Z4256⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),Z4799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z6178,Z1004,Z1004⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7852 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3341⟩,⟨⟨Z334,Z5224,Z334,Z334⟩,⟨(R u24 Z1218 24),(R Z6566 u64 64),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u60 Z2245 60),Z3689⟩,⟨⟨Z543,(R (R Z5441 u62 62) u126 126),Z543,Z543⟩,⟨Z1418,Z6985,Z1418,Z1418⟩,(R u113 Z2507 113),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R Z746 u16 16),(R Z5712 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2770,(R (R Z4824 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4884 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R (R Z5805 u62 62) u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z191 u100 100),Z5093,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1041 u88 88),(R (R Z6306 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),Z3462⟩,⟨⟨(R u24 Z369 24),(R Z5271 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1336,(R (R Z6749 u16 16) u80 80),Z1336,Z1336⟩,(R (R (R Z2292 u100 100) u106 106) u124 124),Z3810⟩,⟨⟨Z568,(R (R Z5530 u62 62) u126 126),Z568,Z568⟩,⟨Z1451,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u49 Z2530 49),(R Z4741 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4954,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z6010,Z958,Z958⟩,⟨Z1789,Z7690,Z1789,Z1789⟩,(R u127 Z3043 127)⟩,⟨⟨Z275,Z5143,Z275,Z275⟩,⟨Z1131,Z6382,Z1131,Z1131⟩,Z2152,Z3546⟩,⟨⟨Z459,Z5335,Z459,Z459⟩,⟨Z1370,Z6829,Z1370,Z1370⟩,(R u45 Z2331 45),Z3866⟩,⟨⟨Z600,Z5593,Z600,Z600⟩,⟨(R u93 Z1491 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2577 49),Z4772⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5005 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z6082,Z992,Z992⟩,⟨Z1830,Z7748,Z1830,Z1830⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z296,Z5202,Z296,Z296⟩,⟨(R (R Z1197 u88 88) u119 119),(R Z6502 u104 104),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,Z2225,Z3620⟩,⟨⟨(R Z509 u106 106),(R (R Z5410 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1406,Z6866,Z1406,Z1406⟩,(R (R Z2459 u16 16) u64 64),(R Z4286 u106 106)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5654,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2651 u56 56),(R Z4803 u100 100)⟩⟩,⟨⟨⟨Z162,Z5059,Z162,Z162⟩,⟨(R u24 Z1008 24),Z6198,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1940,Z3357⟩,⟨⟨(R u103 Z341 103),Z5229,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),(R Z6586 u119 119),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2249,Z3708⟩,⟨⟨Z547,Z5455,Z547,Z547⟩,⟨(R u60 Z1422 60),Z7016,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2511 113),(R Z4384 u100 100)⟩,⟨⟨Z767,(R Z5732 u106 106),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2785 u126 126),(R (R Z4836 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23787 ok23787)
