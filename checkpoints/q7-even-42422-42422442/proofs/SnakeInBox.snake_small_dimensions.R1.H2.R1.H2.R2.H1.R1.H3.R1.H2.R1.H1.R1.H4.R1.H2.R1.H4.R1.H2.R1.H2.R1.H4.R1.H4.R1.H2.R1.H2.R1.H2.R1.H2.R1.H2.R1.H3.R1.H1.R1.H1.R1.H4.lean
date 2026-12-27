import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 9076536752677232869390) (lf 57349)) (node (lf 4362313753) (lf 1008901984982138926) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 8855446047466539712540) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 698140415144149006) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9740205143286557491204) (lf 3424565) (lf 792723699739787300) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 1008892088102420508) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852041) (lf 139654889193596) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 137999715794980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3244397) (lf 9076870037741356564528) (lf 11745222791)) (node (lf 3691421747) (lf 98966247473176) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 9297978767246163886132) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 1130534360702631992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 774702703288090648) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 9372080980121890029592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 96767426125872) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 140753327317100) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1204359) (lf 3244301) (lf 1153052356020912142) (lf 1204359)) (node (lf 10773348927598900822020) (lf 900825483422752832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1098963530759962638) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3473729) (lf 7969876235535350530084) (lf 1006739467)) (node (lf 25841409253391) (lf 864785696119324716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 7527136367765052981292) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1130504672680280102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570224147) (lf 3424633) (lf 1153052358839484472) (lf 5570224147)) (node (lf 31339638464533) (lf 8264916047727113371672) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 8265042165009354391606) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363561) (lf 1130537660042870852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48932092846103) (lf 783715955829489692) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 7527046286976412385308) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 882790748243132424) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 8559964864919107715080) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 6493992586751244533782) (lf 4630814725)) (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 105565330604086) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 1130533258775068692) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 1153040262869221412) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 1008911879311720512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 8855446056262632734764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 3408255) (lf 140753326932048) (lf 86321931657363)) (node (lf 134702591025301) (lf 9297969744653746339864) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384979) (lf 9298122889031309770816) (lf 14564384979) (lf 14564384979)) (node (lf 16577880243) (lf 138005219033168) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007063) (lf 11544059948) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 140747891343368) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529086) (lf 1044909887320621064) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1153049058022850582) (lf 2617368583)) (node (lf 26941055131685) (lf 810731505474502680) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761481) (lf 131954818023496) (lf 1761481) (lf 1761481)) (node (lf 1908967) (lf 1130533258909286422) (lf 1908967) (lf 1908967))) (node (node (lf 112711552966797) (lf 3539291) (lf 9076626843361478115376) (lf 112711552966797)) (node (lf 97318524526737) (lf 1144052853481914492) (lf 97318524526737) (lf 97318524526737)) (node (lf 1958031) (lf 9298059828740921819182) (lf 1958031) (lf 1958031)) (node (lf 13503521126143666995246) (lf 1130534360165761072) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6641530511650192507012) (lf 100066498052150) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 8855337958876459368472) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 9372081006510169096264) (lf 5973401625) (lf 5973401625)) (node (lf 8523800631) (lf 1130533264412213352) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537050976269) (lf 810742501865848876) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 8855301932278463594524) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 85221547048972) (lf 1827031) (lf 1827031)) (node (lf 141304358904001) (lf 1153011673955860492) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 9076590795872761413646) (lf 286727)) (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 9372026939125384740892) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1130504671069667342) (lf 827427) (lf 827427))) (node (node (lf 110510650499207) (lf 3506487) (lf 8781442902787499622436) (lf 110510650499207)) (node (lf 8707709976289488486564) (lf 11543904300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532535098123517960) (lf 8264925065921484406828) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 1130531060825522212) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 3244399) (lf 882806687403638840) (lf 97316511015049)) (node (lf 16308936883) (lf 112160387203096) (lf 16308936883) (lf 16308936883)) (node (lf 16443449555) (lf 9298023803242437673012) (lf 16443449555) (lf 16443449555)) (node (lf 62129856913457) (lf 140749837656120) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026202252887867526) (lf 819738699561877528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 698136016694919176) (lf 778315) (lf 778315)) (node (lf 7852466233) (lf 1108016360619688046) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1335443) (lf 3260687) (lf 6493992585651732906004) (lf 1335443)) (node (lf 810742502000967812) (lf 1008911876090257472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362543153) (lf 123156980039726) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 1130493676355878932) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3195205) (lf 9076680879959936892964) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1144008873016803372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 9298023798844391161900) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 137999850012710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3539321) (lf 1107993268392165444) (lf 12013723795)) (node (lf 64324987297813) (lf 6641611576436974796824) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679371776148) (lf 8855401025763917086774) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303419347121) (lf 140754334285892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31337759285257) (lf 819740898585133084) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897460) (lf 6715398554930970476572) (lf 105565532897460) (lf 105565532897460)) (node (lf 1663131) (lf 972862740790706184) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 738665111048454152) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 7969732112650693017622) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 3342673) (lf 9003074047650059616292) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 918844284810657864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 9372080991117006307372) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1130504673351368752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312403) (lf 3539327) (lf 8781713156148537688168) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 8855256894083166552088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 9298239982621621616704) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 1130531064315183192) (lf 8389566517) (lf 8389566517))) (node (node (lf 119309428007049) (lf 12886237248) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130484879725854732) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 9003074032256896827400) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 1153052356557783062) (lf 11208302727)) (node (lf 59926672416781) (lf 918817896531591192) (lf 59926672416781) (lf 59926672416781)) (node (lf 1892567) (lf 131955086458956) (lf 1892567) (lf 1892567)) (node (lf 16040911015) (lf 1130538756467507222) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 1062946276331094064) (lf 7527046286980976582794)) (node (lf 132503030849681) (lf 6641530511643681980440) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192781) (lf 8265105211006091182126) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1130538758212337712) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691192343) (lf 109960827043907) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 8855355973274968883224) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438467608) (lf 9298167931624653324364) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310323383) (lf 1130537662458789992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990878240020267148) (lf 900814488306475052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 7896107269240841109532) (lf 4094074909) (lf 4094074909)) (node (lf 6510338137) (lf 1044920335097200652) (lf 6510338137) (lf 6510338137)) (node (lf 141304224555201) (lf 6051207674188580175886) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 9076626824669780443150) (lf 286739)) (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 100067101294636) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 137998239399950) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3359035) (lf 7231952429390097743908) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 13422952520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 8264952087519248678956) (lf 15638143177) (lf 15638143177)) (node (lf 15906726059) (lf 1130534359360454692) (lf 15906726059) (lf 15906726059))) (node (node (lf 792713258540826760) (lf 3408241) (lf 1044936275599687736) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 138548666662936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400341) (lf 8265105214304626065460) (lf 16443400341) (lf 16443400341)) (node (lf 62129722499121) (lf 1130522266879852612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910037) (lf 918817891968114712) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643)) (node (lf 1693418338862694456) (lf 140753998405750) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 918844286085726280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 100067638165556) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1130504671472320532) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 1071946878650286116) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 864790094165835828) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921869) (lf 8855337969871575646252) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944596496403) (lf 3391869) (lf 9076861041537218084932) (lf 15944596496403)) (node (lf 93091568025196665124454420) (lf 8855220865286147522584) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269854576788) (lf 9372026953419035902006) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1153054011731837104) (lf 138004279394384) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5973155865) (lf 918820090991370268) (lf 5973155865) (lf 5973155865)) (node (lf 105565532881048) (lf 7895990175650529263644) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 1062934733338279944) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 8560117987306438590472) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6494001593950499291158) (lf 11074183301)) (node (lf 7181017131) (lf 1135030259721961539) (lf 7181017131) (lf 7181017131)) (node (lf 11953940559313576148996) (lf 117660629778496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 882790749182656534) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3490135) (lf 792724799251415078) (lf 95117487743109)) (node (lf 62125695688749) (lf 1135017066924834888) (lf 62125695688749) (lf 62125695688749)) (node (lf 990904631520952460) (lf 7527091332868290822190) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368015970476) (lf 138000521101360) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537345173) (lf 85771571191836) (lf 9076897092324469669996) (lf 10537345173)) (node (lf 9002857885867424645268) (lf 7527136356769936703512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038103) (lf 9298077857433082495048) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 1130534362850115672) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 7896026204447548293148) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 747682759690207244) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 6125057699778824273932) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1171591) (lf 3408175) (lf 7231871364596804927524) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1143997877900525592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 131955757547606) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 792723704772952100) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3309923) (lf 8707908134668730171440) (lf 3154239499)) (node (lf 132504104607889) (lf 7526974227183351070744) (lf 132504104607889) (lf 132504104607889)) (node (lf 1513271052884082760) (lf 9371954891426951331886) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773485231) (lf 1130511270958104632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175943) (lf 123154966773827) (lf 3691175943) (lf 3691175943)) (node (lf 135802505339063) (lf 8855401009271242670104) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 9372081008709192351820) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280234678) (lf 140754334580840) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 188431) (lf 1008900885470511148) (lf 188431) (lf 188431)) (node (lf 8389107741) (lf 9371846795140289593372) (lf 8389107741) (lf 8389107741)) (node (lf 6510288977) (lf 1071941932861472780) (lf 6510288977) (lf 6510288977)) (node (lf 1157564759124213952) (lf 6125057700878335901710) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 9076770939857856561166) (lf 1138821)) (node (lf 55528894341157) (lf 900819991971561526) (lf 55528894341157) (lf 55528894341157)) (node (lf 1040447) (lf 131952938975276) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887))) (node (node (lf 900799099506311300) (lf 3522875) (lf 9002839860469435924516) (lf 900799099506311300)) (node (lf 26941189316623) (lf 16107307120) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 7527091331768779194412) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 1130538757407031332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3391859) (lf 9003074058645175894072) (lf 1204243)) (node (lf 64325255864371) (lf 7084324427007554584600) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443449541) (lf 9298239976024551850036) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510795824) (lf 1130533261996294212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 1080947480969371672) (lf 3825410071) (lf 3825410071)) (node (lf 4362543157) (lf 139648446742556) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 792718755695558664) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 8707529810309797806088) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 9076861015148939018260) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 963882476215304259) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 117659824472116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709733) (lf 1130522263658627092) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217674763) (lf 3375437) (lf 8560262117887677497380) (lf 42334217674763)) (node (lf 96218744414351) (lf 900819990696493110) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1130534359494672422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 1071984262045827152) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996333166656897046) (lf 8265060184905422045248) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913395) (lf 138004682096720) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462613) (lf 1080953531236483100) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 9371729701549977747484) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 1098963530357309448) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 7969876220142187741192) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 9076590800270807924758) (lf 1006706695)) (node (lf 11745452171) (lf 702645114417414168) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 139650862661696) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1130522263792844822) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3359067) (lf 1071947978161913894) (lf 112711552868493)) (node (lf 1369155862660497452) (lf 1080976070419546188) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1958091) (lf 8265006131814288850990) (lf 1958091) (lf 1958091)) (node (lf 62129856929839) (lf 1130531061630828592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 94567664214060) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 9298023787849274884120) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 9298167929425630068808) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 140751985139800) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 16912769148) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7379562406379015110684) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 828747552983023628) (lf 1040479) (lf 1040479)) (node (lf 141304359002353) (lf 7969732107153134878732) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1122313) (lf 3244337) (lf 9002758795676143108132) (lf 1122313)) (node (lf 103915728511141) (lf 819740903752515612) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 138553498501216) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 882795697320525860) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 3228009) (lf 8781713125362212110384) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 9297861658262689251352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130531062167699512) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 734172511369134104) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 9298167903037351002136) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 9298240000213807661152) (lf 15101272217) (lf 15101272217)) (node (lf 7986913385) (lf 1130537662727225452) (lf 7986913385) (lf 7986913385))) (node (node (lf 794653) (lf 1135001672419401772) (lf 794653) (lf 794653)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 1107970729880502284) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 738668409583337486) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1153011674090078222) (lf 90117)) (node (lf 6509797401) (lf 1008901980485607470) (lf 6509797401) (lf 6509797401)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877))) (node (node (lf 1188989885655097350) (lf 3359031) (lf 7969786163542802956324) (lf 1188989885655097350)) (node (lf 103915460010125) (lf 1080949682140479516) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874249) (lf 7379481350381815316524) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 972867689868099620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783705509597364358) (lf 3309933) (lf 1153052358302613552) (lf 783705509597364358)) (node (lf 3557187603) (lf 100065759117336) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 9371765743541136310324) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1098979474550980664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 819738705199775878) (lf 810737553325326360) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 94568469331996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 129752774959212) (lf 761939) (lf 761939)) (node (lf 7986683961) (lf 140753327054956) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1335431) (lf 3326221) (lf 6051207677487115059220) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 918839882200670272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 109962840309806) (lf 17114325175) (lf 17114325175)) (node (lf 1089999768121016482) (lf 1107970730014720014) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 2885804043) (lf 3522881) (lf 8560172045895129923620) (lf 2885804043)) (node (lf 34637770711055) (lf 900814493138354220) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 7896071249239915102252) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930605) (lf 882796796832153638) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10109185075051545919507) (lf 3449251) (lf 1153055657374416952) (lf 10109185075051545919507)) (node (lf 64325255864357) (lf 8855211858086892765208) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482261) (lf 8265060179407863906358) (lf 16443482261) (lf 16443482261)) (node (lf 132507192074417) (lf 1107993270875504708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677893641) (lf 810737553593761820) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 8264916049926136627228) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 8707538817509052563464) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 6789140491931134230550) (lf 9463472261)) (node (lf 1035927981531652258) (lf 1144026463994478659) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1071941933398343700) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121271134789636) (lf 3211601) (lf 8781695104366632828964) (lf 9887797121271134789636)) (node (lf 8781505959783715651750) (lf 1080969473349779520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 9298167914032467279916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 140748629696550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190675) (lf 3441023) (lf 9076861052532334362712) (lf 99516071190675)) (node (lf 134702859460757) (lf 9371756720948718764056) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967054551) (lf 8855446067257749012544) (lf 14967054551) (lf 14967054551)) (node (lf 9224480056519836713138) (lf 17181139024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 11678277678) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 7896017197248293535772) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 140754333794312) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902398014) (lf 1107960283043332104) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 9003074039953478221846) (lf 2617434119)) (node (lf 24741897609229) (lf 819738704729260056) (lf 24741897609229) (lf 24741897609229)) (node (lf 1892553) (lf 138551887888456) (lf 1892553) (lf 1892553)) (node (lf 15638257831) (lf 1071941933532561430) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 1153022671488221232) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 85772107743256) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783528078) (lf 9371846805035894243374) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503584177088541540398) (lf 1098975076504469552) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1237015) (lf 105564056191040) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9298059816646293913624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 8265105227498765598796) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 1071984265065775208) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020038557708) (lf 810742495423397932) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 137998105182220) (lf 17114587351) (lf 17114587351)) (node (lf 141304358772929) (lf 8707908114877520871436) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 7969822180245194080270) (lf 548871)) (node (lf 319523) (lf 918833285130903604) (lf 319523) (lf 319523)) (node (lf 532543) (lf 9372080982320913285148) (lf 532543) (lf 532543)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3522871) (lf 9002803831672416895012) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 11678122030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 8855220876281263800364) (lf 14564270277) (lf 14564270277)) (node (lf 7449976939) (lf 1062939682415673380) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 3285391) (lf 8560172056890246201400) (lf 97316510998665)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 8265042163909842763828) (lf 14564352149) (lf 14564352149)) (node (lf 62129856716849) (lf 107762542051396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386017198214) (lf 864780748853870616) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 105563585773596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 1130481580922486792) (lf 1007699) (lf 1007699)) (node (lf 7047159865) (lf 1130538762373087342) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 729663413244969092) (lf 3293455) (lf 6789140490831622602772) (lf 729663413244969092)) (node (lf 1026919682631049378) (lf 1080969471201927232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238779568176) (lf 131953073193006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 747682760227078164) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3227973) (lf 972867685371740196) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 864786795630952494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 9371810775139363586092) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 972868789379727398) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3187075) (lf 8560262135479863541828) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 6715398552731947221016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854691476) (lf 8855446061760190873654) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419314353) (lf 118757658394704) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 48929945329673) (lf 864780749122306076) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 7084333436405832597532) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 1130522262853320712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 7231952413996934955016) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 8560027923010472411158) (lf 10000375941)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 11953940561512800755778) (lf 139650191573046) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369543845) (lf 1130493676490096662) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3359063) (lf 9076861023945032040484) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 963880281084444744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 7084360467899201519662) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 882802294390292528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147925139) (lf 89620399390744) (lf 9076861061328427384936) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 9297978751853001097240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650899) (lf 9372081002112122585152) (lf 16577650899) (lf 16577650899)) (node (lf 16980549875) (lf 1062968269717995608) (lf 16980549875) (lf 16980549875))) (node (node (lf 828746454143238280) (lf 13423108168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 7084369465202851627036) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 698140415009931276) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953183) (lf 9076861008551869251592) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1122439) (lf 3457325) (lf 1153056754604359702) (lf 1122439)) (node (lf 59926403915789) (lf 963853892805378072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761415) (lf 138552156323916) (lf 1761415) (lf 1761415)) (node (lf 2023655) (lf 140747555692566) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 1071953475720052784) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 6715317487938654404632) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 8855401021365870575662) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 140749300785200) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 112159850332227) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 9298077831044803428376) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 9371954907919625748556) (lf 15101272279) (lf 15101272279)) (node (lf 140204310192311) (lf 1108013062084804712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282651873428) (lf 918828892922937388) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 8265042150715703230492) (lf 8389107765) (lf 8389107765)) (node (lf 6510338129) (lf 1130531059214909452) (lf 6510338129) (lf 6510338129)) (node (lf 141303419248833) (lf 6124994650483552600078) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 1071934784022380558) (lf 548883)) (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 972862741193359374) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3391803) (lf 828752496758816804) (lf 110511187435657)) (node (lf 1433647) (lf 13691387980) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 8855247897879028072492) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 1098968479434702884) (lf 16040943819) (lf 16040943819))) (node (node (lf 96766755192972) (lf 3457393) (lf 1062950674377605176) (lf 96766755192972)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 8855401024664405458996) (lf 14832836805) (lf 14832836805)) (node (lf 62129454063665) (lf 1044942876092203076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 963853888912908312) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 123155772080156) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 1130493675550572552) (lf 1810635) (lf 1810635)) (node (lf 1693418338057388088) (lf 140754334695542) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 828743700665794580) (lf 2483101701)) (node (lf 1368103) (lf 1008916274136809539) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 105565196386356) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 882790749048438804) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3375433) (lf 1098968476817162276) (lf 1155085)) (node (lf 131403519221927) (lf 900818891184865332) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 9298059827641410191404) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1062940781927301158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29138736029715) (lf 3416479) (lf 1044953867785797712) (lf 29138736029715)) (node (lf 93091568025198314593222676) (lf 9297942723055982067736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 7896107289032050409536) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804336) (lf 129752774836304) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 48932092846089) (lf 963856087936163868) (lf 48932092846089) (lf 48932092846089)) (node (lf 499763) (lf 8264925057125391384604) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1130533257969762312) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653533) (lf 9076626821371245559816) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 8781397859094644441110) (lf 13221666949)) (node (lf 11745468587) (lf 1144037459110920259) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512599404548) (lf 123158187999296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 1130511268676403222) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3539287) (lf 9076590809066900946982) (lf 112709673787525)) (node (lf 62126769446959) (lf 1144024266179592264) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464460) (lf 7896026214343152943150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 972874286937866288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190661) (lf 1179683) (lf 1153056760375722092) (lf 99516071190661)) (node (lf 1499191) (lf 7896071238244798824472) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 9371864833728054919240) (lf 16577650839) (lf 16577650839)) (node (lf 139104664461493) (lf 1130537661385048152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684850667656) (lf 15033720928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 8264961085922410414108) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1130494775330652172) (lf 794719) (lf 794719)) (node (lf 9445881521099733975230) (lf 6789140486433576091660) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 747687703466000420) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 10470162460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 138552827412566) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161895) (lf 1130500274499485732) (lf 7584161895) (lf 7584161895))) (node (node (lf 1215997189164187654) (lf 3342691) (lf 8781695110963702595632) (lf 1215997189164187654)) (node (lf 864788446912544912) (lf 7895909108658213191704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271053890756684) (lf 9298239972726016966702) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040943791) (lf 138001057972280) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 131952335257712) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 9298122867041077215256) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 9298167937122211463254) (lf 123709622509721) (lf 123709622509721)) (node (lf 1112522164304265398) (lf 1071986464089030764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1288081174635397134) (lf 1008900880973979692) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953559221) (lf 7896125283639350624284) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1130534357749841932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9482770506746634698944) (lf 6493992582353198022670) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1204357) (lf 3522827) (lf 1153049057485979662) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1008906383028650038) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130533258372415502) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3350935) (lf 9076626836764408348708) (lf 900803497552822404)) (node (lf 61026184060967) (lf 16912613500) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140748495478820) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3252619) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 29140480991253) (lf 7379472332187444281368) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564237461) (lf 9372026952319524274228) (lf 14564237461) (lf 14564237461)) (node (lf 13577312604388730732592) (lf 1071964473856475204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 1134990677303123992) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 6420241642551826022428) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1130500272620437512) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 1153002877594271752) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3227927) (lf 1153051256911921172) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1008918473160097827) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 123157382692916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3391821) (lf 8781623046772594769956) (lf 42334217805837)) (node (lf 131403384971431) (lf 1080963975791640630) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8855355984270085161004) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1098969578946330662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 1108013059601662032) (lf 10182728842672787832836)) (node (lf 134702859493557) (lf 7527082313574408159256) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 8855355995265201438784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395719213236274) (lf 134150821412944) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307280507029) (lf 1080949679992627228) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 6715425576528734748700) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 1130537656016338952) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 8560172030501967134728) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1153018271696814102) (lf 1543577607)) (node (lf 15772016811) (lf 10201727000) (lf 15772016811) (lf 15772016811)) (node (lf 13490495621) (lf 112163608428616) (lf 13490495621) (lf 13490495621)) (node (lf 7986798631) (lf 1044920335768289302) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3391835) (lf 9076861025044543668262) (lf 95118293049477)) (node (lf 1369155863667154990) (lf 1144026465202847820) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1663119) (lf 9298023799943902789678) (lf 1663119) (lf 1663119)) (node (lf 69826572574767) (lf 1062946279485440048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312389) (lf 95668451541038) (lf 10537312389) (lf 10537312389)) (node (lf 65424767508503) (lf 9371810764144247308312) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 9371954905720602493000) (lf 6510288983) (lf 6510288983)) (node (lf 8523800691) (lf 140751984877656) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 7527136358968959959068) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130504670935449612) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 8560027917512914272268) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 9076545771971115532324) (lf 1188963496369373188)) (node (lf 97318390243469) (lf 864776900026302492) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 139653010145376) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1130511269615927332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3309929) (lf 9003074054247129382960) (lf 9731956871)) (node (lf 1080969475564880016) (lf 9371648634557661675544) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5839151123) (lf 7527091336166825705524) (lf 5839151123) (lf 5839151123)) (node (lf 17114718383) (lf 1062950677531951160) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615582834823) (lf 702645109250031640) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 9371954879332323426328) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 9372026976508780085344) (lf 14564270233) (lf 14564270233)) (node (lf 7986913369) (lf 1108015261108060268) (lf 7986913369) (lf 7986913369))) (node (node (lf 532505) (lf 1144008871808360492) (lf 532505) (lf 532505)) (node (lf 12685058221) (lf 9371864809538799108124) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 1130538755796418572) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 7969732108252646506510) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 747675608838094862) (lf 155653)) (node (lf 6510092313) (lf 1080959579020197934) (lf 6510092313) (lf 6510092313)) (node (lf 16980091037) (lf 9371954881531346681884) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 747682759824424974) (lf 876645) (lf 876645))) (node (node (lf 1188989885655097348) (lf 3408183) (lf 8560081973902582349860) (lf 1188989885655097348)) (node (lf 130303739076749) (lf 1134992877669023772) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 7527055302971760164908) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033582792) (lf 1130522264732368932) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 79724190736521) (lf 3162479) (lf 1153055656837546032) (lf 79724190736521)) (node (lf 12282405043) (lf 105563317338136) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 8265006135112823734324) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946225) (lf 1130537659237564472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963853893275631750) (lf 810731500307120152) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 95667980976156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931)) (node (lf 7852597337) (lf 1099009161364930670) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1204363) (lf 3162383) (lf 8707538824106122330132) (lf 1204363)) (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 112161863598126) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 698140415546802196) (lf 1876069) (lf 1876069))) (node (node (lf 9814001136676590682123) (lf 3547567) (lf 8781532974780047196196) (lf 9814001136676590682123)) (node (lf 61026049777679) (lf 918828891647868972) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 8265006130714777223212) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 1130511269750145062) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 3473785) (lf 972885277557784644) (lf 10134659219)) (node (lf 64325255864341) (lf 9297933715856727310360) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 8855355989767643299894) (lf 16443285653) (lf 16443285653)) (node (lf 141303419363505) (lf 1130538759554515012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410069) (lf 810733699330375708) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 8855211860285916020764) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 85221278613512) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 1153003977105915912) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 7231862349700968775702) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1008923970718318659) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130537656821645332) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3244369) (lf 9003056033251550101540) (lf 86321394720907)) (node (lf 8781442908838841073806) (lf 1135012668878323776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 9371954890327439704108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 140754334040102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876947) (lf 3473791) (lf 1153051261475323992) (lf 10268876947)) (node (lf 134702322458773) (lf 7084369463003828371480) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667287) (lf 9298167925027583557696) (lf 16577667287) (lf 16577667287)) (node (lf 2007157) (lf 17181925456) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 12080930868) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 698136016963354636) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 8560262102494514708488) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9076861016248450646038) (lf 9597689991)) (node (lf 26941055082509) (lf 864774701003046936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646727) (lf 139651399532616) (lf 1646727) (lf 1646727)) (node (lf 16577847527) (lf 1130534358420930582) (lf 16577847527) (lf 16577847527))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 1153029268558086192) (lf 7526974222789667537028)) (node (lf 106114751783057) (lf 6346382606463792283672) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395977) (lf 8265060175009817395246) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182190) (lf 1130537658700693552) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1677910035) (lf 105562780491840) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 9371846792941266337816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 8855401037858544992332) (lf 6510288921) (lf 6510288921)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 864785690951942188) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 9371810766343270563868) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 972862741059141644) (lf 2089183) (lf 2089183)) (node (lf 141304224686305) (lf 9076861010750892507148) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8560117990604973473806) (lf 155659)) (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130511268139532302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3211577) (lf 9076590807967389319204) (lf 84122371432581)) (node (lf 8707709976289488486540) (lf 12080775220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 7084360466799689891884) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 1130533259848810532) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 3342703) (lf 9076680890955053170744) (lf 792713258540826760)) (node (lf 16308953267) (lf 123155503644696) (lf 16308953267) (lf 16308953267)) (node (lf 16443400389) (lf 8265060178308352278580) (lf 16443400389) (lf 16443400389)) (node (lf 62129722695761) (lf 138001863278660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 864774695835664408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770111562) (lf 698139315229851656) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1693418338862825560) (lf 1130538762775740532) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1089541) (lf 3326223) (lf 738671708118220820) (lf 1089541)) (node (lf 1026915284114751620) (lf 1135012667535679552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 138550143057966) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 1130494775867523092) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3260741) (lf 1044925280483409956) (lf 11476787339)) (node (lf 97318524510375) (lf 900815592649981998) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 7527172396562072010796) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 1130522264866586662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 7084333434206809341976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070428668052) (lf 9371954895824997842998) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1153054011731837160) (lf 138003205521488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410057) (lf 864776894858919964) (lf 3825410057) (lf 3825410057)) (node (lf 101717040857240) (lf 7379481341585722294300) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810525) (lf 1044920334828765192) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 828737103596027912) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 9002749780780306956310) (lf 11074117765)) (node (lf 3154485291) (lf 1080987066810892384) (lf 3154485291) (lf 3154485291)) (node (lf 11953832472922519257092) (lf 109964048269376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041038983332) (lf 747682760361295894) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3408215) (lf 9076897052742051069988) (lf 112710479093899)) (node (lf 1450033) (lf 1008916277358231624) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8264952088618760306734) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1130511270421233712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321931657349) (lf 83572547936280) (lf 1153051262549065832) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 9371765728147973521432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 8265060189303468556360) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576181) (lf 1130533263338471512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972861642219094152) (lf 13691543628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 7379517370382741323804) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 738675560435449868) (lf 16980353181) (lf 16980353181)) (node (lf 141304358887615) (lf 1153056753664835592) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 6494001601647080685604) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 1080947483117223960) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1892487) (lf 139651667968076) (lf 1892487) (lf 1892487)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582788) (lf 3162467) (lf 140749300170800) (lf 7527046286980976582788)) (node (lf 132504104607917) (lf 7084252369413516525592) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 9371909855430677545006) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 140754334122032) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691175955) (lf 117657408553027) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091751) (lf 9371864807339775852568) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 9298239989218691383372) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365782) (lf 1130538761970434152) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 990895282651873420) (lf 918828887084392492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 8855337961075482624028) (lf 4094009373) (lf 4094009373)) (node (lf 6510321753) (lf 1062934733606715404) (lf 6510321753) (lf 6510321753)) (node (lf 1157564759124345056) (lf 6493929531958414721038) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 8560262105793049591822) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1135006070465912884) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 112161729380396) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1044920335231418382) (lf 1876131) (lf 1876131))) (node (node (lf 684626317392527492) (lf 3440955) (lf 7969822192339821985828) (lf 684626317392527492)) (node (lf 26941189349415) (lf 14362476630) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012041) (lf 9297969755648862617644) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1130537657895387172) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755192968) (lf 3482023) (lf 1107986671322398776) (lf 96766755192968)) (node (lf 31339638579237) (lf 6420241640352802766872) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482329) (lf 8855446060660679245876) (lf 16443482329) (lf 16443482329)) (node (lf 13577312605488510992464) (lf 1130531062973005892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 48929945346069) (lf 1008895936929988632) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 131951865233436) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 747682759421771784) (lf 2056413) (lf 2056413)) (node (lf 1693417238545760312) (lf 6789068426640514777096) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 7969822183543728963604) (lf 4630585349)) (node (lf 30239724199943) (lf 1135017065582231619) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197695665) (lf 109963242962996) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 85222083919892) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3408201) (lf 1107975676206120996) (lf 24740957888523)) (node (lf 131404458762415) (lf 1008905282241953844) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 9371846803936382615596) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1130533259983028262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 3441021) (lf 1108004263508508752) (lf 29139004465171)) (node (lf 101716973740197) (lf 9371729699350954491928) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 8265042170506912530496) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011597586608) (lf 138004547862608) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 84628054252196339615170568) (lf 1008895937198424092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 499755) (lf 8855220867485170778140) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1071941932593037320) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653501) (lf 1153022668803866632) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 9076545764274534137878) (lf 13221798021)) (node (lf 11611234443) (lf 1144046255204073539) (lf 11611234443) (lf 11611234443)) (node (lf 13758963909) (lf 131954281152576) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 85222218137622) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 3211609) (lf 9002839861568947552294) (lf 95118293082253)) (node (lf 62126769446957) (lf 963882480107700300) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 1130522265537675312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268876933) (lf 1335440) (lf 1153056760509939822) (lf 10268876933)) (node (lf 31339772796967) (lf 8265006119719660945432) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 8855401035659521736776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 1108004265991782488) (lf 16980549813) (lf 16980549813))) (node (node (lf 972878684850651272) (lf 15033172035) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056371) (lf 8855256896282189807644) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 792718755963994124) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 7231862344203410636812) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1237127) (lf 3178801) (lf 7969741127546529169444) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 774704907478728732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 139652339056726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 828752501791981604) (lf 7047274569) (lf 7047274569))) (node (node (lf 96216999387275) (lf 3178857) (lf 9076843016143592292400) (lf 96216999387275)) (node (lf 1080969475564880044) (lf 8264843990133075312664) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756680) (lf 9372026949020989390894) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718439) (lf 1130522266074546232) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546404981246148614) (lf 139648916652158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 9371909843336049639448) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 9371954913417183887446) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050110474928310) (lf 1130534364192292972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 237593) (lf 1080958479508570156) (lf 237593) (lf 237593)) (node (lf 12953559213) (lf 8265060165114212745244) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 1098963530625744908) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564758318907584) (lf 6789140487533087719438) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 9076861011850404134926) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1008906378532118582) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891))) (node (node (lf 900803498022609030) (lf 3408193) (lf 1153022670682914852) (lf 900803498022609030)) (node (lf 61027123601455) (lf 17046831230) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906121) (lf 8855256905078282829868) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 792724804284579878) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5570207763) (lf 3375481) (lf 1153051259327840312) (lf 5570207763)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449493) (lf 8265006136212335362102) (lf 16443449493) (lf 16443449493)) (node (lf 132507192107241) (lf 1130534361507938372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 1143997876692082712) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 7084324429206577840156) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 828747552714588168) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 1153052356423565332) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1008918473160097859) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 138550545711156) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652997285959254020) (lf 3457357) (lf 9002983975657512042532) (lf 9887652997285959254020)) (node (lf 105015105872015) (lf 900825488254632000) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 9371864818334892130348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1071986461069115472) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 8264952076524132401176) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 9298077853035035983936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577896691) (lf 138005084799056) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 1134992876326379548) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751533025017898) (lf 7084360458003596869660) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 1107970729612066824) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 9076680864566774104072) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 828744800177422358) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 774702708455473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931077) (lf 117661166649416) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 1130531059885998102) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3440987) (lf 8707691961886615994416) (lf 112710479093893)) (node (lf 1369155863667154988) (lf 1008923973939626070) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1958111) (lf 7527172397661583638574) (lf 1958111) (lf 1958111)) (node (lf 13503584177088541573222) (lf 1130533260654116912) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12147990677) (lf 98966986424372) (lf 12147990677) (lf 12147990677)) (node (lf 30239992635415) (lf 7896107267041817853976) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 7986896951) (lf 140754334449752) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 7896071240443822080028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 882790748511567884) (lf 1843423) (lf 1843423)) (node (lf 141304359002305) (lf 8781388846397831544844) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 6789194542823244169252) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 900805697045331996) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 138554572243056) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 90170356006948) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 3342697) (lf 9076861030542101807152) (lf 11745239183)) (node (lf 1080969475564863632) (lf 94568200896536) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761491) (lf 8264961099116549947444) (lf 1761491) (lf 1761491)) (node (lf 9372026984762366017710) (lf 1130533261190987832) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118207768879239) (lf 10939990040) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 9298239960631389061144) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622395033) (lf 9372081019704308629600) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986913337) (lf 1108015258960576620) (lf 7986913337) (lf 7986913337))) (node (node (lf 794649) (lf 900815593925050414) (lf 794649) (lf 794649)) (node (lf 12685058205) (lf 8855401011470265925660) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 140747891376140) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 8560027918612425900046) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 792711605111881742) (lf 90119)) (node (lf 1297089473536032792) (lf 819754099167117364) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 792718756098211854) (lf 827459) (lf 827459))) (node (node (lf 84122371432583) (lf 3424567) (lf 8707655926492527198244) (lf 84122371432583)) (node (lf 6936768500368374268044) (lf 1144000076923781148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532535098593321028) (lf 7895990184446622285868) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 131957033566408) (lf 1044925283906158628) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 97316511015053) (lf 3211631) (lf 1153056756349190192) (lf 97316511015053)) (node (lf 12148170899) (lf 109961363914776) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 8855301945472603127860) (lf 14564352197) (lf 14564352197)) (node (lf 62129856913489) (lf 1130538758749208632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386017198226) (lf 819744752580083736) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 98966515908636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1130480481410842632) (lf 778323) (lf 778323)) (node (lf 7852597305) (lf 1130537662861443182) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335435) (lf 3244303) (lf 1153003977911222292) (lf 1335435)) (node (lf 125906229436549) (lf 1008911880586788928) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 738675560972320788) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3178821) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1008900884195442732) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 8855301941074556616748) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 91269867634726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 3506553) (lf 1044942872669454404) (lf 12013707411)) (node (lf 64325524299813) (lf 9371720692151699734552) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269854691524) (lf 8265105215404137693238) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419347177) (lf 140750642962500) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972893717) (lf 819744752848519196) (lf 5972893717) (lf 5972893717)) (node (lf 106115288703129) (lf 6641611578635998052380) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 137997836746760) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 6493992579054663139336) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 738672807629848598) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1080981565829988419) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 140747891441684) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 3293521) (lf 9076843009546522525732) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 1144019868133081152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 9372026947921477763116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 828759098861748272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 3506559) (lf 1153055659521900632) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 8264961083723387158552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384919) (lf 9371954901322555981888) (lf 14564384919) (lf 14564384919)) (node (lf 7852679221) (lf 1044953871208480856) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 12215148598) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 8855247889082935050268) (lf 2056381) (lf 2056381)) (node (lf 1810589) (lf 698139315498287116) (lf 1810589) (lf 1810589)) (node (lf 115457101795695841518534718) (lf 9076842994153359736840) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 1153051257046138902) (lf 10134560903)) (node (lf 59926672416805) (lf 900803498022076440) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052487) (lf 123158993305676) (lf 14430052487) (lf 14430052487)) (node (lf 1958119) (lf 1107970730551590934) (lf 1958119) (lf 1958119))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 1044931877553176624) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 6420169582758764707864) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 8855355985369596788782) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1107982275759226928) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830433718291) (lf 109962102702152) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 8855446073854818779212) (lf 5973286937) (lf 5973286937)) (node (lf 140204310421687) (lf 1099005862830047336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 846763051944411276) (lf 900814494413422636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 7527172387765978988572) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1130522263121756172) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 1153052355886694412) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 9002839848374808018958) (lf 286731)) (node (lf 1368227) (lf 1008905279020490804) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 85221681266702) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3309881) (lf 1153018272636338212) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 12886081600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 7527082324569524437036) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 1071946881670430756) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 3375473) (lf 972878680488017976) (lf 79724123619464)) (node (lf 16308920467) (lf 131951596797976) (lf 16308920467) (lf 16308920467)) (node (lf 14161584277) (lf 8855355988668131672116) (lf 14161584277) (lf 14161584277)) (node (lf 62129722695729) (lf 972885282054144068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 900803493190197272) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 1693418338862825528) (lf 140754334679156) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 872488965) (lf 3391763) (lf 7969732111551181389844) (lf 872488965)) (node (lf 1026919682161262724) (lf 1144019866924638272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744817) (lf 139649654702126) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 792718756500865044) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3293509) (lf 1062939679261327396) (lf 13624270987)) (node (lf 105015240155303) (lf 819754097892048948) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 8265042159511796252716) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1044926383417786406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 3375485) (lf 9076843027138708570180) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7895990173451506008088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269451923604) (lf 9298239977124063477814) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1085498367919587504) (lf 127553751547984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893705) (lf 900805692213452828) (lf 5972893705) (lf 5972893705)) (node (lf 105565532897432) (lf 7527055294175667142684) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 7969822176946659196936) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 9076536757075279380502) (lf 13221601413)) (node (lf 3020251147) (lf 1080987063388209219) (lf 3020251147) (lf 3020251147)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 792718756635082774) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3424599) (lf 1153055656032239652) (lf 86321394720901)) (node (lf 35737416622125) (lf 1080973871396290632) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464516) (lf 7084369475098456277038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 96767425773616) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 89620667826204) (lf 9076870070726705397868) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 7379562404179991855128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 8855355999663247949896) (lf 16577716439) (lf 16577716439)) (node (lf 16443662517) (lf 1071975468972752984) (lf 16443662517) (lf 16443662517))) (node (node (lf 972878684850667668) (lf 14362632278) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 7527091322972686172188) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130493675819008012) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 6051207673089068548108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 1134990678645768216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 126458200129670) (lf 123159664394326) (lf 126458200129670) (lf 126458200129670)) (node (lf 1892519) (lf 1130494776941264932) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 3195235) (lf 1153040263674527792) (lf 1171471)) (node (lf 132503030833297) (lf 7379400274593406222360) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513262256791060552) (lf 8855446057362144362542) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718443) (lf 882806692436803640) (lf 17114718443) (lf 17114718443))) (node (node (lf 5838659603) (lf 123156242235488) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091735) (lf 8265105198911463276568) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 9372026965513663807564) (lf 14564384921) (lf 14564384921)) (node (lf 1144050111280365750) (lf 140753058881640) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8117414155484147122316) (lf 963864884029186092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 9298059818845317169180) (lf 8389107757) (lf 8389107757)) (node (lf 6510321745) (lf 1130533258238197772) (lf 6510321745) (lf 6510321745)) (node (lf 1157564759124345024) (lf 8781325797102559870990) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 9002983963562884136974) (lf 1106053)) (node (lf 29140078338053) (lf 1144013269854871604) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3473723) (lf 8560118002699601379364) (lf 7379382255801213173892)) (node (lf 61026184060971) (lf 15033565280) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906181) (lf 9371756731943835041836) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 1107975678689460260) (lf 15772246187) (lf 15772246187))) (node (node (lf 96766755176584) (lf 3506545) (lf 9076843020541638803512) (lf 96766755176584)) (node (lf 31339638579221) (lf 6641602569237720039448) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832836757) (lf 9371954894725486215220) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510992432) (lf 1062957274601717828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910025) (lf 1008889885857701912) (lf 1677910025) (lf 1677910025)) (node (lf 35737953542169) (lf 138548935098396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 1130494775062216712) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 7969660047360073564168) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 1044916484390387732) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1144024264971190339) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 112162266251316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 972862741596012564) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3457353) (lf 140748494864420) (lf 42333143932939)) (node (lf 131403519221903) (lf 1080962876280012852) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140365) (lf 7896125292435443646508) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 3473789) (lf 1062977062656868432) (lf 29139004497941)) (node (lf 101716973740181) (lf 6715425574329711493144) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856315822162) (lf 9298059838636526469184) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1990771) (lf 130852286480464) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 1008892084880957468) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 9297942725255005323292) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1130534357481406472) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 882780299124572168) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8781442895090918227990) (lf 1105927)) (node (lf 15772000427) (lf 1144052852273938499) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 138551351017536) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 137998776270870) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479126669) (lf 3277145) (lf 1153022670817132582) (lf 112710479126669)) (node (lf 1369129474381430828) (lf 1008918476381487180) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472097415308) (lf 9371765740242601426990) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1044931880975925296) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 94568939913260) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 8855301930079440338968) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 8855446071655795523656) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 1130538760896692312) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 9297978754052024352796) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1130500272888872972) (lf 778327) (lf 778327)) (node (lf 9408965512754617893054) (lf 738667310071709708) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1368199) (lf 3211569) (lf 8560036937906308562980) (lf 1368199)) (node (lf 97318390292621) (lf 783712106733486108) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 1130504672546062372) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956875) (lf 3211625) (lf 1153049059767681072) (lf 9731956875)) (node (lf 1080961229026328720) (lf 8855139800492854706200) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716473473078755400) (lf 7084369478396991160372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 1044936279022436408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615582834835) (lf 139647641436227) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 8855446045267516456984) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 9372026971011221946454) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 1099008061853302892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 532509) (lf 1135001675037114412) (lf 532509) (lf 532509)) (node (lf 12953559197) (lf 8855355975473992138780) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474265) (lf 1130537656284774412) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157563658807279808) (lf 7231862345302922264590) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 1153051256509267982) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1135007172595253302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 100067235512366) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609028) (lf 3440961) (lf 882795692287361060) (lf 900803498022609028)) (node (lf 61026184060943) (lf 783720902826508332) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296242312) (lf 7379562415175108132908) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 59930564993069) (lf 1130500274633703462) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3422740499) (lf 3408249) (lf 9003083065844430651448) (lf 3422740499)) (node (lf 64324987412501) (lf 7895981166252251250712) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482309) (lf 8855301946572114755638) (lf 16443482309) (lf 16443482309)) (node (lf 141303419363565) (lf 1098986071620747332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346057) (lf 10940022812) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511056563710617616408) (lf 7379472334386467536924) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 1130504670667014152) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 675614716265152520) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080976068271767619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231119024) (lf 139650057355316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 1062934734143586324) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 3490125) (lf 9076770951952484466724) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 918839886764146752) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 8265105209906579554348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1107976778201088038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 1108015258624950352) (lf 10182836931263069331460)) (node (lf 134702591025317) (lf 8855247886883911794712) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856315822102) (lf 8265105220901695832128) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16577880275) (lf 135250333057104) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280507017) (lf 1144000075715338268) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1130538755527983112) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 972852292208951304) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1107967979624726550) (lf 1543626759)) (node (lf 1417261) (lf 783709907710230552) (lf 1417261) (lf 1417261)) (node (lf 1026932878649892996) (lf 123158724870216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 1062934734277804054) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3490139) (lf 9002839867066505691184) (lf 112711552835717)) (node (lf 106114751783085) (lf 1080981567977685078) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826959) (lf 7896107279136445759534) (lf 1826959) (lf 1826959)) (node (lf 110621361578709332567834670) (lf 1071953478740197424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12147925125) (lf 98965710725172) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 8265042148516679974936) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 9372026963314640552008) (lf 48934106505241) (lf 48934106505241)) (node (lf 8523800663) (lf 1062977065811017832) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946329101) (lf 783720897659125804) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 8265006121918684200988) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1130511268005314572) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904033) (lf 9076536751577721241612) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188989884648439812) (lf 3391797) (lf 7231916400593078714404) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 918820095554846748) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333810761) (lf 139654083887216) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957033582820) (lf 90168208523300) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222795) (lf 3195245) (lf 1153051258790969392) (lf 11745222795)) (node (lf 1466419) (lf 95667712540696) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 8855256909476329340980) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 1071957876786708536) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 10201096216) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9372026936926361485336) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 9372081028500401651824) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986815065) (lf 1130538762238869612) (lf 7986815065) (lf 7986815065))) (node (node (lf 794689) (lf 918829992434565166) (lf 794689) (lf 794689)) (node (lf 16980091061) (lf 9298122869240100470812) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668568) (lf 698139315632504846) (lf 140752589668568) (lf 140752589668568)) (node (lf 3219847) (lf 9002749776382260445198) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p37682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1e1c383c907114ace021810524e54ac631d8682a55f017c0508014a413082490452ad80d6199c2a1846ea557082c94f52a990be209e48d8826a54f151c23752a58036005c0c152a3802e0612950c20b0476493c040529f8caa018c11e529d90c2242c41e4351893a02721a6c35107820d3294dc5bb0bb617e28d9c07723654a660a885c70a5547262ee85fc8f9f179437487ce831710948e4418787ca0f841f18c948043062c0108186a52f08340268228a52b04940b052938b761b562bb85f88da31b5430886d0a52309c4947c93710d7245443542318c9608c2946c5c703d1143e28785aaa517029c07152898e7a1d5a943c73d250b191c3ab52838b7617e2940c621005549fe0928184a4fb183c30886fca2d70aac3cc916a83db075c0f6527b913623f293cc643233d087e104803904d6087a0f6c5c703d949de0538102a4eb17842d55273814e039a3bac79d0f361fc23b8c7710c321dd2873d0e921d61c04873522f877a48bc497527182924992937c20f049319b412444c7883a131a300c5bb241517fe300858f0bfd49b62e0920aa4d7252444cc3bd114a2262934c3651286221e4918886969b1d8c3af8b4ca4cf19943e4876ea4cb171c8ac526383ae07b2930c0a701c9497e0ed81d701c9497610882550055496e1ac823ca4b303ec08a47cd89fe1d0a15ac2b50f9a1bf292bc30507b949561a783b0a4a7082c0cb836100f6494611e924f91da203a926c09b013a492e0328112a49301fc428c851248f24b44084879923621e2922c6790476490e47688f4918f238c4635241925621d291fc1f914e548f677287791dd148ee3bc8f40a473094c1604e459e0a0c8472251658f2e459291bc6230f3e1cfc2d5523585d62a42919c65d0cfd48c649587f8a45f24fc4484223841246a4111522d8aee1fda915c4090855248649a8791100f201c490522987ca1e9a3d2c5b10f49489e221844ea44b165c2d484d0a4470d6462152218412087a90fcbd903f62bba3d3c7970f4d48760338096a437077c539521983ee2992535ce5b03e238523d2c7970f49298e535817314c5485e3cb83eb0f4d485632e867ca4271c4c4b95211841e19a4311520f8e262a62906c4430c5611d4227520b8bba17e2904c3210c5a00f411040ed8eaa1ee2074c0e9003203b2903c5c308aa1342902c7510e96188a80cc3ef0d4e1eaa2c2c5df2031131e12982df058d13062608585098d480e2da86a122c940663ce87e3202f107c3ea47bb8b921eea808c79b0f721eec39e86410c4511060068005096a02fa21fc20d008e192419f822e813f11041df843e813b027c00b809c8fff019c04e47fd802a1ffc3fe500fa2c22392806c2df232520fe491883ea01719c4337900d201e4064805855306fe1dcc3c3873d202d403e337878b0f0a404480791f58aa647d2900c4250fad47fe316821ea3fb083c1b982468fa3108c3e8483790ae04e4401c803106d47ee27e8554a3f3151423751f7841e198c12251f586fe477a8f9c0ad0572040a8f8c63b0cfd47be33591ed8e7a0ddc3b9430d861a0f7289ac5c309a5443e89a910f22221dfc88a5135a26a44cc3c1913aa26b1e2c3c09134a02b04940c4500da01a40543c0900aa01b1e0c3bf900c8faf1e743eb51eb841a015401551e98b8616aa8f3c92d1065387e47a89059256241270ece1f1c3a16aa8f2c64b00aa117a8f1c8e3115d47864968850a3bf1cf43b9485986260eaa402c80510b102c60ed80b0855f0abc15683dc91af242c46b51dd8b7a476e25284d0a3b3083c12451d7824a060a421c5c11085475620081eaa3a7056c0a4802aa3a305140aa802aa39f18743ab51cd84a60b1a0f5c5c703d5472e2e18528a35b075c8d651c98f3a179437d87d4a38f083c3378248a38b0fdc21e51c389fa14ba8e0c8ab237f246c41051bd87f210f28d5c1d7235546ee45691b9921620d2480c91b120146de3cd87baa36b24b445451b38cde091a005c00b000218bc354844f2363240448d88aa919724fc4654869926621a2468c8eb11a146be40388ce911323444758888a347075c8d151ad8b9646ae1fb81eca35322bc4718856a34f0fd48c548d5915224b446a40e18b9603828d1c5cd23451f463ce87d0a34b22a449688f6a34710140f651a18e920fac3d4519f8d1a1b3238cc9130e314676440892312691a1e12982c28d0b1a143078686a337202c49c493d8cca1dba489c93d127e243a404c809122545fe1f6917ea33345844975197928246564989186a3270fd421b518787d2461a8c8c3a722bd463e1d98364a31b084410983dca317094c1465189895216aa8b9c79722e5461e3cb85b90e921ea2420c933108146168bc842a90ff24cc43f496792ce00aa8c1c45d005546063518270a2ff16e435187aaa2fb0c1412983fb07b945ee3cb83990e9210ac3d39179926222728bbc3fd029e45628bac30106c945ce2dc87a8a2e3055c0ea516f909e23b6495885a91472524215880d901a228a3fdc7fb11da18328b5d16b0f8945b60bd81d2a2d72514439c91510e521be49f886ea2d30494015516789fa14aa8b2c7190f562444498c9331261211649f8844a2c7251c425c8eb1095458649f893ca2bf0fcc21b515d87f60a22070c1d701c2210e20081ec9017202c421515b880a17340f5c1d702a207aa8acc1d703d5455e34c83d70b55) (ReplayFast.packedGroup 6 0x42b433092b0a67b001423890ad0cc201dc84986830c7642cc99e90ad202b424c330800508e247e480a53658e461a0247fc92d11fd4d8e25285aaa6af03cc412c92b10494c5e134862f09764c5a991c00508e242b434286ff0d06189431c90af04d212ec9ab88af11c6240c354868b26454d8692082d88a9307042a4532984164ca29afc1c526bb011404d535b8dc24d66432889b12194d5e31e909f0c4a00fc229535580863f5a9a9c7df26a3177c2fe534f84d212ec060532f88520b6a97bc24525cf03f404e52e3800a11c43415247927e22441de5015a16a4ac499744d7907a242c40a44ab8b86135a002d0ad000a01c47fc806b1f5201d4823807720e6198402b9015215612ac84092f7248d12ae80a90ab033e020c4088817125a238c454886325c2180c32c84ab2162427c971934ca02b1244973901521010dc62a287730eda17941b887d4a5cf1244105866105324b9c40b88e310c64b8411b865b0cb20d4c85a90b10a8a1dc43b986e90c2619f29a6c66126054d2e10582990106493c11b5349883e1f8421e53478236065401f813ca5c3082c97053458e7a1db29a1d0b125d61dc29a0c6390d1a1c74367533fa08e07c47fc52f78c7a18ec84f92f7216546ee8dd9334a6670714410c045012d00160028fa9104242b2995c20f23654bee95480f29043198424a846f10424c3c2a990ab216a4ac497d5311836e026a410c661092a411c99592b125f21a14341909f0dfe189431c8443215e4cfc04d802d008a010c8168fd70976114445788ab11c6246c4818821268209a484093112156065499953418d52030434580a10eb54cfe0e481c30a594cae8498661092a1a0c31d90b326564cf63c490aaa65742cc84991f9265514c602280948a5b14b42c88530a6770fd41435339832240b299bc72124654cd601d811b03be04ea999d02d1fae39f40ef928d15dd4cc631d865f0cfd4cbe3be90b2a65b0f44160532b8efa42d2994c23b05b64906920885aa64f05fc3b6532587860b02991d2e321611546331849b0aa14c8601f811b08a205d4453892b10714c7e26d85aaa63b0d5c11e5307809e4c1a2a4c54906ee008298dc34107614c6625284e2810b082c04253178d161aa298ac23f052649da989c04b22d14c462489015a02a1a12987c66109224a9a986c2b123ed4c2e30d802aa61318e4027848d260f133422f5305899613242d553038c7a1cea8fcc65f092247e2002d0ad023e001297fc17f03a5047e08f92fea6030dec1be83dca45b1ebc3ab922d0626109c1cf52ffa15e18bc97ed2f9213d4bde0cf805b25ed48b63d7922ca5f71dec85952f98cc212342a852f7806a18cc288807ca5e7405484052f181e64b2a92dc5192165491e33f90158e5642da48cc1a3205900168568005023f198408f47b18c7219fa3add0b109c23fe208fc639023d021632d925a8107020c00080848e77123433e46df86ea091a34fc1b920291a5e393867e823f19fc39390b6800b42b485792f321560014839805d023e204449688a90d2e1234255909e8d2f1984255909f0aa318f434144ab8886048208fc6611d0239f4041807f033e06ac0168035257a411c816909f091a18f422f846f09fa148426485510b55004e230876c800b42bc97990ab0cc2083c08f909323fa411c123824500b6067c1a983750526020c85a88111032205c4078535125a226c471892b11de22a4486887b107205d40098011000a19843bd90b3216e18ec95892f10cfe123484086ff0e42427c16c90b1089e1a7c32b875b0dbd047e10790af023e12ac8e3469381fa0452255d0af25e642ac3308e810f061e2485b90b5216618ec39e92670c46096c25586988a47138408a4511a48e22a21a1c0350c65048601a8450823f0d4c97990ab0366083c33087830f1242dc85a90b306fe0dec1be863b0e7a411c978862300b6420404188111032203c496889b125623bc454890d1072047c305812102ea14cc97c846f006a4bda090c73d1d0239f408d902d0a4604842a5854f0b561a5c1ee83430f621d5a090c73d0eda1f2c25585110b55047e34490b521661cf485b86611d0239f497d85330a96153c0ba80110236048408f902d0a4616ac34990b100261c1473f860d0e76246449989410dc21b7414e85d90f854bee3b687bf0f9242c438286dca5f31984299846f08a24bde246909ea5e71984248846f0a8e151482390b500b64b9c40c88171136238c486886325e641cc105865b06c208f297ac35323654bce330849108de151485a820f048a1a1414986ff0dda42c434586570dc11d6e3ad860ca5e3198c395867ea5df198c8fe52eda1624bae3e490b6a5d3083c12352e5806a00c497252e7810601fc0c9803525cb40b428d909ea4a3082c0ce835724a2020a971c721216d4b8614c823aa5bf072404e52db8caa067c04090b71032205c44d88e311fa218c33c86ff0e024b6c85852dda3be42ca96dc20b047a4b0411d8353216a0a4c96cc6650f92499c96bc61d0df94b5601a844ea5a709fc0f2928aa5a30a6c11d52cf841619543064633888618cc22852cd8f1242ca8fdc56f23f54b2e07e8ff8a5931cf43238622a58f01647fc52c580b605d40028080a587065c04052c186c24aaa95fc78b0f0a424c1a090b2a57b00cc0178fd6a577238c40b52b9837e4ade033809aa56b19ac1c4c06b08dd)) (q (ReplayFast.packedGroup 6 0x238c44788631032226c47e80050f0e1e0485990b5216e19ac39e875b24b60d4c85892ab0ca241cc03b846f0916427c31586790dfe1c04857864124594b7628e902c92331a7c48c525b800a1e1c85990b70e7a20ee3e4876c90734b94040424980e6083c1bf82488eb700143c392dc83133ea40c4875b107220ec82380050aa6496a97ad25b00091a3e347800489af016c96384d700111d6e0028fa90312121441c92cb1076411c03a92ed20e61d6c42d892b101e4b1c816869f06ee496a976c20f25d920ee9658005090a067c96890730eb620ec42d475b800a1954105823b267e1d6a968c005041e46cc1ba925aa58f00c40d58080a4b71dfc85a40ff81fe00aa41cc00503121a3e3c590928aff082c9684189a1563ea4002818908fa427c347857f0a6615142a390b5208e065c965851b205a00c408d87cb800a194c929807b20e6203c10791b312560d4c41c81748aff3ea4002818908fa427c855851b205a068c7d490ab031211c4002847d213e1a3c28d902d00624b2c1668e811cfa1f2c82381c10afe296c2ee85070b764c7c08a47cb80f6205c47188630f9611bc327866b0cde42d492990728f97001403b807120e64cfc7fc468f9f5200140c4847d213e42ac3e59092831342ac7d48005031240b4018868f21264b2c92d85330a8a151c85a90470326046c0408817101e4b1c471892b1396218c41c92c102ea4bd4839525b9f520624816868f212600c40d1925aa59701749aa820f20e54b1e40892cb1031496e8558fa9258e25f458393550102496c4088819216a4b2e496889b115223f4965525ba4b60202963d0ab1f52001416681c1208e016c04188111032205c496889b11c622a447e886324b642d496592c1152241cc08a866f25f9496e335925b20e6083c1ba91b28d1f42ac002933d035242ac34790470106206444d88fd26ba42d4335930f25fa4b1a9aec78100094c3e335925b20e64b56107837f23651a3e0029323035200c4002805b0102204449688a9215619ac92d90730d1e122c84f897f888618ac22848dd8a6e233e2c688cf124623720c4d0ab1f524c3c84981890a8e411c0cb81c70ada2c1a0c4d0ab261e424c0e38fa9000a25fc0cb904700ea04940c483770dca42d2965c00509164b2c84f84af088618ac96a53598916427a92dc0050caa206440b889b11c623f443192fd24b525fe855930f2126071c7d4897d12fe4d5602e805b20e6411c976c373236525fe7d490ab261e424c0e38005160e122c84f80350c5625fc16692ed0102204449688a9089e12bc96590b50cd64bf408a8a5aa67f1954970530fa156001499e930f267e01d493f533fa1563ea4002904700b61f2c3c0909f216a4bb433592fd267d4c3e8558fa9000a063c0dd904701064cfc40c889b11fa4c3c97e933d8a8a4c8e3c090b4a61f016c327866f24a241ca97ec071000a11bc24584e1213e42c4979c62b0ca21c2433c525ba5c23fe23e5c0050f0e496a36fc66d0dbd1a3e10782cd000a19c47408e7d0f0e1e0485990b5216e1cf4336876d0f961f24858870918c21cbc32086230a12145434785aaa5e340b401881a301014bb601a92e391f64b36471881700fd4b2e002848b213e18ac23886530cf21de437f870f0e1242dc85990af21621904346927b8f5e1b2a856c81924f619e24a9c5190ef242ca484d27b1031241e37d9200907724ac4078082905b1c3c33c46e58ef214748594009823606540ba4005a15a0014238868525e6001423886e500123ea403590ad06e240b497c909f0886198441681c926464d5404d482da15a001423886610dca00247d4806b06e24ac497c852c86e3070c9ae4009a15a0014004904700ea4c3c97e400fa49e01ea004c00f001242b40028361216a4bf40078353215a198400284710a8a1dcc3098682801f002402e90ad0cc2001423892b125f21a1434190b3213e18943098639088611ec85790ab06e24204007882c86e3002410586e5215a198474087230e5642c41b886590d1642d411e873910ca183444d88f2801f001485692f9213e11ec8558471006a1a1437f800900ba003c976482da08e1df603a930e86a3142c2d5411f89be16aa007c00900ba082c85691f9001e01c43be8236802301d42a9846e801f216c4958875101e002402e90ad23f24b940388ff905320b6c0fd807a801341cc4a98fa90dca42b4330800508e24ac48598077041e091c1ba90b50e720d4c122829308de14cc8fe90470aa21a14341811f213e1bfc3768639088642c485786570d161b844838909121a24b448d889b11de20ec416860d0012003c008877b02ea42ac0c792f106a1254e03b90ad0cc21b948fe904700b6001423892b12166083c1238375216a1ce4122829325f21a14341811f213e1bfc3768639088642c485786570d161b84483890d125a226c477882d0c1a003c07992cb12a540562e1852a8dcb1b94855909326ce4b323adc29b0eb5003600680f28dcb42b4372806b20291df614c8ff88dcb4cf48398fa900ba42b43be807500e2411c971863d213e00d437292eda16a196c92946e5800a42b431e909f08f642ac31c90af0c26424c823933d20e60d5c7fc805d0cc215143b687bf25da082c32c82a50d1608f49ac86e4a5c742b433092e28efb424c7d490ad000a4d9c859877d216a47e497ed0ab08f64bf29b3c00508e2) (q (ReplayFast.packedGroup 6 0x83c158824482eb0a2c1e182908277164c2714009847a00248498005027649ec855413b80121a3a051c0490c8e117c28f850d26c5004e376872e801308f40048069208e028c855813b0026124c430413b847a028c85581c9001201a4107904700be3fe4337849325ed004e11e80a3215607240048069041e411c33791b3092609141a98371013611bc14992e7205a010c2998ff902363f5c0ba80a1107a004c07940a3847a002445492f48027242c4144009a08e41cc36f86e52156066c82390730dbe1b948558063000a195411e800908e2123c84f862b014642043e590b10cce1dfc3c290b5216642dc39e87c90025028e82390730dbe028c816854f0dca254c85540a380c608f4004848f213e110c23886e521560e340028655041639fc08d917d007e22bc45388ad11c624ac48588630ff220d400a93470276205c7fc80a306ba03c411f435d87d20d741af83bd112224fc43e87850659205e031823d0012123c84f86e521560014238854f0c5601ac32a8865047a04248dd80948a9f001411e8009091e427c238806b0caa070c049902d22fa22bc45688e31216218c41a93351fae07c47fc84610a9e205a432d08109c21f2c858481780c6082c98a454f8dca42ac1a98361216a19ac00291df0f0a42ca004c6e5215608f403180050caa082c73e8e8124b623f40e1902d102e42040f88ff900120d8485a92b50a9e152c432400980c6082c004929d253d205e37290ab047a23f40e1902d237601ac0f88817013146ee11e8049008648c484f91bb1fad48c611e8005005a012484f890d88f225fa47ec6e5215608f4031806b000a19541058e7d1d024ab41b090b5256a153c2a59231210207c47fc886589b613842d590b10e120a6c11d8865113623f448686e10c0a19e423c8785213e147c8595231847a001404d809d0092042484f8ff908f248c2956c0630dca42ac92d823d00d600141b8809b205a012484f84430c5611e499046e5847a001485790b50dca1de4859819125b9218611e837126711b9611e8063215e42d41b08493000a07c47fc92a721024aac43288611136242c486883d255a05d408d86e520594ab6002823d215e42d4249806b0caa14cc237866721621c2414d875f0dc54a9e08492de8dbf001484992a70dbd496e92d823ca54f424c002823d24f742bc991525b8a6614d495a90b4a463110c11e8005005a0114021902d1fae046c4bf92af2462229a922c0a101e545f601f897e8a2b124c0358667255a11bc2a084d90a2a16aa857c4930a8a4ad27d4c1df1769254e002878b257e424c42d90b69233190c98348ef884245f2454c0690a1d223e44d886490b710d41d843af886a0eba41dc1df017d20e625284d29067199441d481782123fe23e5c20b05361c24922475da48619e23adc04909324ae236fc78b21551a760df80208ceb0dd41d74369841e0dd43368242848f083c123824506d20aba287c20f0dbd08f67d48005031211c424290ab047a015c02e805b20e6411c33792a6847b3ea4002818908fa427c24290ab0a363ea4002818908fa427c24290ab08e208f42a3807508de19ac287423d9f5240b401880050312121485590470236064c11e85330a8a1f2c85a423d9f520624002847d213e121485584710cea08f4287c953216908f6335846f00e201dc7fc9073001e082c11e823b06a60a949a141899f52143c839805d0a1e41cc34e818921563ea429980050efe1e1485a90b3216e154c39e90470eb640b495f8525213e18ac01a92db215e19043d787568a1f143c0c492d121551d6e0cf873d000a00c496384d70236204440c8353125a226c93388a9106623f4858865112fe427c39b90af0c4e1c0433c47378f5e4a1c36cc31302791a76287818921563ea4002877f0f0a42d4859869d23de411a34ec0050efe42d43c290b30d1241cc02e819f0d3a4b1c040902d006a149484f469d800a1a24839881711c6218c95583530cd6477a344c66d06ea477a287c1890d1e42aa227d2d70ed90926290850e831300147d482490a66151485a8547208e1e04849818921023a0473e8779216e42cc227907325820d8442d88611256242c407883d032e4b12227c435041e01dc33791b3048a0da4157833b0ade0ec2124cfa904924b2c2278fa9000a1a2485a8779216614749784689889e1b64823807504923ea41bb89191071113e36c904700ea09247d480051022206440b875b125a226c471907311de22a447e88630416195411e83530d3e40b40188737216a00143ae8779216e42cc2278519213d113e00284430c56113c3068679095e1a2437f869d215e190493d4737800a19ac00891df091642cc84f862908a3110c22846d99f521b640cb88388db300144088819102e24b444d88e311de23f4431875b20e6082c32a92c104764aac85a83530cd6477c3b8877321661cdc314867925d642c415286d91ff24b3c038844326b211ba3adc811125a22a47d4800500ee19bc237848b213e0486221862b024109260029093264606248408fa90eb6017402d805920e6411c7fc82b104911d6e3ad8fa9035a20e641c8fa88eb706248408fa9000a1d6c02e805b00b241cc8238ff905620924991475b800a205c4718863111e4c8c33580050eb6496c1a9837f216241cc32892e5841608f2447cfa9208e0674447522d8416195498e488f902e) (ReplayFast.packedGroup 6 0x4224846908b1faa423a84cd045215247bc853416f82de1ff284bc73f0ee540ae84b8655212a424481590b3114a19ac453878511da4264972873d06a61dca825c781217e1954972878711da42f486088f50e7a46844198707217540be825902f036240aa825c1a5034e4252491c0a10076248a811c03b21613f5639e883292374ab4811891b1fd23f5485b904aa04742dc48d800500d6026c01680490086011481150c3a10614d4846502383e2408a825cb0702d63172811d04b208a3f3c81180a1096a47027eacfd524a600149568ffd22fe4ad428c90010ef23ffa7eacfd500d224b2826c0490c7a117a7ead253216e246c002806b256a24ac8c0846f0c9e413402f809b0092010c8be8fd50142430c15290c701e60d84413929aa18f431c23a90a8a187430c23a90a4a09b4bac825904f0a321de4826530f80d2026a978c65f0d05494e85b800524a60124977c06b01354b161fb9158a53f00fc31950b7a16e246c03592b5125624b494f81c925e14a7e48d92c500d624ac95a81f12092412c3bf904ea16f001485b891b25dd42de002929f00d624ac85b530d80d20262983c65f26894bf6107802aa597083c33492e900560c2c096529f9236001403592b512564a7c0e492caa5f7172c0f452f7a56214ba8e0d1c12161248e49190b0a5eb180c91352f1870e4b2c7f48ff518863fc2965c1f125954bbe97792ad22fd4bbe035892b03e24bae825847520894b762cd85f8a5b701a473e52d3896a4b4601d90b109de4b3e44b88aa98870d5c62152cba096410c3c0904ea383470405f525380d624ac92990a108ea42e2962cffb258a4ab47fe52c5a56a1dfc80052c188be191c29552bf8e263182811cfcf03be408a84dc1f12091424e849909aa55f1cac34252ad80d624aa85bcffd216e072428c8ff50f0e3ffa94fc1f1253d4aa60f8904aa53f412423f904aa53b07c48215173896a489a48dc0671256246a491c015114d246e491801b00ce06140339181000a248c00d8049253a06fc046891b1d0245ca94ec06724a6246c0c2529b90be08fa48dc1bd037e246c84a528d9fa212d4838527ba34a4682921d2432341496e84884b51fa53f567ed84751fa9494e23f8473214548c68d0862b007e480e47b91ffa36a1142491c0671256248a34fc3530d3d47f62ad856516b947ce25684e292474ae449151bb80c24cfa8d9c655047546863158678a303199c237517f9ffa11d47fb517da0ee11d483851738be22b32491c92300ce00448599157837a026a85bcffb08fe3ff285ac7130e16430a859d0952137426c3bf9096a16312d490650ab806e12d4226509f8c86117a849c7830f16431a840c7430c4541ce80c8684a08f0ba4340502d818a00aa80cc7eb013d405e4a08931118940362e081e89cff03cc954823a9247019c95c8923125a39fa7fcc5f118bd3f5e39086849cff0014237892b0c9e199c73f891b0be211fc62f8e81a416177409d4e7fa10a3ff483b90c308520a64030870b2651248e033892d124539f61598af58cd20912491c0670132042c95c846f1256193c33389230f16246a491cffd20ee3f6c49190c300c2028415292fb047d254e01f8450927f2d540fb8af49237246c85c493386a60632496c66f08dd24ae330846e81e303c43fe4923a0ee0d6400890c69237004448ac781217d242e02d92528147123c05149078f2e480a3e5c6550f9520b6313882c889f199422748fd834e4cd2479c7a122ad23c61f791808013010c00448eb80b24cfa474c65d26c9238e382931691c3017497048df820e4b4a15ac7250569236e10491fe91b31e5c80c40ed8f3603b23d6c7970f590876104821c8437082410d422184120882225c44308951136221844c88a7110c229423f841608fa11bc20b046d08ee105823a8473082c11c47c18f321f023e3c7990f8d1f0e3cc87c2918b1e5c8bf48bf8f2e46823d4c7970f511eae3cb87aa8f8b1e643e248a588f245f2052c8a50149222e452888a912323ac44848bd91d623a244dc8eb117d208e44d88229033226c40c480191c62002415c8e3105522ee48a88bc916f245445b488192462202417c933105d1fe649987f8824724cc09148af926622ea449c93f1125220e49f8882912f246c462481f925a207a00ac92b00291836479860c912b23c4306458d91c21632449c8d90b19224646f858c905f236c2c643bd912a0ef240dc89707791fe644983bc824720bc09140a59036029200ac7f900292006400801490fb1874366486583ae4a32430c56b253508c610682308f9b1e7c3e6421f8c62087a3e7c79d0f9d1eee3cd87ba90871074806483d8f3a405a41ac07323f920a603791f2902f075c421412d83b204b23a1c79f0e850976108825c8fa71e743e947d58f3a1f52122c20f0489090e107824283cf075c0f341e983ae07a20f7c1d703dd08be106822e84570834115422d841a08b234cc7a10d311ee63cd87b88f6f1e6c3db431184260c42114c20d04511ef63cd87bc8fff0fc48b946e58bca241a008c66b00211a3e03992ee86bf01bc986435d80ee471a11ec3d107960e0a004c10b0129001611e8009000a0d7c1ae90ab215e151c85a87810d1e424a36fc6050dc11a3e03381bd0136153e00d81848a1b06f43ff435f847a124c855835d801200143c5877f0f0a424c85a90b30523154c8f7428b80d2)))) (q (q (ReplayFast.packedGroup 6 0xbf2827c10900ca011404c809508e2070c815911b2262126c825c78b229540ae08480652056452c24a8098a05740ac145c64f0caa0a2c86d502b88ae40ac89f50498f16450a822c78722a1115e021810900ca026422b848f226140be158810288af115c86580650086042404c8471227e40bc805903f21b6193c145445780ca010c084809908e244fc053827b01ce08b43078457051644c480590daa087053c1fe85cb22b140fe020862d0cf223dc8da91e1244e4884257825f256540be38990fd00ca40ba818c10524ed402e32a900b2056041404c809520624684389902f21f940c647b88f5236a23b42499143114a40e40e181b7223645f4832502f820a1c1c8a782b724ed40ae2248fe5095612d428b871321fa0424549500b808e011402190cb20723f94811851711621c1c3898805229e454c87e9209056e0424838911aa00712ac25a8a92801344fc8989143203a110487e800920031e2c88d4ffd80821142004d01d001206f4491c1f120c9110632a90a6801344c48a1913f00123f9425585f1124612d48118b0918ce22ac2ff91bf086a11041008c4e9ff710fc7fbc78522a13fd623884831256452a7f9c811101e47844768221244208ec97283e70636093420787f91fe322141b24fe980ba4b1a7efc7f70fda10b43eb4fdd807e11327edc66f01fa091256ec2bf0cd2476248dc2bf15e9145e93d902286a3145c1a84695874a10da1d7cadd075e01a43378695123612547fe84931ff600147ed8fe9033609147ee92db0dda3fcc3898b0e9fbb3fec0cd80050be23a047ee8b6e9fb74bb48054add875e01a4337891b048a024c34a84951ffa124c0028fdb1fd22b7496d86ed241e3fca56ec0051ff617c47408add1fbb14d4800878b0a1e3fd27edc1bd20153f662b284f49fa71c4c38390889fa30c141a34fcf8cda091270fc25b0c4524562cc85a109c52326096802a8dc70a7c370469f8c2e1b2a34ac91b0d3e23247e786e312290cee19d8431076102a634a80a904b91b8e00287130c560ebc48d8471092619bc371909525da426a371c7810f0e42fc85e90c10e7a3f543b690bb0f7e194414f86e31c3e19e2464c8c9075e246c24a8fd125da4aa27e8d09325aa4aa2464c3af0ce21e2c3bf81f111924bb4454904e9193424c96a90428d3f246c464869f122b124c24a90b88d3f246c4648fcf075e001448a806908e2124c8418e7d001242ec34f8fd8922b232448d83af0926426c0de92d5122a4252464c91b075e232424a90850f161dfc83e88a921192326002891b075e01a48488009119217c40348471092a123c7ed90a3014200ec25a80bf03be40c493f92a891930ebc0348009000a246c1d780691cfa17c43388471091e232438384f5118646d43c5877f208a3f4c81188a91fbd232685292d31fb91a7e383854fa04612d47f043af800a246c2a78ff1075e3fcc2388493092a123c7fd8ffd1fee195438991a111f2225c2f884f48a9f246c2a78493092a41dc83781f1207d153e48d8495075e246c002854f1f9e112434f8471092601ac85c81f121511a7e2498061210642e484a82990e26195421493288a9f00141d7891b08e2153c464909900d64aa40f8869e9193153c03383af1192246c238848f02c6155c00290a924fe17c481881a70c022c322a7c8c91236153c0448fd1253a1e2c9544fd1800a17c4849855700c2246c247927f205e40ac8508b0d0f1217fc7408fd521892326464891b21223f427ffc65d0c721c7433f48c9919206f40e490912135232648d849500c2001404984710a9e3f3c4648493209641222a7ca950ab6153a1d7c3af12363ffc2498ffa9fff0ebc00285f10aae246c24a848f1ffa1e2c3bf87851fea40047ff9003086a19ac39e8fd523be1db474083770bca3fa4271819b0b42164c85883b1127e0d0419d9158a163155c0e18528875f246c24a83aea0eb1bfc998506fa0ee41bc83a50a180c21e2c247902a904712cc90643af9236124c1d788232135412e85c909506ae412a83cd20d1fc34b3c2784823875e246c0028067119200244118fd1892641d2411cfcf1192019c2498061041642e44118fd89f9f124c24790a0919311c40df81bd217241d484a87870caa01843c090bd218242fc7ea90bb054a1c1c11d848f11da41e485043afa08a0ebc84892a9000a246c035800908e242dc0f88fce8a9f155c3008a96875f246c822844900d611c40029091075e3f4483b43af80c2082c00484490a9e23243c5877f1046431c7ef83af1fc1424648d8093216141be3c5906ea08b246c848909903e2411284cc48f123542460b1848f21461e2c3bf8785213242421d7c377075d47be3919232a3830a4c17b517f807e028425a883a8a9f019c2a75071886a1c9417d49238886018410589229fa300242f890711fa24a34968517d80c648b285bd023096a13be45588970be213ba859c3410a4d232685b8fda9047110c0509023007642cc453454f8a9e025205fc4ef017e208c46450b78076110c05084b5216642da863c10b0be23f4e7e9925b25a142de453844ca167005408c8184a16300142f88a9720f71774949507991ea468281fd03f20ea1dfc3c2907b23de41e2854c6550d3e420c85090a7a3761c4c921469f8caa01843bf8785213218ac853867911ee23d48da88ed114a46ec97290290d3e4102853c7070e26) (ReplayFast.packedGroup 6 0x1384832901d00c60d5c14c82368aa3002424e864f0c060e347bf8f7b00d21544460913126be4ac4865804120720d341458321186a215c8f18453125a13942b58c3a9fef002424e86031efe3dec42e91e11fee436c0348551118244c49af90cb051640e27fbc0090cb2453c3be84e120dd23be01c826524410a2e01f83210441068624e8047257104fe031835725c9028e31491310a324542009c649045d00267bf8f7b228604fc865804700d640048a5800921b64cac009866f048a23bc1454013a002452c09f90cb008e450c0d0822e8013004c24790012296028c035900b0011004e01b90fd00d640048a5909301463184397866721fa1cbc00984e1048a40747fb90daa00304fc865863f092a198434140a380d604fc865804722863dfc7bd8471013640048a5863f255a08bc2f0913f08e644c48f280a30b8640fe0ab9166a003450c23f913e9ff305e40964ff78532308a47ec06722ad230602380690935115e31f822c851708b40d0c6491fed04fe1459143006e43f410a813f08ae04147f2817504ca0682426d1e111ee19e20d0c037091e13840d090fd227e453c385914b0e5e11fc6584457a27e115c832901d027e450c2f8848f00ce2304426914a9183450c01b90fd08fe1c4c27a88c111da46ec800488da5da446a426cf7f1ef641342e184a51256166627e9274834341342e18838827f44c48a181a1051604fc049859908f2452c33092b10a5916668a181a1051604fc049913f0a1a3fe20d0c13f03860682286c5bb0a520e7e2cc85f8827f04fc8329143227e066c1cf41a1a27e04fc832914322360684898828b006e43f4239839f012610a42f88c4d18be41cc825439f827e41941458037040e041422b4207a262085487e8fe502ea12ac13284b5163904fe898828b228600dc87e80670a1a04fc7f28105203a44fc23985f111fa446c21481b1207e2134446820703ba426c81c81b7073d426e020863708a20c8484cc8b1100a08821cfd29523ae0c4c1a9839ea07f010431b91fe91fb06f48989143227e11cc03388fd25da436a47ec03721fa11048a584950135081e21481b1040d04fe01b90fd008218dc132922110ae478c228813f2285143610a828b228600dc87e80450086023481c8fe502ea09940d38afc8517450c01b90fd051600b40248047008644c48658fe504ca04fc47e428b8a1a450c145901d00ce00dc87e909921b64244238848f092a44c48a5913f0c56195438986790a2e23dc7f291b5014e40fc45290cb207208348b45099a61a4bb488d849520950a2e286914301de424424a914b0516400686d92ed2001425603082990caa4ca2849c713227d4246033809885070a0c114428b80d611c4145450d8a1a41be22b90648a1b14347f2804300ca026483790db201711c4032848f092a44c48a5900b227d41be032850d1fca010c04a80a7041e19bc995802b048a10841858385038620de280812c8a1b450c491901d0a1a20da801c04702e923f631b92212352114241bc065016600dc87e80990092011c89890cb02ea099409f8aa28a1b02cc2479131200644fa24dc6630c7e4ba4122822f11de08b20b2c64b045d02fe0b2801481730fd421b83cb051900de41b8036807b192c1164037807a436c03480b9203a4cac01b8fe50086042c04c8493092a450c8a5878b22360dcc49140378172407489f803d21b601a401b85f12286124c4968547124500de24d903903be02e480e913f007a436c01b80a1016601a405f84b52262123c496886510c22faa01ec03d227e042c7f288fd228617c4286849b207200f40858fe503be20dc4328b8c807b00f48a5849520dd41c613d822ca0df20dc548403d91fa450c01e90009ff73f9481c81e7243500f605c901d093640e441b88fd007a432c7fd9142807b19548a18061007a18b4837920911b6446c12f907111ea23b411d8293054a0bdc8a790778e4a454a838c6790dfe413c17e506f8caa213c8f088ed11ee08ec33c82930dfe1e2c17d911b209f10d48a948fd892623f2824c25f04f6236c86548fd906e126c81c9049021644fc7f288fd22360724583819120ca1d6c89884ab096a316a47ec49b2072069441b80b9203a23f45835049817240ae80e809d11fb06fc49148ad88a244c241bd13f08e202e441b914308fe11cc8a5913100d624ac31e904d11d2178498c483788e220dc8a58855a55e454a41bc47108ea44c403580490a32026c8a881c90f0e446a24dc0450936450c0e2806b1063124c04d48038a3644c224dc045093641940db8067012a042c89f8fe50be2026c286d13f08e2123c24a913125a6452a24dc0b908af07c480e428b891e002200cc019020504fe239913e8173042403280b9027e44c40248499013104fe05c8109093600b402380450086432c81c8fe50c6e124c04e92df031e06fc88d90650642077c08d8837044102e608480652286413c81c828b22960d7c86d8457226200fc24d80470086432c7f28637092a02740c780b922360c8411088552372077c09f40b98c6e00fc221820b0a1a419408d806311fa20c440191b9002a215c45692210172114a24dc10900ca0264238902a88af012424d80988517450c08480652092446c14591310092123c04c428ba09e40e422b8fe5006e0a2c08484790c56229481592311162011c37f880522a6432c910843504be)) (q (ReplayFast.packedGroup 6 0xc89f870b00e23dfc7bd82b9226242a47f282bd2196013424d42bd80123f2c018863708a10ae640988971022478489f80711efe3dec31e848d1256136c27884af23ca091c2cc90cb009e147c7f291510c6a23ba0f2c003227e01c40048fcb1efe3dec15c81e5006600d401790cb22623f9424691e5125614842648598857300247e5848108ee200c8a141e580be43f48a78003227e1c2c03880091f9601fc408880f102646d44768879112e0a0c86d820f05723f94053804b03ca00ac092906485730ae40288053219640ac89842b989e212bc25a91310c7a091a0f2c163229e017c87e828321b6000c038866103ca091208fc4db023d0a0e32c857e83cb012c02f90fd229e000c89f870b1efe3dec14982d905b6097c21382830852446c0f282bd05e507960f2804b014e01c48c6802b024e05040a383dd05720e2c1d5428381fa4a2a001c05f21fa453c0048fcb203a000c88d828311da42fc86d868f124543162788831912e204a141c003223643140048fcb00b2203c03f807b00123f2c8519039050644c428d883122850a0e0048fcb08f6450c3be8282a18b00247e5802d006600c48659039218318fc850c33d045d000e0048fcb00be43f48a790a1000600d401891312072146c8a181b32182203c4188082a18300247e5829f00b24d5a85fc65911c10bf619182fca17718ec33e50a180be43f48a7829f00123f2c02c9073102621e4997870b227d41ce0048fcb00f606cc0ce90a0a08f12bc42ac637244d1a0632c802f21750bf631a822080bf215434090cb227e11c40048fcb00be3f9401782fd00fe20448da902b091a44c2815c63722e51a06330913f0d0244c4815863f00be3f9425a84ab15260bbc33f4681903a40ac31f8661091a1a041778a90894f129c34c502b8c7e00247e5805f1fca00bc1168017208e436c40e902aa09f0c141c250478c7e08b4028903900aa44c40048fcb00be3f94017881d20e5237e3be81d4892f11c434242fd80123f2c02e805921b60d7c80e42f3a1b6196411d41a1835e450a02fd13f00123f2c02f911b0342436c331835f203a016440e82f3228606cc0418811101e46d4412807723ee0a4c0798003092e454431991310c7a123417e449791be47c217ed04715210bce248885484ff18f424b86828343446c8a780091f96017432c81a1203a0a9411d885f10c6209c95d80f3000642f403d8477090206a489891430a3640e20d0d14f0cb2041c88d80091f9606b440e80a700123f2c02e911b24a2020c832880f00da23b411d82930205017e827881d1efe3dec0d0827f05e6436c331805e85e700247e5881d034209ec865803304be453c02e865900fe00247e5805d0066204440791e111da086c972831306a60ea213cc661091a4ac20d0c27905fa42fc0d082f321b542fe0048fcb005a00cc11690ca85e7453c32c80091f96017485e901d020e0bcc14990b8a1634b3443142fd903a09e48a780091f963dfc7bd860f0c7e432c019805f21b642f480e810705fa237e395915284f300247e590b104f2432c01988df21b60d7c837c68f20dd237e8a780091f96017432c90bd203a041c46f82f320720a4c85192a0a17b196402e90bb854a42e603f924f047542c61df83c1071a453c0048fcb1efa00b4027804d009644c486590390c6e428c85890db00ba196404088111fe647840b18221071642de18983a8a16318dc0048fcb06be407402c8ff7010142a638584b509e141ce85180091f960174839807ca14f1984852c4910d05428e0048fcb032606ac850d06521271df48a150738cc2204c44b913f096a13c4825c6ff0cfd40ae0048fcb06be47dc80e829300b20284815807d26ae203a815c0091f960a0c805c0091f961a3c3be911b0366450a7fbd1ff102120c6240913e903b00247e592f906db44c423b913e8507065c832427984f20ce41144247891a117a103c66f048906863318f7f1ef6017e03b8246806f00dc13d822d252e183c3088335048e0abc00f824304ba0db41ee403786720a0a004c009006e01ac02181a1223607244184037a27e00dc00481a12236072402f80490932493202fcfe51fee41948988443007612d48058207203a028402f806b1fee41947f280090342446c0e4803721fa0dc404d9039008e046c865820904ca005440e80c0840f00240d0911b03923fdc832803700ca0dc404d9039008e064410390caa017124c0044ff79fca002401b90fd0eb644c47fb8471093a44fc8a584b520461c4c7f05001912e13c27fbcfe500121d6c898803721fa4ae402390cb02ea099489f88c1896a12ac60a4515837e48720d0c8c10a2a002424e81a1203a00dc08980432572248a460c5150012127481581a18012145424e80650342010c082809883433f9403280090a2a127401b90fd26be40e40d081df219605d413283211706303c1fe81e683433f9481c81df0a2a0e340048f7f1ef6011c460863f034208bc11690db20ca0e1c1fd835703ce2e2228ad14b0a2a44fa2a8d227234a19e228ac03721fa00243c391510a3244c428a84750e26145c7f28043234223e443c855121961924116825f08520b722a8c515006e43f4004878722a2146489884750e26468447b91e12412147481c451580123dfc7bd855122961e1c32891510a2a453a2a8d13f001200dc87e8ff70aa2436c32c914f0efa) (q (ReplayFast.packedGroup 6 0x436c0048fcb203a016481c800d229602948a184851fd2203c47691b3052620448f0805f21fa00c4087904905e90296006914b00be43f401b90db0caa00247e58031203a016414e807f1022203c8f388ed25ca0d4c052811b032604f22f5c6250c5a18a486585eb22a104f68a98435216e00247e580310279029680e800d229600247e5803100b20a7403f8001102246d483280750a8e460424580a4852f222429d405f806e436c0048fcb0062407402c91bb10c64aec02f807e801b428c0048fcb0062407402c800d103a0202006c80f11da20448da803721b600247e5800d2196000432e8031203a016414b90fd25c21cec301915104f24ac4898849788e2114214bc0010e46125c0008723102246d414b46d989221a1214bc0091f9600c414b86250c7a22b2006c0010c7e00348f790fc801b428c80e803721b60a640048fcb0c7e00c402c807b1022203c476882525c2182c00691e700123f2c018803721b6082c80e80590ffa02847f2804d0db208ba39dc635065201ec42882208343014486040378342452c01b906f223500de0048fcb035a06848a580091f963fd48658033203a0164839881123c20bf48a8863b236a00dc00086690e760c8481c867d08e2149489886371ff93fd60d0914b006e3fd4000502f8c7a0a5a805c47b08a11cee0048fcb0066016403d881123c20bf48a8863b044218dc39d91309feb18fc91941a1834200dc00490fd227e0454907434580a219241a2822e95bf18ac7fb497f959e118456f4923919a14da446c62d11dd216e7fb807e9007106c8c846e3a2961c848a9403780021bb401b46dd90f20b6201bc03700010af631682bc8a3f09741ee4297a4660002118c0350101068600080a3856600de3348077048900068a7800122960a5c05190cb006e18b43288230806f147c8328297006e3f948a78001229619440048fcb11f64aec0f2901d00da06840048fcb006e3f9414b88fb25761b722bfc62d0ca21c2442688ee83cb00bc02c807e814b25fc89840a3a29e00048a581e50afe450c05292bb11f6028a2bfc57f014b147c8328297006e3f948a78001229619440048fcb014a015c0d0c05d21b6020c89f87070a2e44c40d086e18a8e122c49640a5852e029236ec02f00fd147e14b80091f9600dc7f2802f00b64b0c0048fcb00b60a5c01b8fe5229e00048a58811236a44fc25190230c5244c48a8851f22361e2c302c5192285147e28f90cb0002452c40891b5006e3f9489f9023226201540048fcb229e0a5c02d84a30c52454431285428bd701542a1457f8bd615fc89845eb902246d414b80091f9600dc7f2802f000225fc8a5457f8002452c32580550f161e1488d91510a870cfc11740a3852e453c000914b0ca219e48d080a28a3f00247e5805b052e00dc7f2914f0002452c316913f094700bc3288707057b42b403f429d8012017c7e5429780123f2c000805f229504662a185410b5500de000914b00123f2c01b805f890644fa01bc0091f960464000914b006e432c316914f0ca2017c87e87090cf223ec95d808280bf00247e5805f00b24074053805d21b6015c083902e80bf0464000914b006e432c316805f229e19440048fcb01024aec47d82318cf20796383913e827312bc91341198002452c01b90cb0c5a017c8a78651031e046405288112576478447d82210cf20c4c384839b21fa454c42d911a823300247e5805b00ba419486d81ad1119029602f800900fe3f2a01bc05f00123f2c052901d00b201fc052901d229e00048a58651101e4aec01b890511f643f438486790c0a1b8a052c0a5009a083403880a70056046415e903900be00247e58f7f1ef6136c0f290fd04f649cc94581dd0b96133c08f823102560c4c832805b0326020409c91b9102907968a78001229644fc38382cd03c90296026820d00e2029c01580ef057a40e402f80b3229e00048a5865100123f2c7bf8f7b020e44fc87e87070346020c95d88fb234219e4898862922a2029402d90650256147c08f40a5a29e00048a587070ca200247e590390346020c95d88fb0cf2182430386051026225c4078905102204643fe86e109e213d436e829d052e128c2f587c3014a252215ec04d041a017c8a78001229619440048fcb057a4074053807100560494832805b00fe4aec47d913f0e0e468433c91310c52126e2929150857b013402f849b057a43f224dc0091f9601648a7800122961944384829f00fe204c95d887911f60b648d0867904be44c43148231068a454215ec0091f96016402f807f006f00247e58059009a00048a5914f101e23b401b90db05730a948d941e58e5e2a6202fd13f0002452c0048fcb0066432c01a9131006240e429291510c52453c32887070cf223e444b84f109ea12bc8f2848b0be2450a01bc00122963dfc7bd827b045a00dc32490452235000e31b9227244212bc12f92728003000c02f90fd229e00247e58f7f1ef601c489f870b03ca000402d805d20ca436c3be900b22861204041881110260ae48da889722620af4865849b009a42a47f242bda27e00247e5877d22861204107807120560af47f29039014e4c4a0f2c003227e01c40048fcb1efe3dec0f28ff5090211dc8a191310a82144c08f42f384ca0b620f2d14f00be43f40048fcb03ca40e401890a300f6203c476828321b6204c44b8811236a) (ReplayFast.packedGroup 6 0x250c4a38931110e212c1b3809f086e1fa420d8bef179a16d43508169072a1d848c787aa86cf10641c683670fd22fbc2da86a1117e1eac5df83b30bd62f340b4876106c90d9e1c685d9083210f47f4841b175a2f340b4876103e60d9c14c905b220e152490550bf8dae1b6c5d680fd098d2b2685490bf0b8234d2559c967155b2fac2e3873a92cf0bac81c8bf1066f03542904277831e42b40fe81f503f629f45668abd03ae03842e088170bba2b248ac896704ee0bb416f8acf155a2acc569879d083e1f8c3e983dd08760dac19b83ac956710542e085d90db62aca38cc7190f89259e0fa8a7d03fa2b3440b80cb031e42b42e09159009607ec55e85dd20722b4c8608acf21961b5c36d8aad098e04049388966a19740e456985d9083217040708ac9156717f42e087e90f8a2b444a085b5126222fc8178ab2a18f22bc26150c18fd6472285fd0ad21521cec55e90b783f6299a856c3f5080242a690f81f703ea2d3a851c1f903ee34d284dc6a3118a424e947826ca0ef0fe47f45073a33a0cba837c941126222fa832c34f20930f4414450458166078a81cc41f0fc610f2817c15d22b140763b09154a0171a9c6034ffda3321ea27fdc7911feb201c4a14fe985ca3f9620e843c9f9710741634f7f8b824b127bec7650f85246e209890d8ec21f0a198c2630661237e1809246915b176c2b585fa9113011c04d482591a2251a40ec89b1271206e49a88070f291cee06a92628dc719043ab86058c3a1b2a2f5c41b0742457a2c6c0510451153631f822a8a4317048d544dd83ea2fb2265c5c124c512de20d83a5087512c631b88ee893706dc93f436d892a4ab21aac05900f50a2e0d4828b05f32144041406d80da45a216bc60304750a8e31680331022203c8f088ed11b608848d983e7049a0022150c03324922232004c65500ba46cc15092e480030024270800085430c04207811d855621cc40d40f18caa18b43898678806f00c4963851112190036037891a801300247e580f1203a016401b9131006a01fc40891b50c66454422880372262003431b8345219503c60048fcb06da00de00680370a36450a052c62d0066195402c8811101e478447688db044223ac8d992e506020f9c15082a300bf491c4338270806f00dc02f914a806f00dc7f2800d00a600047bf8f7b0c7a091c26484dd0491017e0068785093500de0068037229614948a8805f0f0a450a02fc51b001900de31e800d00a6091c252800d0c7a014c29082470166134a006c03721b600247e5901d00b200047bf8f7b207200c4006911b0352017c03d881101e246d483280a50c0619548a580750efa450c05e91310c7a12348c084dd09b215342d5811d022204fe391934c823b013c265845e817b00c480540a5a03a00247e58059006e436c81c8031001a446c0d4807b101e23b440891b525c208ec97290fd05420a8c1aa80a52262110c89f8477213611447ee90cb0c4a12d405e81e11fc9029681c803721b600247e58031203a003488d8059035201ec40788ed25c243f4052914b00021c8c81740a5801a446c08e80a522610476006911b00123f2c81c8031203a01640d4807b08fa2b7a02fd03900123f2c006911b035200dc86d8031203a016402f807b101e23b409f92e1047643f4149811d05ed04fe80e80091f96016401b90db207200c4006911b035244fc03d80f120ca20448da86030caa452c3be914309020b5c45640f1901e23b4408820b027e0d5c08d860b01e208da16bc2d7229600247e59039006e003488d81a9091a299c46f911b21b641941c3835715710b5e00680a522350a763258055045902963c3878b01490786026822c80bf097c02f8427207200247e5800d223606a401b90db0062407402c807b102621e40f090fd05320b5a0f0d03900123f2c018800d2236097c80e8059035201ec40891e1027a432c02f83f504f63fea02fd03900123f2c006911b035200dc86d8031203a016402f86030c0e44fc03d8811101e478447692e104764b9487e829305420a8c1aa811d05f2097c05e813d2195047683b8000817b00247e59039006200dc86d800d2236407402c81a900f6205446b8811103e082c7be825f04f63f9405080c1017a1ff425784b5096212dc0f0811d226222648f2858d08e2175c2e9848b0ad2450a09ec32104350296302915080bf44fc81c80091f96003488d81a9006e436c018901d00b2000403d880f257623b447d805f0dfe029487e8723229619542418678814b00dc86d901d000246ec371405f80123f2c81c8031006e436c006911b203a01640d4807b101e23b440891b50002017c8a5865d027a43f414c823706ae41943be91430902029209ec05f229600247e59039006200dc86d800d2236407402c81a900f6203c47682fb052608dc1ab9065027a1204849413d801a446c0048fcb207200c480e8059035201ec408805f2296000432e91b5014b1144981913080bf00247e59039006200dc86d800d2236407402c81a900f6203c476805f236643f414982fa801b00247e59039006200dc86d901d00b200348a5865500be43f40529143090a3fa4408880f257646d447688fb121a46cc89882930bd619e437f9153086a0bec81c800d2296017c87e803721b602948a180091f9612147f492bb11f619540188811236a243489885eb0cf2454c21a86ff006e))))) (q (q (q (ReplayFast.packedGroup 6 0x46da5b2c5c107ee1a8c3528beb0fd23542568c5c107ee2a8c3518beb0fd22b42566ca9106ce09dc26e8b0703fa317c2e08acd0bb2106437f91ad23921fa43688b6505ca2fbc37f892f22c21f1465790e90e1232d63429136995f1bfc38587070d0a43c25b2cb6504ee13741b38b0703fa317c56685c1235a47243f485d9083232bc36d8c8319c233741f785b50f5624bc8b087c30ebe15ac66f4caf84ee13741b38b0703fa317c56685c1235a47243f485d908321f144a0893117dd2fc630c92d697df318c62d8c1307de2f9e2da87aa96cb0d9c58381fd24da317a5b1c3410ead2d86126805e96bb1e643b0830124d61f0a569c24107592b365ae8ad316be32bc56686a5235a3532569cad3196a46b43528d5296bb317c2e08b5d25a22b4a5aec3f70b8214848d68b5f16ca2d746b04b5f8b824b425aecb5d207231925aec0b3059a0b949688ce3196a354c12683ef0b6a23c494787aa95df0b445f3436789ba09dc5af8b61083217641b38b1b15de2fa45b188c5125e45843e1875f10c22d721b3cb5f03ea2e7c1b38bef17d316fc5b2c7e923910d9e0fa85d916be0fbc35183671282250c49891af0f56160c4308be902d615843af853a86cf176420c8b5f0f861d7c1b34b6196be2d840fa896717e12d865b289678fc62aca26ec967218213745b050c1a59a16ec86092cca45b24843ff4d5f8f223fd43e14d558f8e458c0f9496784ee4b342e0896721822b3a4b3c3f70b8245644b387e9245a1ee24b3d1ad0b82259c6588d4f1aba1a9c2da8d551abe4b463f193509aab35741f784190bb21eac49791610f861d7c4308d54a59b317c0fe8b06a587491c433826c97d71a6c35186a5236e2b4406b8d5096bf2fac57781f916bd2fae0fa81fd17d54ad644383bca55b0c6c0f152a98b8247228cdd2512336078a950c5bd26a54a762dd88aca4cb0fdc9324589898616242f9529b8db61f0294ac0fd058d4a36180839106594a2e436880b03c546b606b91aca4ef02cc9295275883a0b9c21e525b85ca4642929c24d05a209c2928c6a70b6a1eb2926c405236d490e2da88d8a46b1294267432f90d221fc19742618776098419652338dda03f4271432f84e20eec197522d8a3a17fa90fc7e52391454e25691528d771d9c3b486af8d761abc311521d811a045a5dfc5d5177d1a5620d8694a43703f4160520f904a14ea8f7c5d11235475e1769348a373100406a81e70282053439d8593010e00ac92e8ab9234b04240584889880622228cec5bd0bf145560689154a30b094c17080fd0df61094163515f8db61f128aac0c70055454e07b80b0a27f166c26950b78bfe17e42ef87eea15b21140f950a9912224e2851d1850f51416e2ec891a9fcb1a846adc42b22f21eaa25ec81d0979244e48987149ab31f7c2ff4cf98bbe1f6c2fd4abd87d633e2424c4110bae05cc3b181f306ca221c42448898b7e222253ec64708bd090e3348242866717644864277866609dc55e827703ee42dc8ea8a7c969f10045a74ac98b7e42fa13bc33304ee2b246ac90cb2159356613b8333159216ec199827715922d3c85f90a897b3090407c82c091131f944444bcd8fca17fa5dfc75f0f852d3e2e0873a95932efc2008ac9169e07fc5af4bbfa1462f640ff8bea9593428c8aa90a303fe07ac5ec433387ea2b2454882eb0666107c81c8437087a46441d287dd177e07ac5e64bbf98be07e45df8b8d1573035455c4bbf83f2092c6ac81eb177d35660fc84110602457c3cb85b107d6491c49788be9573079c1468287029a355a199c33315922ae48658d5a95730fd40fc8ab89aaf19141174d0b8b0a107c2ef87d30cca477a67cc32f110224d43d44ab983d62fc2199c3f5066644fc67c92350dfe1efc04f8ab90fd90cce564913f1a16356491a83a7074a0fd421e83cb066534861fa82df1fc9342e1fa8ab899f344fc56483f51aae12dc8a9843d013e0f2c1d383331573317c0fc8a91171a173439d433398c60e346858d21157233e45e685b101aa0fac3a488bf03ce0a1c49a812f042a22041994d0b83d6342a6abd13f1aae356689f8ac907ea416c1d283a703d62f346858d5903f22fba6abc7e7159e355c0fc8bed231f03548d1505b8f7e0fd43f6905b1ab207e48afc1eb17dd416e176915f07ea10dc20d905b179a342e2ec891b128224c48c78beb230e342a8c7c1f90b6222fc5df4bcd9a4207e45e6515f87ea10dc20d919d22be356456881f9231e2fba8cecd21157207e45e6918f829e455a8afc3f5086e0f242ec891b128224c40f5915f17d61ffc8b4c15722cf1d141a5515f83f22e328abc0d503cd45560f58beaa2a70bb41758acea2a315e42ff514f8b7e47228a5c7910aae482a8a1c5570f2144fe8658ac8a2631644905511ba322055c1e4834aa1fb4b7426950db8ae6482a865c5bb217f15e4905505b87ea07aa5f3c6db0e3118163098604959309dc5834ab38bba16ec2fe4aad852a0d8a4b3c5c12181222635f91b6866f24e445e85f284ef063c0fd81f503fa42b413b8ac9066e2ab4175818f0fd610f41e5888901aa2e32444c113022e0a1c03288888a931b0406c828c866f0bac19b80e101b22fb45f589670832176485f811301de1f144a3884b03e605ac1b3c86117d10cde1b38be7066e35321b3cab3155a0d9c19b8bec86cf0bac2dd873b217e176420c87c51282) (ReplayFast.packedGroup 6 0xa34477c1171549087e0059351043e16a42cb84d30c6223bc42b92bb10a646fc427820904d201e401683c507ae0a3471b807b120204c601681d7154a29d44ac84b926b202dc0298015026238d271bc00700b2030425c88fe9203138408848ff89c2383a35cc5970b4a14ba288c51100fd087e134800b078a0f5c146821f1d361c8460c87110009087e00583c507ae0a342d481d90b2e076c8f5863f09aa09a460a933709763c9a005c3d70d720a4c9a883c5051a002c01689010e0a087c6c28049008e37749a38dcd0c5e0b6491088e3a3c221da10fc70504d20b6443b88ff23c2238c10f8e3700aa01246c84e379b42011c73c49018b52165c6f88db504d24dc2005c3d7079a1ae4161829326a200b40059347120218c4910885310f20b6438287111e6d002e1eb83cd0d720b0c9a883c5051a16a40ec859703b647ac26a805103b607648f58293005a002c9a787051c6e4d9c13482d910ee21ec47f92bb11c601ec719818f032606a47288eef26d70dcc9524e378e0a076c0ec91eb00fe204440991b510f238da9a7cdf11e3639d6134936e8017076c0ec91eb000e39d400580831022204c8da881f10f24dac6f8934f1e354dae3828e3785b209a46ee862f26b2489a005c05b03b607648f5818f26d6002c0c2805b00164bb49b98547035206cc71b400b8e0a1a2c6e5800b1ca14dce382868b1bb23bbc005c2690976002a9b5c05b1c86398c0d492ed1dfd39d600393671cea4da678d84771e6d4d9e6ee84771bc139d6382826905b221dc40f93590181240601693471b9a3a3c38282d910ee21ec47f881f2576238c73c80531c4e240403d8007018212e4002490183b2063c0d481931cea39241b981828d734d441e283d7051a1ae49a393690e0a4dcc4808d9126ce490473653678d720f141eb828d26a24da4382934726d63062480d367078a0f5c14693510d724da434593470e0a18c410f885312021aa425c887905b20a6c1038ea6a6cf0f141eb828d26a21ae49b48705268e0f141eb828d26ce30646e8936ba6d609129b9c3c507ae0a349a886b926d24d1c9b98dcd0c620124382868b005a4ddc91053738b2e16a49a8804909aa0f141eb828d0d724da4382868b268e4dcc318821f26ef214c48093590d514dd614f82d8a6e701249b78e78a6d34d1c9b4537180924dc29b4cdf10b52075c2cb8b8326d2390c029937189aa4dbc78d536983be37c29aac1d726a91ae69a883c507ae0a342d481d903ae165c0ed91eb00a2135435c8f1b1be2390c25d826926ab077c5d046b98b2e16a40ed81d923d613549a88047078a0f5c146868b0e0a4da46c293551ba2091432786630d7237a29b4c26926d24dbe25d8c14a6d7198c397536984d24d9c1038ea2a6cf0a6c60652418536196402e82d9248208ea9aec54507094d6e8f18452a6ab0a6c32c805d26b608ea9a8d36526aa0f141eb828d03b20f340ed936726d64d4497e82c2a6a34d1c0ec81db26a24da49ae8f7305364bf4759535da6a24d740ec81db09723cdc14d92fd1d4d4da69a881d903b637c414d92fd1ba14d1e9b493471bd94dae2d4859709a54da613282691d15387670e829f05323ada70ec5a90b3e165c2d28e05053638729b3c3c507ae0a3476d93671ba94d561e283d7051a4d5476d8dd526ca4d9e738826b26af07640ed9366a6ab4d941e683c507ae0a349aa84e105824d5c0ec81db26d64da4015536d9d460a64705536b9ba237146e6829904ce4d429b4d35704d20f141eb828d13814d960ec81db26c94d9e4e0802aa6cb0834015535d83b2076c4f5802aa6b34d6425c84b31bb94d666f084bb1e154d5e1e283d7051a07640ed8ded00560834745826513814d560ec81db25f9213642688daa6a307640ed89dd00554d1e1338dcc8d73076c0ec91eb1bba011c0288d851b8e11f491840ed8b8a0ffc07646ad8d5a1ae4311533f8422083c1604753a346012c96e474d89fa15b429446b784b20b1a1dac6b70d56188a13ac74d0ea6188a137c275076a09ba98ec56f26392c1e0fc8a7a84ef4cfc13b81fb160d4c7e1fe80b3099531363cb931e84ef09dc6265345880a1ee29a1c51d24154cfe13b90cb267d49362e6924ca5bb173496e533f989a07fc62f533d8bca1f4a991c3e3059e4c8a989c0d726690b262e69312858b0b241e582c4a67302cc99ac15110c92b461fe8ad0a65f03f437682e9058d23662d7833711b14c8e1268270a64302cc087531fa1521eaa66fc76b19bd4c760a88528a62f19c43c653158b8245da989c14f25b94bae06b91a2a5bf16fc2ef87db0bf94b762029158a43f16fc90f52d78af242da969c5c1217d4036059812f2019494606b81e884c31d24353925122f624bc49a924711020982424c30110912fae2df8beaa59b1074161525b8b6222fa874c50302590bde20e82f69a171f8c1fc85bf0f7233e486085731a1543061fc87e9096d35861fc91b6995f0fdc0f5427784ee432c6574d5387e60e9c21d4d5185a209343528d4d817609c2671c011125a0e0a670c6db19b9337e0bf838499bb10642ec87c49967177c2fd4caf99660fdc6574cb383d632be5c681f918bd2fbe20f87dd08752d9620e82e5086d2b460a781e6959b13a438c44dd8c8a08b21b3c41d24b509de13b84dd06ce2c1c0fe83f718be17042908acd0d362b448d68b65195a1a846598beb8fd2)) (q (ReplayFast.packedGroup 6 0x370222cc5450d110be632181d903b61b3c6d28713196227d422c802a824300dc00583d703b20f140ed812105f236146d0864323d60a1c6c8857f1b6a1a343c28db91b821ebc38f86cc85f300dc2ab800b07ae07641e281db0f161e143bf88ff23d60a1c2a982f91bea3c0c74982a10afe017402c8f851d7638841ba8adc8aa737e474b82a10afe01647c484e11c450be60ed81d923d614942a98f091bfa3a6c39b82f91119154e292873d03b607648f58643078a0f4c3d78757068e2b7c37f871f16c6154c041873783b2063c0cf81ab1c4a0ddc0c145538ca2204495d91e711f619e43168dcd1c4e00bc0d58737023619ac724855323d92d8e6f88e8f1c8622340d582f895bf190c0ec81db0d9a1b4430f918291ff165c2d28eef1e3e3c9c47f8f228243155c00584490f161e143bf81210b2e16946ce8db91b8236f447fc6410e7a1ebc5b18528824300dc56f8121236a23dc9798ec723421c4c47f4f7780ba01fa763c03715be04848da88f725e622ac44b867311fe3f640414adf806a2b7a47fcde11e6e079447f42278d1a484201bc2271dae3ddc01b878b1d8d00de6ea81d903b64a0401b8ff3038638bc0ef802b03ae267a7f9c03703b2076c015811712a9057e2308276806f4a047bb82271dae002c01b8e9d0a1e4d1a01bd337005a063c1c68d810caa057c72781bd03723664717848500ba020c01b8ecb00aa1dfc7f98e70a5033ddc1138ed703b24a040c18377268d4a067bb9281258e155c2cb85a50a5242ce0ec81d70b2e16948598160a58f393c1138ed71eee4a040ec81db005625f40ca8e2f0a4a1e1477152819c9e3ddc1138ed700164b1c74e815f82be121423c8d9900923b2a0afc655266e155c1eb83c50b2e16943bf8ee7250219e437f87851dc63bac320873d0f5e1d5c0af833f0a520a1c22e86d0a50323dc47d91b525764a046cc819f01054b1e76b92c711524d1e3bf8ee6a58f19bc76b8e4f0aae167c2d28d99258e143c2aa849f12594b1e0cf805b090a4cdc016801d0b3e0f3402a80531ce238bc08d92c71022479c8f0822106523b8c3bf8ee70e7a0dd439b92c90ede1a343ea52818092011476588a51c5d3dde1138ed71eee4a049a38d9909063b3a9a3c0491d9611d4767463583b218d2940c2271dae3ddc99b802d1da637542d481d70b2e4a040248047008a3b2c7388e2f1d9e134481184b51162201411092091d8e07245848137171d4a061138ed71eee4cdc0168ed31b324a04985807ea66f18ac3168ecb00aa39c2985c81123c246d401684511d96015499b8e70a503076402e805b1d3a393c2a3818d06fe0dcc77387811d8d3dde7bb8ed2a14b07640ed92809eef089c76b8dd500160f5c0ec83c503b63b3c015820d041e185430f82871ce23a7401c862d0caa3ddc852930b0cf223dc8f093378442146c28c8e2f06523b8a985c4831b3214648578ee30ef23b9a852c00b044e3b5c0ed81d90056185430f83c507ae0834143820f1d3a19547bb86771d9e3b5c383820d1ce2083c74e8dd5007236048528d9900ba255403f811101de0a8a852c49904ed3dde7678dd50b52165c76584d108ea145c37f86ce9ceb07e427b4a2783ee289a460c1d903b64c2a113c00b0cc218e4113867e90a3185c369483b8c72135638e867c84f30d64618422b890209da113c7271dd5002e1e283d7051a4d440058edb1baa089c765822b00aa014c6ea8edb1ce209ac71783c507ae0a342d4859707a6134c76784b90a323b8c1a78329191d08ae0248d991da608ac2408ece80f7214403d422b80aa39c4135845b1825089e0058dd51db64d441e283d7051a165c2d284490c5e12ec13c826b1ce2014429480510892165c2d28227045619242974227808e366411384d508fa429c76b44d580a238bc0238d99005a489c45588b1237e206426a807d000e20ea26ac0511c5e011c0d18d9884f3165c2d4844909aa002c6ea8edb078a0f5c146936e843f12d4552400b80164d4413c8db1008e0f141eb828d043e3c5c6f6934711823cca477c1c925cd09e60059351043e3c5c6f6802d04f23a2c02888ef1ebe11f473a84e11ee61c2432885171e6539d60059351043e3c5c0168ded04f23a2c02888ef1ebe11f470c81e5102246d48118f3291df3c5c13c8e8b0c7e19848528e3684f312c442b91e304f240ac799427988ee3cca10fc02d00aa012402993471d1636c471f821f04f23d2c24e8e5f11de01ec02e86e11d6523be0ec818f0c6b151c0c2449d80b6064c03d42798356020c2408f32843f37b440891e12442223431a8f5f04f23dda098c0a10181002e1e283d7051a4d440058131043e09a42d48597093a134c6d284b911dd127610f826903ae0124022849d1c661ae60ef8b82893b165c2d4804909aa39d210fc02d1b0a012402380451bba4d1c6e6821f1bd2197435c8e37093a4ac271bc5970b4a14a210fc8db10ae478c4118de0826304c49a8802d03b2076c6f08711043e47ac6ee93590c5e11dc7f09226843f04c46f0871100f2002c9a8802d078a0f5c14681d7268e3734318821f10a6215c43c92bb05ba13846e2811106aa080453a421fa68e48846e64131843e09a403c800b26a200b41e283d7051a16a42cb84d31c6e12e49ac8f2f00aa0014104888d109e215c95d84e10222383c02c813106a938de2d4859709a609a403c83c507ae) (q (ReplayFast.packedGroup 6 0x4c436f87271bfa3c247ac81b3010620441aa91b51e863c9c74d84b500a23f7472346df816e19bc3d8800a8263002c31c80b70cde04c433f4609850e1b42228d0c5010504d6393867c82631c9c6e040b7806e0f5c0ec83cd03b6238405b8d851b4a36540988135058636d414d86590e1611448f58d910072099416c887710ea478448286df244111466ca8da51b0a16a41e6859707a613446d08473096a36a48fc877d1b7a0e2c6c7836119a104d6098847111c2198409a413191c219840ec85970b4a076c0988451041a47ac0158051026a1244294445180162384098871d0d1a18e42d483d7078a165c143895909a21b3a098c0b71b2a3614470803707ae07641e283cd03b60b0c6da829b026247ac24682871b22099464141319b4a36142d4859709a2368425a8c24816f00dc470800b016e374402e84510262182403f880f11da0a0c7ff8df08263114405b8dd100ba00dc0ec81db23d61ff40988df100fe493c1414451816e37446f0803711c207640ed8477090237746f291eb0ffa146c3be81311be2371c6e58193001d02de05b88e10cc211423fec8e112b2002a228c4710b520f5c2cf83cd03b604d4161845109c50bce7858e790e160bca258cea708ee3a8a007c05d001e0a0a09ac83b001502de01b88e1001602dc7ff802f03b2076c09a820d00560144258805d00fe204440791b511da0a0c79b8f1b2156390a258c13503b60764106802b00a200bc7538eb71d4638ac38584b5218a020c24e81ab1c9a1df47554135805e04d47538ea31cda086e25891a9205504d6017805d00fe204440791e111da0a0c74784b11e3502de01b88e10cc2002c1eb81d9078a076c8f5848d050e256405b805d026902de0ed81d923d618e405b81359d4e3adc736870b04ca32c43938ec2816f00bc03f8813112e203c476881123c2076c0ec91eb03ae082c1418e8f04ca086c4f489e7173e00ac0298e430cfa04d437f87fd016e13c479b49598e3a4d32470c0bf006e0f5c0ec83c503b637a46d68f2f1d5e25647b188e11e2647ac1438e8704ca240454448e192b23d8c02e802f096a11dc03f8811101e46d447692270c06046e470811a92b3017401781d903b61c2c14d828310be218c43c92bb05b201fc13284771d0e47ac78948ff821a2a2a304c02f006a3772303cca503f22e722a9d1cf0d990d5640891e109623c9a17cd16f047504c6019802f1b99046e2708e14817f002c17c868d023611c401b83d703b20f141e985a503b6153c32191eb050e02fc6c28d911b4a099401c888d08fe214c6d491bf0cce13848c08d89022215140988957095e188c369874b0e8502fe1e283d703b6076408d854f23d60a1c17c8471006e12142418f2b1bc24af4002820904ca22342709181109e215c0888e0f0a8e4aec4ac80a100b2395405f835485f3046c0ec81db05f247ac2a7c54f08fa120c785454f9b4a11d46d042f9823600dc0ed82f91b0a36d46c8870904ca2234429887926ea0b646c4829308a3045c08142f983b2076c242847d09063c2c7958de1257a3cdc002870904ca2234429885710f24aec16c829b1d4e083c370802b1caa014c24e8e3482433d3c9798f0e823700dc17c81210016046c6f28de10e26114208dc5a90b2e076c0ec855323d61344005864505f200bc01b811b0242153c34686cb0c0e23fc40891b50c121c4c7858f430c661ebc79d460992022a62303c6711e56127c95f454f806e048417c85530a9e1c4c08d81171531153e0ed81d923d63cac79b8f0b0e12153a2a9c03705f204842a989f50c11154e01b81211d06001438985530c0e3a3a2a9c037000a1c4c0908e8305f2046c47f8811236a408c73c848b12022b3a08dc2f9001600dc090855303b2165c2d281db02361824741820d23d600ac02885288c130a842bf80591e9e1384709411b801600dc09082f90aa61bfc4fa8adf02363a3c00286078ca2145c73c848b04ed046e005803705f204842a98adf0dfe27d401785a903b2075c2cb81db041a47ac01584d100a2153c78d8e330ca22b6433c86070c122b74728819300b6127408d88110ffa2d8c6ce4df58c3a1b4a6cecb09016e2b8a5b1c1170af62a4256ec1d9079a0f4c31a81c10a8e06342bd8ce295b300bc47b88fb236a4aec041849d031e18d456c454f805e153c47b88fb236a4aec56e9023010612740c786351ca9153e979854f1e6d2b7e37f89f5005e07640ed868d0e3e199c47f8811257646d447d8e9b041a19148f586231e4e408c8d086330ca63cec39e8f3e95bb07640ed820d23d600ac0288e35204638ca56cc1d903b6392472a91eb2046394247fc02f0106079403f818f00b618d447f49f5911a0a842bf885700b2016c95d8083031e18d473188ff89c238022a9c6ff1bca114647f8dcd0c5a00cc4fa8811257646d447d84510cf237743288653091637c42a98545230111466e680330c5a11424fac08300fe063c02d89f491ff07640ed820d0c8a47ac0158ddd005a01446e388ff010612740c789f58c6a372a47fc811257646d447d863325e646846fa8df10ca619543468df91ba21cf49084737a5c6468217cc7371b6a00dc38482f91b4236142a78da48e6f002c6e0871f05f236846c280370b52165c6d284d10e2612d44808ad885f3361401b800b07ae07641e281db23d60a1c6c882650afe36d434682f90e3e) (ReplayFast.packedGroup 6 0x794408880f236a238c47692e506a6057a471c6030caa196c7af8f7b002212348b98f168c17120c2408f5f0efa3d2a0afc1d900ea057c0c6416d854a196473f4015841623b411d82370c1605b400a42bd8906195415e48e1a59e489a43ac6270cf11cde2a787371e15218e0eb86e198a61b760fb8b928a1f3b3c79b82831d4d135e2dc83f10f5511460b987651ccd003e0cb800e86ab07d44c5420780ee081a10fc5a90b3e138a09ac299181904c614d9361050503ce01b80f300e23622079c03700ea07c46c740b583ea252a047c47904ed014e14c89c2806f014c05a820f03b2076c09a8131006e0d5405a85a90b2e014c107883b09a2087c3348245001a023c1eb81d9078a076c0158047008a0a1c22880f3204622ac45891bf100a2234701917f1c4d03ce02381d701e61b8460944518e2611d437680f318310d5600580b50b52165c029820f1076134410f8fff006e023c1eb81d9078a076c78984b50056011c02282871d0e38ec1329354811f087c0058355006e02d4029820f03b2076c09a820f1076377423a871303b2076c015820f107637740228dc7011e143c6fc86532461023e0228dc71b9a0f141e98dd9068e0c8461a808f1519087e26b8053016a083c01b81d903b6114410f8de11e6e3cbc384820700560a4c023800505e7223436e8852843f014c05a820f03b2076c09a803700a602d426b84510b52165c107883b09a20f5c1e283cd050e21d4022820705260b1c43182f301fa087a179cf131cf23c6c17988e31119218e6f48ddd08ea218a43ac1d903b600aa228c13d08a2083c41d80f310ea11d46f482651d0d21d6107883b01e607640ed802b005a01144318265096a3a1c85a907890c737a46f88dc70e261ff6328923089af014c05a800b0c72198c3fe44519bc2099400240f389ae377205ac05307ae0f340ed80b501e61144161810303b2076c43189c30055218e0eb808d170a20c60fa8afe88a3138405a419383ae1ae2079c0b5001600dc029819308a20f141eb828701e6198431c87fd892a1a0a079c4e101e61ff4736829b1d1d1ff613288310ffa3abc7518eb708ea15fa3fec29b1e363d8c23a87130caa145a079cdd1053637c205ac3c507ae1144143819300a600dc00587fd016a3874079881f04ca20ac446885723c620c4811936c906301249ab482b9c2a0a64757481f9cda0a6470140f3a6821c749a69224816b00dc3fe83cd07ae0b041e28451050e002c2d481d70b3e207c4ee89a104ca02ec05a8e6d1c0627fc030922509c603cc415886312b239b48dd8e86903f064c01b87fd079a0f5c16083c508a20a1c029800b0b52165c41d84d1103e20c460682651cf211d474348318b52167c418483b83b2076c024802a903f1ff41e683d705820f14228828700a616a40ec81d70b2e076c268881f005520c69a084e2903f1b8461147fd87ae0f1422882870326014c01b800b0b5207642cf859703b637446e284e3103e00ac02484d11bba1ff49a084411bd1207e1e683d7058200dc6e88dc50532044c4ad47fd8b52165c2688ddd268211d46f446e1811e1b7e5398a9301762a2235cc97d0a6b07d44cf44d784ca39e2228c053027b07640ed813c86ab3ffc6f441a987ae0f340ed810309c20b0a0c9c05303b2076c098813d841a04d6023802a82633784029803707ae0f14143800504ca4d5c0eb80450d7238d2060c323181d02fe40f80c0816f18e438e921480a702fc01b83d703b20f140ed80b7041e00ac01681311bd236b479781351ec61c2c0d491eb00a60a1c7438e3b04ca0d5422881931e8e06ac04188111026478443c813d05b23bdc149835d06a60dcc1ba8e5b1ed614d426b419383b60764107802b00a638ec370848b1cb624b40c9856f163511460ed81d9041e00ac0298e3b23d63a1c1e283d308e21204272892d1e8e14642b58f67069e0ca464843559bd2076c0ec91eb1d0e0994107802b00a638ec797802d06aa12047a386e11cb6114424e43559bd2076c0ec91eb1d0e0994107802b00a638ec797802d06aa396c3708f470356020c228c811103e077c06141a9806e02fc0988f2f026a3d8c3858dad1bd2076c0ec80b7041e00ac0168f1308ee12d410d8e8700a238ec0d483551cb506a60ed81d9041e00ac0168de91e5e086c74380511c7612d423b92ed1dee06a4228435580b6064c3fe4135806e02fc0988dad1e5e37a40ed81d9016e083c015802d0b52075c2cb813509a23c4c25a821b1d0e014471d800d0222077c53f421b88ee086a09ac00b0d1a02fc09881db03b202dc107802b07ae0f1432191eb050e1174367871f1edd04c60058fff001618e40ed81d9016e083c015802d0cde00dc2d483d70b3e0f342cb85a525f2134409892ed040e429c28782c70aaa24ac7ed813506aa19fc3938f4286ab11c41aa8f1b1e1e3c8c728870b0a6a25fc3938f2686ab167c2d28555079a1f5c36f8de51eaa12d41aa46df88e20f342cf87d70dbe37e47c48e67096a1c2c02d819f0ffb13c4418807c8dbf11c41aa84b51be2372c385853512fe1c9c6fe435595aa1d7c56d41358b3e16942aa85a90b2e13446c28da51b42363c6d48dbd096a14d456a4131801618e405b866f026211c409a92f90262370479384771e8506ce0d98f0f08ee3caa0d9c47b09023c2a098d2f903b6076405b820f005600dc00582770922)))) (q (q (ReplayFast.packedGroup 6 0x12c00b82b7001201fc041805d00b6063c7158e4d0c6a06ac755400986be1b7c026804f003a0adc05992bb11f620ac052805d0011029695d88fb102246d40058e9d1d4613bc389868d0cce18cc8d08ebb0ca6190475f873d0c450026316881123c2088446d83e7257623ec40788ed01e20af48d98d810e0e09340528008905739e47388e6d0c561c4c32a86788dbf0adc1af800b03b2076c0f2882b095e133447488f300fe204440791b511da238c9068e791d460834475802b00e21b7a479c1d903b6015c02e802b041a39b2474c35f056e20ac00584cd095e079447988e900fd23ce00584cd095e204495d91b511f6238c90680f11d4523a60ec81d703b6015c02e802b1d3a3a8c4cf8713241a22ac44b8e7490570adc1af81d903ae076c075825f1056236c42b92bb00fe020c02b818f0327064c015482b8016076c0eb80eb050a097c0f28e711cda1c4c02e8655026201fc747880f257623b447d88eb234223a215bc35f0016075c0ed802d006a00cc018882b099a2464075848b050a3a0c15b8e2691d3138436f482b854239e20c4c82b01d60a140c448e3895e1334767920d1d951c8e0eb81db0e4520ee12f80ea9057133478546df83ae076c70586df1c051c8e016803500663b2c73886df899a0a1407546978d2e182c80846978b3e0f341e985a50e861ebc3e9460b8d1a1f2438f86fc8a2f1964141823b054a381a277ceaf1d6e4bcc751435f806e01e41af8ed71d9e120c28b435f806e01c403b807906be20ac277851780e211940888a9089df120c233cea70532383a1afc3cd006e01c41eb8077058201e447f42a1809a0a8217cc6390d2d014e02a805285c7014429642b78a4a1e1474942a382fe073a150c645050a08b2123c105021200da10dc04700a5057e90c8a5880a709f426e400b80163cca01ec65b1215003e23e8276801700f40058ded02be013c0078e1907ae07641e681db03ca01ac759802b04363b6c16080528437086c0af800b1bda013c01e848f03b60764035802b0c2a003c2cf85a91182138c237810b11d2025c7af856f08fe3d2a10dc15f007a123c13b403d9b62057c01e848309023d7c7a5813f8cc209fa01ec15f001637b402781e51d6636c410d800f1c32016401e8e8b0066360c03f90bd014a3dcc09f8f5e8437003c01e800b1bda0f5c1e28289022a028a0f2c1d903b6083c03b802a82bf00f47458f170c6e01042cb85a9099e003c70c800b1bda057c0f28db108ee016442d41e587ae0f140eb81db0086042c14480ea82bf165c2d484cf1e2e003c70c803d1d16002c6f680a324be097c0218db108ee016409ec63700824924910400f807a3a2c0058ded0b52165c0ed800f1db6041c051825f00e204f40818f17099e0a4c15b82b1008218dc92f8f731d66010c32c8db100ba0be4910413d801637b4027800f1db6041c05181d903b601c4081802b11820adc1718f7326063d7c38389d6801f00f4745800b1bda16a41eb81d9078a075c2cb81db059a0a2405181051b6200cc038813d01d600ac267820f1d66057c30584e11cbe003c7b9415f80ba00f4745803304ee01fc24692bb1ebe23ec078413d807a3a2c0058ded07ae0f141668289014604146d8804f00963c5c71f84770c6e068c13b808310224aec8da88fb017a3d2c2488f5f09c24bcc7b940a38b52075c2cb81db01d2038c02784ce807b002c6f681d903b60834026802b00ae028c09e8eb3001637b402685a903ae165c0ed806b00e236c470c803d1e2e133c01a80eb04be09ec76d8299088201fc7af88130c7e198443c904b05b100f603a8e5f00e238640358db100ae028c09e8eb3001637b41eb83cd007a09ec76d82c10532308c24584671e96309c0cf81732695028e0518db1090612047af8f4b0c7e429a051c06b014504f603b80a2807b01342d481d70b2e076c075803d099d028e0058ded002b01349b2400b8016083400a8e190b52165c05984d303b2075c0ed807123d63c5c25a8b8f00560144051400b827a36c401780151b063a2c0af8f5f090618b40058eb300ba128c03f82a10545002e00a8e19016601bc00582b1040d057e74581e51e2e086c31e813d1b6216a42cb80b309a6167c1e985a508e212040af845f1e9623cc00b801d0cc247e428c90808437123413b41e5827a36c401780151c3211dc10d902b1db622c41af88191eee3aca09ec0151c3216a42cb80b309a60f5c1e281d700ca002c084813d051e1b7a0b6c4750a2d00560f285a90b2e02cc26980151b6205b478b84b508e212542498f5f1e9613bc81141e58b52165c05984d3002a36c42cf80ef02da3c5c25a806b0016138c0ec85a503b607940158045048e3d7c474863b0a5d091e25a847518b5079630a8a3111d211d47af416d80d6012441d848f0c2a117a051c1df1c7d00560598015014601dc01b40a3802a03bc2d4859f0146138a00aceb300b20284059816d1ee6057c0f2924f0029057e2d4859709a6120c23b8f5f1e2e18f41238017027e002a00ac0a100b23acc0b68f7302be397c01781e51022203c8da801505323b6c47192ab0e463d7a471c293005e16a42cb80b309a60d4c1ab83611df600043918f5f20463c5c4718e8b057a1bfc96c8f8091c7165c2d291e500aa192c24585438a8608bc19e852a8e47199c39193030cfe3c5c312917282bf3acc01780590c16) (ReplayFast.packedGroup 6 0x36646d287130a461ff46da4239891636842488dad0c5636646d2871308e2365432a84412342362447a88ed09c201c46ca865508e236640ec8db50f960a6c031823908c224cc6c7428b84ee0024079800b12320a2c2a78dac851718e48534285802e010c01b423783ae076c14280e282df01040b7419f9ce23b2c020819e843f18cc19490988367119c76741ab808218dc91040a183ae076c07186c101c90026004800b0b52167c050803700e202961af84e2814302940f281ab08e2002c48c80a100ba12c2050c1ab08e2002c48c80a503ca002433080a10c720f5c0ec81d7079a076c0d9807109c212c49b4802b05860a6c32c89a10cfa1bfc0fb9328836706ac238800b0012198431c84d5043d06ae0d580a1014a002400581d90b3e165c0ed81e52612116401581b3057a0a2c7858277092208dc787428b83ca076c0ec802b041a0a2c01a807f101e23b414184e1056d0a2e1458ea2857b167c2cb805d00b63a9c726877d1d5608de2fc85f113a506ce05281e50366017402c8e0483670f3405281e507ae0b0405081db03b21164015820d214a06ac004800b261206cc38e82371c163a8c73c8299006627f403f8461101e3c9c476883325c2196c7914237841a00240059309014a0794050803500fe204440791b511da0a2c11b84af10aa489c40f82d6846f02940f2800900164c24106828b006a01fc40788ed0cc2028431c81d703b603ac12f867d027a118440f823b046e196c1a987731d2d0a2e0eb81db1cda0a2c15e813c88b306ac004800b261202940f280a100ae0d7c15081b286bf198431c871d08ca19f20d9c2b703663c2c287803521610ade0eb81db1d1e3c6c019813d00fe097c40880eb236a411a0d9c1d703b61c2c0d9825f01d612bc14582832002217a145ce6d1d4600cc2888854836704c4736813d1d4506ae01b800900e2002c7ff821e833f002c0eb81db01ca038c257825f050a39c431b816fa44e46a491040a1814211c40d980711c0e02940f28e9d00ba002400580b71dbe145c152885f104e05bc9228dd482df4c240d58eca814306cc0388e07014a079474e805d0012002c0508ed3092202dc76f86811baa1c8c85e40a1836601c470380a503ca01d47278e9d00ba082c03c819f05163754041802f01422044088846b08ca2b2c4b4816e851706cc03a8e4f033e02940f280711d3a0174004866100161c8c98480811d96204440791b511da18cc28b8ee31dbe1c7423290ba836702940f28e9d00ba002400581d903ae076c01b802b0e464c241068ecb1ce218dc0d581b31da60a2c15b8e4f033e020440891b523c2215491082bd895e20ea15bced31d9e0f142cf83cd0b2e0adc21b85f90be2218a15bc5970b4a0adc0dc8528856f07642cb818521661d32145c009001600dc9848ecb035609da0d9ce9d079a0f4c8fc877d09223b9c1c58e4f06c228620d5c4771d9d02f63308017006e0f5c1e680bd03131384160413985f210f206fc1f915d902f600e8639078a165c346871d0c461bf434b86cb01be1b32052c009014a02f4078411b809e012c71b40f18b4a165c00b8037009e012c29440bd892209da052c009002e00dc027800b0c72429c0d9400980f2002c1af800908e224642a7800906be002c23889191e2611dc7974009801202f4757805d06be3b5c0528f13006a002c0eb81db0236005c03880f11c2a01fc7438811101e0a148da88ed01d64b8425792f4823700241af81d903b6046c743820d009a00aa08dc35f017a00247578ed700ba0294789803500fe203c47682831ec620448da807903ae04f442a825f095e148c07440bd80120d7c76b80a51e260794025804d1c763a1c31b828b02363bdc02d8e5b26d6063c0e080831e8e20448da80bc823700241af8ed7014a3c4c0f2804d1d0e18dc01a885a81e302947898637006a075c0ed807f027a204412f91b5027203aa052c00b03ae076c02784cd01d6097c1428e87014a079475740a58066017403f8811101e478447692210506180c08d8f6280130d7c03c800b03ae076c00480a5005a00d40198188814b00241af80a501e206ac15e40f186be002405280f1035707940278f0a81e3002405281ab03b2076c07891eb000a3cdc7678ea70c5a0482078c0f11d9506ae02b807700e23b3c15b8ea6814b029400481ab057b3a9c02e8ecf09c20ade70790b111d506ae0528449001203c4767412180ba1f2a078c0791e6e19443848ea700ba1cda052c35f03ca012c0048e350c563fdc0d1808280130d7c15b86df002e013c025804d0012029438980f109c206ac315920325e646847478e430ca60a2c7c48eff06ea49bc1498121115622c443c8819100a0b6c0418221084e063c42c4121a5e618cc4528f8508b204820d5ce791c6618b478d86510cf223dc47d91e125764824041849d1dde063c9b58e5081e31c4c027804d0096002c0d58e791c66382c316805900fe204495d91e111f6088433c83290ca6194478f8f2301e23c6a0d5c713009a012c03c800b03ae0af490684af022a03a412f84ef10224aec8f088fb11b64bcc8d086530c6606aa277c07f010601640d18dfe857b22c48da881911ee01fc04191a100b2016c0c786531c02388c1bf92a483573a3c74b8e9301e31a3439e86412421029636f933706be013c0258e2f00f209dc0d1849f2616020a004c35f0dbe)) (q (ReplayFast.packedGroup 6 0x490a2a5c6fb0a9538063538d669bff160c29d4773a6560b1230ec61d0c2e1dca6fec6410d9937e644589289be3084410782c29bb303fc6ec4ded90121c5a6f4d28f0f4d379e2f187d69bcb0d1c6e6822c8df34a3c13946f38de61be43114de18c7219fc6eec6170d99376616286b7048200aa6d2cda5058d375625292068adb13f4297852b0ada2462412c8250a6d3746119838083c337340f083469b9b0d1c324834a9b9712b40734dc787de09c494787ac92d30d2432289688d7b171435e87bc9b7b36f43d54da9883e36a26e2c41f0fc2354a155c4170db60aaa6e0c6770e3536f62c087c49b7319ac3b74db5881e105c6964439883e1f8421c4db18b4616542944da98fc228026d2c6f925d20b025f3c40f17cd368633486fc9b3b1f9c0764d998fda027a6cac6fb059536463af8d269b1f1bec372866d0b513636182838082b30fec0ac80db03cd36264979161057936161e882869b07105c5df42258cca2fc43b7416f844a05ba6c0c06925d133e60b4836490b3171c42c4cdf8b9620e2668c2ff068d320e1f287a898471dac3eb4bef8dd21f5a5f5d05b18892f9e3b0929a973f0f2416b4b638bc2127258dc6c102e92bfe236802a95df19dc3ca4adf87460c1416b4a7f8b8a0ffc53f4add8eaa216a56dc2ff05ad28063748a0095b3179498c47bb8d7a1eea56ac7d901d92b2e1ff86bd0b9229fe3aa87bc920b084c4824a6b98ee209c6334a4d8b1e44fa50cc06501312816351824d04d928062f287d493ff42440e749fd8ade13f494c40ff820203fa2bac57503a527d610a834693d3055c1a3407380e609124f3d1b10d5127760a381590055152e0eb85e5094a172c2a549a18726311242fc5c310bd262e0ab834c92ff02cc99148e987a20f0c1eb88e892d30d241a580510459256640488a092672934311492d8d4632e2485c5b50b722fd2482c307005523fe2e184550b42149a1a7c2a1069d21563b4885491e713e429d473f8b86133a2d4c2c311c60b1a2a5c79d240216ac335873f0a961dca051c5970b52028c26948eb809e127a460d1591182498a474d18d1c3e0f7222bc04d08ad238e03792e89183012c07346bb8dd2179421186bb0fad21d621291cc90c7184c307877290bf115426740ad815a097242dc4550af614b219ac33507b921660ae81ee8def1bdc31148558ece188a220c5c70881129e12b84a6907721ac991482b809a41c228bc3fd0a2d16862d084ce904f1a845f3481f84a64572407c29d045a011c24f480587fa45623fec5e109c51d7620b8aee8e9b0fc484d473b850a46e2251c48309451cde32a88748e47105c8af47198846337a36fc4fd2639152617785488573017415c46978ac647f2340c06125c10d7e2ec835e857b104c15e467d8bba4c6231ac5bd107118ce02088548c171994305460387f22fba1a1c47b0685126e033849a8a9f100439d45178b8e40ba287c5bf19f113be1f2917a89ab0fe45f544b18b9a4d1224ec0771259119e8f28919050d1166931875301cd11068ac9263014e474a1afc4190f850b5e1ff81570eaa0d2a15ec5d51ef90ade2ef84230fa50a2e335854b08dd0a1606a8ad0848f1fdc0c5423b9bce37942d5423787fa07aa0f2c2d3245506ce175843c83531f9c8de419f881a1b6c16987188327160c2c0840d0ebe483c3e1416f87f641241a4411b8b96498a079c6c90f7503c602e91b281d30db42f08495209a170c27e9362817b170c2528598814b01048ff40a18eba08ea016c1f71a71002600585a907ae07642cf83cd03b6002401680a101e636646d480e91b12369408d93091b4211cc0788d9505820a6405e816f13fa0294015416f8012028408d800b01d203c46cc8d891b2a0a6405e8465079a0f5c16081d903b600ac08a895a817b16a42cf80bd09c503c601680f103c9046e0168009014236a46d28dad08fe366438980e91b1203cc00581d703b6046c0f28d95053211048dd8da110be133443c80eb04be0b6208dc11b01e504e631584790f9503a6038802d001202846d480f30b3e165c6d285f90be203a46d0847304ee127c330800b078a0f3409c886281d307640ed804f13a600aa050c0a101d2019412340e9801600b4074806b08e20a142d483d703b2167c1e6859703b600dc48c85f903ca00ac16084e302de064c7658f0f1c163a8c2f882991401064e1e683d7058211d42398f471da6384c755871d053228042758a0482df0f341eb82c103ae06cc50081f9134103a6050806b04ee0a140ec81db0126064a050c28503b2076c03592fd00d606a40358037050a002c11b80e908e2497c266819f03b60f5c0ec83cd0582028440f895b00550286074847100160a140358037046e497c25784cd03b6075c071825f033e02840ec80b7092a3c4c7859213005503a6142806b013102de31b816e805b00b4142806b09260264016806b09260a1401b800b12322304237854701d216a42cf810509c602dc535423981b21b2a074c037050a026408280e91c1607c472840e981d2087e23a827681d339540f88e0e805b002400581d701e6366414584710922122c6d28dad1b421c4c315823903ca00b4025804d1b1a364410f8db90c820adc07488f725e619e46da86530d1a484439e8dbc81d346d48f0920d035612bc12f80e8856f00241458471091636842488dad04720794079804b1b1a) (q (ReplayFast.packedGroup 6 0x58c3a285d304ee1f347ac85f309ca3d8c7af90ad125d3d8e0fc8bf89ebf1ffc5c74f59a15a23927aac1570e7e3d3e28c834a9e9716742d384e29e8f01d42374f438cde188a797c20d1e5d3cfe2e687bc9e77145c91f48598b6216bc635474f87fa21622bfc4830afd0c26184874e9e6f11f48924f3393ba456278bc29b1e2d3cbe10882889e5719143694f278d360022791c56317591ab633786ac9e3f158c5c644598b9a468c05384589e3718ec31f83489e2f19649944f1383fa296a6fac6131be90c1e28083069a67158c69940d381a600aa610c41518413c3e28b8e349e17185430f86d2860f0c1c7fc48518c1e214277fc5170fc238d277bc1f903fe156c5ee47cd8b6216cc2d78bf88e9f1d3c3e64edf8c7a149a71ac1ff1c693b6e0fc89aa9d7f0efc3eb4e4f8136010c0894bdb83fe07e45ed4e3583f22e2a700c3fb20c9037e0ff81fd01bd37fe0e181bd119137b6035804701310ce642a87d6866b0ce419a4dc18ca219e26abc307028604b2583c1ff160d281627288d89147174c449411b81ae046a3b3c1ff151d1bde06a81168deb07f40ff8a648ddf173c29b443b8bae05cc0f943bd894a036489a436b89ce3702112c40d11462efa0d9ce4f24a5047620485d90f320b541f0824d0e4625044a488691d56203437b8315085502a661d8225083e02a408e83f71dbe10ea08ec225083e2a5c0d980a918ee08940c585e5107a1bbc37a86d7083e1f4c3ac89d3182e30a4168811d07f23bfa08ecb93188a305c6148c790602103c12683bd023902a6112818b0bca20f454b841f0fa61e743b381d707ee471421d82eb06d602a23b3c225152e107c0d982250316179441e86ef0dea107c3e9876718ee274c5c98c171852105431183e905a2093477b83a50c06281463c41b387ea06ca678cdff117d08961128c3a94d737b44a2422598f608941fb8a6b1aae2a5a535ca6b18ee08941fb8a971fd233c2535c225083629ac54b82eb238929ae20d8c77044a0fdc54b91ad096e47147f482cd1db61e6460b8c67185210642ec83e70d4a0934391894112623a6c5358ebf18f1355e06a82eb03ce47141e582871a430a340288d56844b30ec63d822517252fae1d6809e844b0fa463b8e351c02311475785d906023c2c04f8d21071a30a45f586db0ec20892785ca970bb238047578c4507d2305c7138b5d18f209341fc8fe9185138d663d8a971c020bac1728c7719e333c43cc8c17185231141808eab12822f9a700cc3b152e38d41c68f0b096e027c1fc83f5059a0b9463b8c7b182e31e461484190bb238044a087229e173b6c71ace351df63c261d2809e9e0707d45904eff8b8a48143dc4e3598f62a5c17582e51df60e9425b83f91c6a31da77dcef71725393e72788669def07d45864e35982e30a463c86a31c693a8e5e281f516790ef61f487970b721a8c92392c3125e0c8c751411d85a209341f4840f06021e5c1de811d110e07c41b24a058f2e1d242dc88c50d463bdc49b8dc710d6098c5024ef78e921a8c891864122393bbe3919199104d0a565bd81f5180908965ae8943110e0d8c14a82249dcf171c2a74ee3a3321eaa2c6c3011d550dee94b858d03cd0abe1bd82ae9dbf32bc1d64edb98760e6c5864ed78c72467a769c67704ed3b3e32487568dbf171c36f482990524c02054c3dd015207b200cc0650032025a3a0c0db029a079a188c741062139e673c924281bb172c0a680dc9d9745e49154ec79fea1e4a15ec173057938d671a8e972239391e1d890e285ef0bdc21d426387ce098c19183151c8d3b0e05991a299f31a8c67c4ebfa3464b74059812f065d07a635184ee81bb03740f44ebb87ca1eaa75bc66b246d3ace3b0838e9d5f104420c8d2c9d5709341f387f89d4f16d445f4cf98e921e9a1c7c301071e33e2751c3eb0f593a7649887a71d3721a43fc831d04d93a5e8cf868d1cbd380612683ef0f2e21a43fc8315140924b64968d6919861a946bc492d9c021a844964e019c023302079c40301e5399e27e8e669d27100c1ee4e8f850e1a34745c6450d953a1e013802302053a0e21185e51d061bbc3eb42a787760bfc6e882a691bf103c46f4e838bca188c42a86f50fad39fe35f8e1f0f6d39e68cc905a9ca339e47288d049cf30e641c88d1c865704bc195413b8b1e04ea3a1c5050e8539d62e291b69c9b1afc3f38e4c9cdb1e6c2e284fd023d399e2b7852a9cc70fac4134e4987760bfc72440e58086039272fc60f0df9396e1858384844b440c11291069aeb175c6ba4c238846308a72ac6610c450cb63a2832c9ca30e4c67e4e4fa2c21c8a726c5c51ac133c66da8cd5082633c22a9d0df0aa64372724c38304660aa215ec4130eca49a415e4e47913224ec3d345538c82154a71bc6451c6d390e18583dc9c7f0a24026863f045d0ab6156823c9c6f011c1174e358db64482196c215065938ce8c39199177d186631d867f0c321d5a717c17f0bc247ea715c66311c5058602281609c4f16e4712d06f20b5059602a81649c4718ec3ab4e218496491a70fc28d0512004e02680129c3b009c00e80e49c331d547054d919c3236446964e198ec21d8c6ba4e158fba062a709c49f08c619fa37bc3e304d91bc637886f69c1f0f8c1384e0b87fe25a43de4e07803e005c0734e0580864c32701cde5008e0d1a0f0c14f03c22b4240ec4c1103a) (ReplayFast.packedGroup 6 0x133a615cff523c9223e1ab84291881183623883d90b4e16541ea85a3041a18348538ccf008e37b40358fa9111e086c085810909a602c48f2802b20e22b0695c935f0259223e238860d214e333c7d4804700d6026c4479071039242bc560488f88e218348538ccf1f52011c035809b1bda480c3d083d90b4e0f6c1e3859d079e16541ea85a3041a0a743258165213647947a18eb70cce055c2a48687111e14ac21f910f08fe473c76a8cd71d5a0a6c615488f8a32223a7d4c04700d6026c6f6920307b20f1c1e7820d1e2a0a743258165213647941428f430cce055c06c85491d623d9471e8deb1fea3b64161829b1e621c2c7d450a78c1a480c23890a71e2a47947fa919fa40608343258f431d62467c14e4ff58b4e16540298ff509a5429e3068483090a46c490287810ef2429c7678f3ca40b167410685950f42169c1ed864b1d6e3d028d8c79f0f3a3c448fe91b11e4947f63c087791de23b3c7904f878f42169c1ed859d0b2a083478e864b1d6e373628c8f8b0ef23e1a354c68b0e021aa2667c60d1b46167410685950f42169c1ed864b1d6e36fc9018daf1b4e11fc6d585190ef236ea306c7a10f3e0834306862308da1834667847508f211f42388dcd1b4d46966db8d9707b20f3c16191fd1b35373610683d907aa168c0238ded045a3cb495c935f025a00ac8aa915299f71c240308130911f4d7c0e4834a8c1b333c23a847d089211c43248da720e23cf4023806b013607243c38ef2847f082c39c83610c1a223c11f4ccfa40647fc6d78047199e19143248f691ec211c4035809b0892169c1e383cf0b2a0f5479884cf08e612cc7a492b926be07248578e5d070a38f46e68ef91eda0d6c1928cfa999f480c8ff8daf08e201ac023809b1bda1e841ec85a70f3e0f6c2ce83cf0b2a0f542d1820d1e863adc311822d1eda199c79884731e924ae49af81c91cba0e140968ef906b600ac8aa91a5199d480e106863f1ca947fe23b8f30a3fb0a6c60f47778f3e1e743358776a3ef4cac9ae849ca2f745ec78287851de947ae01a88229e871e843cf8f42a123424477e51e99de23c543c38f209e9f146c7a751e78f063d228e7c7130e0e3b828dcd1b91d5a3b3c75e91cd0ef23b028e6c79f0f3a46c28dcc7a10b4e0f6c2ce8595041a1dfc7608eb70c9246e28ddc59d041a192c2ca87a10b4e0f6c75b8ec11d9e1de475e51b98f0a3af26dcc79f0f3a36e28d9cda708fe36aa8d8c66b0a8a1db27bbd09b0c961e842d383db0b3a16541068f770c523d4c75b877f1f19429679087851e213dde7bb84830cf21c4c8524f778f42169c1ed859d0b2a3cf475b923a9c2311f478642839da246ec1418f3909c23842767c79f0f363b3a484c67912123dda767c33f1d9d46a63828130a33f426c3338f6504be017476c81310e163cc272ac7a10f3e39528c1c04d04f6041c939517f8f42169c1ed859d0b2a3adc792517b8f161e1c7a95179805e00c46e451738f0200028b7d09b0c961e842d383db0b3a16541068eb70cce1e047c587010001429e3bc90a70a323c128afc4bb244d335e7888f510cce426a118c47d04611dde2a2877699a7334c3af8cd6a2bb0f1c1e7879b0f3a44fe21b87eea0e344fc78884751e593c1e8388f070f0e3e32838c78120e144fe23c847f1e1944967a090c58f023bca560cf2515031e04778493f960e2b040fb8a8081bf037c49f81fb03ea2f7a85dd07911c3238477a4ccf9db23ac41ec83cf05863d9414d8ed91df20f1c1e784370852333a859c5950b464262858c49304ed42ae2fc8774a14f1e043bf8ef48d3b151c34e50a58e0e199c770509b8f421e7c106864b0c4542663248526905b20b47508ef10caa46843898ef2905b1e842d3879f07b616742ca820d105a3adc311866721321e047925099a5e61e047c5482d8c8a192441686550f0e3af2416c82d21231e1c7bc50818f023b0283cc78b0efe3c1a838c7791e0923863c08f5689ef12cc31788e109ed3f661fc8fd8a0cb099c910504d80c20a64050504b87ee079a050c655014141262de91c88673108419c5047894a47a2111c637044540be3b38a9680270cfc009502b80ce01149884ff98d820ef27fbc48d00213fd613d829c9fe7250449884d683db0fdc0f642238446114a7eec0d905d605d27edc6a518353f663f487b89f8b0fe43f4843c9f730e9c8c88f89813e3e1620f87ec990724846414f8185aa10aa3ddc3f90fce1eea7bec5b314e5249e46889268ea30e6411246c38d861d443de4f7b88322efa7b9c799049a49ac3914f6f80de47da7b5c41903e53d9e3af853e95bb055c56e443b882210ea702c10b1c09242e2d8890a8e870c3c3a143d787ae002434d83c5051909861f78260800701040014c4d87ca3132197c3e7065d2d762098b5c9573100455c4ce380ea338a0b7c63b02dd1e963d28f638a2e3d527afc5471e8d1ab610786ac9eb33ee423a8fc49eab07e40fe8ae29db70fbc3d44c0b83fe3b6a00fc01f002e03aa183c143060d1e962f38eff0f4a1fc41648e348f4b0e9c8b883f31e760bc41d384370792045407784070bd61f9c77f8f59235a12940ab856f1eaa072c1a5869b02c61d142e981f903e6211c4258931128e1e947af87c318153d6628b8f589ebf07e45eb876317fd3d6679d82f1022a0fcc1d3843707921f9c2ab80ef080e055c2bd81cb0696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c00685a70d36479414e859509a603643068a90801b01341038077158208340268f430c4a0034901803b1d9e183404a8f151db200d425992270e223f8204ac20d009a3d0c324820705260034901803b00f23b3c667860d012a12cc0908ee518b61de424f91cd1dd104868f588b1103222ac43c80350e1a0b6c041820509ed0256106804d1e86192490191e9009a4cac1ba920e809b0034901803b1d9e183402680950e1a189c0908ecd1d4a413402e8e0d0f96138478e41219d9e0034306803b2406013404a870d23d646d447b87371d3e46e4416404d801a480c01d8ecf0c1a013404acf151d6200d431784b300ba1444913404d801a00ec7678ccf0c1a1e843ce870d0c4e0134752873723fa23d414988ed012a12e46ef882b2306183c70682b91e3a1bf43928f28812b480c01d8079199e183462d849f0aae46c2026c60d00760034767870d23d646d447b87370966333c63491a10ca23b143928eb8801b480c01d8ecf0c1a1e843cf820d012a048478c8f61006a12d43158def009a08b47ba86670c4619247bc800d1d6a01740e38edd04f608a403f8811236a4a7c3c38e41067a3bf20e3c6550e262422006c121041a1e7c3d0822d1eea199c31186491ef200ec78c803524063d84767860d040e01dc73e800d05263b7470d871300b201fc4088813236a21e41a1929f05b61de47a68e41084e000484881c70ce908b609092031ec23b3c1ec83cf0dae1c1c1168eb5040e09f439782c701fa2a6213ec121045a3ad410386d7056108b60908ecf012a3c6425a8def24063d84315803b006a333c306805d217a1f2c70d91831db9048604a920300763b3c667860d0f3e0834150864504fa3a2c79586af1e86199c11684b51bd637cc6eb8dd30c560482116c20d0c8a480c8928f14812b333c1ec83cf041a08b478c8ad70c8a09f436b8f431d9a0b0c04a8ea4845b480c01d8ccf0c1a1e7c1068035045a3d84322827d1d163cac3578f431db2193c3338eb11eca0d1614d90b8845b00ec01a807924063b3c116849f199e18343ce862b241a229c8da88ed11ee31b41a28e8b1b921bfc6e0434580760d1475a865500ba4b941a987610eee00021a2c20d1e8619248bf422d999e183462d416d8966316a01dd2031d9e333c01d822d068a36cc6d182a11d1637246c386ff0ca205b26e4cecf199e1e843cf820d0542191474586230dfe193c333816d1be52b5e3d0879f041a3c6478e86451207199c31143459206333c3cf820d068a2b5c3c2877f1ef23e347458f2b0cd61aba56bc7a10b4e0f6c2ce8595041a3d347a986450ef23adc7ab49038c1a42c2116c03b1d9e333c3d083d90f3e0f3c1068f611e2a0a84322827d1bd63d0c3118ed9096a3ac43338f650586025614d8c24807718343d0879f0b2a168c1068095120600ec7b286670c46192485885268077183401d8f1d216208343cf87a10cce188c32490a48077011c1e783d500764cac47c822c958339f4158c2b11e9523e60358493215e026c95c81c9070908b6106803b21663d0a01dcecf09661c3434d8ccf0c1a1e843cf820d007608b433386230c9223e475e8ac10f0a3ab2560c06b0b2a168c249935f0a5d279e0e4809a91f31954259870d0c4e19e480088f880773b3c259870d199e18344f38ac11ea200ec7a88ecf199e16742ca85f90be22b5a01dc10b1be600ec2f884f69583124c62d49e7841a1e7c3d086670c46192430690b12409240e04a87a10f3e08346d78db70cce188c324880f9b761ff63bc87851b7e47346d540959d9e1c0c04a8daf1b4619443fe8d9b101e05b46c3480f8dae333c8c18f4a8ffb3b3c04a8da309661c0c36b869b199e0b34116c72f18d1025676787030dae1a6c667860d041a011c407822d059a1cbc04a84b318d10256166862700d61c0c36b83d9078e0f3c2ca86a9012a0b1c7068207209a3a9204ac105014e498404a802b02824562354c2cd0d360f641e3828d1bbe12e41348cba845b3b3c36b8ccf0c1a08b4307864912061aa403585a71bda11bc08487fc8d5308b432485a30b2a1aa2481c7030dae1a6c2ca85a31d9a1cbc2598d4f0d53124c293422d901e011c76787030dae1a6c667860d0f421e7c1068623045a1aa413d8ecd0e5e12cc2318d4e8d5308348928047045a097c2ce820d0b2a1e842d383db1d6e189c0358ecf09661aa448191e32046208c6fd803f0efe3fd46e4849326bd203e0238ecf0e061a2c34d860d1e2a18bc259880f1db22b04116882b04be279c6f54ac18d363b3c3818f150966203c76c806b008e0f641ea85a3041a19249028493158237b4015810b22a5203e36b8ccf0c1a16542d182cd0e5e353c24990990c1a333c6a782cd0dae0f3c1068f43101e3ac4343829b19cd47f602e80a0a173017485c517f9ef21de48e68000a24b47f48bf4ecfa4063cc490992031e621e842d383db0b3a165410686491d6e3b3c8924f2b8f421e6c79552139e7a457e3bc87851e82473479649e793ce457a745c7a10f363a2a13ec7a10f36191413e86d2a41f47f4792515f8076457a887c785221d48162ca85a30a4d443e3c58f04988739741c08c42a14f1e7c3ce866d06ea1dba6d0c3832445311e7588759079e0f5477c838306b2311a159c7a10f3a0acc6d050a180a242827fac779068a3d4a66bc7791f1d0d161a28db0999f169c2ca84d10542) (ReplayFast.packedGroup 6 0x14ba2d4c2691b9d0d860068ed11ce63b8476e8ecd1dca3ba410480410d1612cc22186571e5108fe09f86850e423d2a105c13f1fae19842ca85a3216247341ea83cf0efa0e2c330800d07b20f1c97c92af05f24ac434185a90512189410583611d2239bc7468e991c9639ec74a829b0cb21a2c0318443047d0d862ca85a7099e0f541e7838b0f3a0d847548ec11d6a3a9413384b3197a1d8464c43619822307c031836100023e2c13391a8983f399466b8e609823307c608829b1b85082e0068e9f1da23b747398ee11dd23b34772820b0cb21a2c259804108863ca639c935b1129370e0068e9104ce3dd266bc29b04ce303209fcf8f1eba370c66b813f1ee1335e7c78f5d1b8642ac7c9851919ad370e13b8f291b863dc423a8f44a17b0a6c1794dc39e5242f46e184771e8942f63308f8f1eba16542d1806b21674d7c97b4f8fa1663ca47c784731e893e3e8558f930efe3dc433087a10f3e3e3c4e586229f1f18ec3bd8f8ea16742ac7c992f90efe3dc2855d0ab1ee2473433585950b4642c697c92b10a4d42ae8e68f5d04ee11fc7a250a58c1e1db26d0c3cf07aa1d646d0476988ee09da2a5c5dd0df648042a5867d0ed21dac080846e899317040eb879d01ae42945b141ef83de14a4295804f0c8e132422f50a5894a1794124c24923b5005600a82889bcf107c6f34b9d87e202ec8cd42f384ca0bca303cb9d0c0e07dc5d150a38f361e743f740d38192034a816c0cf2059426e84d8b0507322c0284dc39b073a30ca84ccb05044f07dc57140378c8a089a00ac015006d424600d92a2805b2f6c0168bf4973b07e40ff8b9ca10307e40fe8ae4a0f3094c17082c6a0cb0fc40f1500f8836403a391c5d10e45413620e82df0d0d402680490d3054a440281cc0d5050d408e41591ee907b1f7441e500f8742413a17bc2f7013d3dce20b8f72a00322fc2ad83369feb03f416242e7883a0b9c21b4fe387ee1a527f0c00d000a099c7684e5f87b2397a3c3c7870d953f668cc92429f531fac5594f8d8fd6453a7c3c4b51fc53dde1d288429eaf0e9c3704f2b845e0a2277fc62b00821542771d27b08953b3e1f78ec59dc6337275bc7dd23793a2e2588e7d8a3a4b7273ac3f52071397e00682889c83024c08a4e1b8fda3fa23c0c2df0f0137b61fb84369baf3bfc5004dc98fb2100c35f8e749b831d248914c2b8236463c61547b788061afc3db4ccf81ae1d3a634c7dd0151316e13281e28e9b0934168874c988f0bc49a44c2b8d9e49325b1c5cb24a12b5e3af8ac1a32e0d7a484c3f3074e354c04f83c905d6379247dc3e5214523ae04981d491c30c141d0882d88360e02415d00f0be51ff62de920a8f970b7c8d3478781c21b323c0c41d2471114e25784528dc30bc404f467b8c62419233ac6e90edd197613381aa8c970fd48eb42238082088a324c2e50bd518a6166871a8c2f0fcc21e460d808623aa2a1c68d0d220b1a288c60f0c2e1b3a27bc06906e1020602d8080893318b433c408180660674040437d87ee49d21a2c3ef0d4616c43d5433f8c821ebc944433d8e5e05d465842db81260b6c96a833e85b70b6c049833d039e22a419fd32b1c5e127219ec56f09390bb62728bda85b7042c04981c300d206dc10791d101562d8c0a8849d10c247ec103932b06fa1dac919827d057338d4370427d813e10dc1fc87ec84f71a3472f86ca845b31dc33b8c5e80ab16fc7ec403b8cd64b22006c05500763cb4006909b02ca09ec779833f1e7a1e143bd822c84f71e0c3c5822d9e82197c79840958f0e443c7a9405580aa00340b283c707aa3d3a02ac03b00aa480c798405580aa00ec0068f4102ca0cfc3bc8f3c80ab0034335909a807700340b2829d00aa0f1c1ea803b012a126428c851b23ca30ac1a581c90136027403280d902250256006909b0cd60252090cf4d0f163bf204ac121012a41e409088e1012b00ec006864b0b2a168c21f8094824300ec0068449091e3ea201dc03b001a09f40909203233e014c7b04121845a003413d8c2b0916048213dc20d001a192c7a1822d2376003484d8667239e059413e820d0c9616742ca87a10b4e0f6c75b822d067e00ec327829d04be1124306805d04f601fc95d88fb1eee19e43148f8702623b9213ec00d02ca08b419f8dbb24061ff46d7422d801a426c32587a10b4e0f6c2ce83cf0b2a0f54106827d045a367c7a18eb70cce365c1c18dbf06b24692116c00d213619bc13e800d233e09f401d82b9054219c4006909b0c9e0a7412f864b0c1a1e842d383db0b3a16541068eb70cce473c11682db1d923c041a28ea085b7420402e87811dd204c47c542b9801a0a7412f909b1dba3bf475a866722de01740988f7484fb00ec006864b0f42169c1ed859d0b2a08340298efd24063adc8b98f6084f719c4006864b006208b415080011c821e048508efc845b0034325802f22f2428413d404d8b3a1654855403b8d36003484d829d0b3a165401d804d045a30ac176867b0cce42ac396427b9bd637ec3c08dda845b003484d92030cce1cba026c03b001a426c090822d0e0609ec333804c84f7197432f8f8b1ea21e0c780422d80760034090822d0c96083490187a10b4e0f6c2ce85951e863adc6238f6c845b1c34116860d18c108b6006846321350486006864b00aa16542d18542812b4284295404d8e1a1c0c7b2403b801a)) (q (ReplayFast.packedGroup 6 0x20c01780b701e2362c16683d9079e0b0409a8d9681e33d2c3d0879f2422191c40740b78e260b342418cb11546148c397407f816e00bc0068e891e623d846d787110c6200cc910885310ae21e444b92bb05ba0b64213807f095e13cc2f3877480ff013c1668083078e117c30a807f1c2e01c4053844101d501fe0068e890066016414c807f1d62120424e8f490ad61dd205bc02f059a020c2d3859509a604f405b8f311ec237ac38884b919762a94480872e816f00bc09e85950b4e134c1668083001a02dc0788db31b0e12e460a40f18e260b3424180f0827b003409e85a91d1904f613382651bdd03c619e8901154502de166800d000a369c6f1888d014b213c47680a51d52083c7a186470c11029602e8282805f0b34041800d0f421e7c3cd864312321b3436986ff0e3e1ab4052802f000a378c79c90bd1d5100be16683d9079e0b0c017800d1b2e39bc75c857f1ba500be0068655016e03c46c98e911b9e120c14d802f217103c6316826505b6361a05bcc13181a120c14d8db6814b00347448daf1bd63d9475882652481020e00683d9078e0a1c48c8e5e803301bc006879f0416020c7448f311e2a006412f80a51b5e11dc09e805700b2016c02e8e171cba3ac42708373041e19bc8ec8f650d5e03f43858ace814b0f6416683c7001a0a1c12f8e890c6e010417c8eb12442213c42b88ed23c602940e481c31e9238f42398952814b010c0358097020a385c13b868108e6196c7a491cd1ed9006603780831e2a3cc40068e8904160b3409f85a7078e16543cd879d04ee11dc2398daf1e92072405280b71e9600640828deb09a2498c13284b5174207d458e40b78e3e3a5a052c3d9079e4b9c163933f0e3e081410e408384160b3409f800d010600147868637016e3ce405282cd001a001405b8f3901e23c34838847d1b4e01ac0e482f3111a378c0218097020a3d2a179c00d000a18dc02087a10f36215c8f1915f1e7a190422986d281e31c2400680051e1a010416683d9078e097c14388db10a6478443c88f725e611f46d382f91d520a6c16c40b79e1a003400287a10f361e7438f82f31b4e11f405b825f0da23a5c6fe84af05263cf431988a711da03c425d40b788fa1c7c006800500821e843cd879d016e236c257884f04f61b2c47682930c8203c4304cf3d09771de432e42f3843a0f3c179820509c24cfa10ec00d07b2169c1e385950f361344304420580d60f642ce83cf07aa168c02182f3040a0b04337849d11524bb497488f90aa9081602183d50b4604140538dff012d020e09f820b043e020a052c0a525e5020e389800d1cf618b404182651bbe0814752821d1b460b6e2418033038d08760218ea500d602640828e0d212a109c851871f1e9508160068e7b010609946ef81891b46010c03482db2619062624182768107003473d87130312368c241803311b6214c42b8879112e4aec16e8083040a13d20c4c3d9059a0f1c006821d050e010c0c48f1d05f23a940358099020a33ec70642f980860f542d1820f09ee01a498688fd025a45520c4c3d9059a0f1c00682870086168c38f82f3031219a441a84f700d24c3406392ca85e71e843ce86670df9062616683d9079e062210ec713043a368c609907103920bcc38f8c1885e701ac16683d9079e0bcc3378245252a0272179cf1d001a39ec16683d9079e3a94161829b19f62a7c1798e0d020a377a10ec00d1cf6120c0198cb111b61c7c8f08f1d11ee194424c420b859a01bc09f800d07b20f1c144820b1cf63c641338c13043a183c78a800d1e323c3438985950b4e133c1ec82cd078e0a2424190711b463d7c72981f11c1a1384959872f0d51087678a800d1cf63c6413386311e1a1c4c166879f0f361e7425d848320e20be46d18f2100d61d5c189821d10a621e416e84270eea1fbc2b591810e5d12ee0068e7b1e32099c1ec82cd078e0a2460942f9a0e247343bc8f24841716542d384cf00de003410582f90c9a12ec32792130c9e1c3c166800d0f421e7c25984751a9e08fc518872f1d2a188c33287791d31193e00683d9059a0f1c14487a10f3e3a24798826709661c4465d89eb12061cba25dc5950b4e133c00683d9059a0f1c14487a10f3e193c31184bb1d123cc413384b313d512ee10786530caa196475484b314610be6037820b0b2a169c267800d07b20b341e3828909760be432986550cb219742598cad04ce3a648538e6e8cbb3d048538ea88cb311d483891cd1e8112ee3a2800d07b20b341e3828900de0e343ce8e891e62099c2598711195a32ec65e84730e5e1e5436b891d06c3458466e42f98b2a169c267800d07b20b341e3828905f211d4838847d1b4e01ac0e483610976378c317c04301350d861668fe118290be6387862f001a08fc00284b31dc50b6e16d809a847f1c3c317804104ce2132105c00d1e6a3a347b087130c6e11d410586530caa00048538eb484174684052c0a511ed01be09f800d0f420f643cf83c70416083c33190a70c461a1417c92b10c4a18f4390872b051208fc7b7836104ee00340378e7b1e32099c2d3859d24662a22037c5950b4e133c3cf87a1041e188c31290a700de3cd479e8f410e723ce400680050412110c34586570ff6213c32e406f88ee11cc0378f4d11de36ca037c06f001a169c2ce84b30cb2364c1339233154919662ca85a306e2) (q (ReplayFast.packedGroup 6 0x37f4052cf4d10463cb2047c3d5001a1e7c1e3879b0f16023c1a392851b61023e292808f1de102860068e770f163a1204bc00722f60112042cef506463d4a041cdbf1b3e0f3c1ea80851b2d0116022813f255e0114003813f001a0f642d3879f078e16543cd8097016e388c050915d0e4e0a2404180bf014a01fc28d84cf0182001477983231e79030606080c308ee3bc41918f2081871e6c6318c130e92099c7bc40c1801a39ec746847702d9029600683d9078e0a2461a8c0f014a11dc060826725f239ea060d2f91e31020e0418d9b1da230d423b92f91d9902fe0068d9f1b2603c40608dba8143001c2d1879b0f3e02dc71185951dbe028205bc3c707aa3c6c050ce550c361a0a04bc045027e001c1e783c7086e1e6c3ce87f110c20db2041c00d1d9239cc1918ee480ff003403f8e771d2a0c94714407f9c8a0c8c1948e30809b18e4026406f8cc63602026c7270d990116003806f04ee01fc0068e891df23b641e383cf07aa0114026832306423da471e902b0a4a397478a8083086e3ac41c0888e808b01ac0068ef91db20f1c1e783d506920d1c022902b0a4a026c72e8f152322020c7588d8d111d01363cf83cf0f3a0f540268f15010602fc7588ef9079e0f547b68085870609e2041c3cf07aa127479884731e92151c8fb407f801a3a2477c83c707aa36bc03f83491ed20c8c61a80a1009b3b640068e890106303c1338265009901fe6d78ef91db23cc40988a9100fe025c758407f9396169c2ce8f43040e19049198f610e223182037c00d1d12001c77c806f1b5e00cc03f8eb100ba02dc0618f6d010a21748f082fd1ed23cc4098c48108ee3d2428c8f1481871e7c1e7879d07aa02fe008866b07021dba05bc00700de01fc7588ef9012f0f3c1ea8da11eda0044621407f84ee36bc03f8097014347fc78a4097841e3d0c77c8e5d033a016c0068e890066191c7b4807b05f901fe77c8011093a151c8f38f6c80df001c037802f1df201fc0088f6d0f061a747a4407f879e0f54008838280df01bc0068e89000e3be41e383cf07aa397403f831306920d1c29280451e2a4c3c31b804107023ac40318221109e23b40428db91ed901fe72e806f001a3a240038ef900fe0c8471e804500d6025c08481f11c2d01fe0378007005e397477c83cf07aa0e04758835703322cda017d2db005d01be0038f31001a3a2477c83c70b3a0f3c2ca83d500de06dc0df83471c7a45647a485f9064217c45e281df002237ac7b68e051d620e0c1ac8cfc80df04fc0038f31001a3a2477c85a7078e16541ea806f0e521c947b08f4b014201140248043068e38f48ac8f15099e37ac19081df09662f02037c59d04ee39740038f31001a3a2477c83c70b2a0f540378f1500fe3d242fc81cf0be214941a48f69064607c470b8109156901fe003827700de3cc40068e891df20f1c2ca83d5038a0d1c71e9159064201fa050c109143101fe2ab8e5d00f23be41e7879b0f3a0f5485784891eda0e1445988b506b645844988d0319fe34045dd8cdd0e06135a037ce5d1e6200347448ef9078e0f3c1ea84731e9242bc0e28f6d070a0d1c71e835b064207c470b8109155d01366f589191ec100f68408f031745006615280610141001e13b813f00de001c00c807f001a0f1c1ea804d1db23a247988eb1086a02dc0618daf239a11dc0198f6d1e2a00f428c8e5d0382146c92a40b7886a3cc42d3859d0b2a1e6c3ce8f4908e6120478a8daf00d601242fc80be809b001c037813f016e0134768847f1da9013621a804c816f01fc05b80c30262146409ec13d090611d46d1413d9c22369a098c80f0906484a05bced108ea02da061c5a70b3a4a9c27140bf8fe602641b88729021604f203fc07f1db23b4413b847f08ea3b5405bcecd239a146491e407f886a1c948514039a366120c2428f2c8033001c037813f003200e439282b280733b64768803904ee11d424180771d9a366c02489e680733b543bf90a71dd10066037800704ee00640178ed91da211d47664019803200be158820680330f3c1ea8ed91da2120c23f866f1b363b547a5804911f2238a003c06f027e1e843cf859d079e16543cd85a3059a0064041802f009202dc3218919213e1b3425786ff0e3e09dc003806909ee026c0e485f90a561d5c8c88774800f169c2ce85950b46001c6f58de308fe08ec8e685191bf61de46fb4007801a0814003800500fe3a22003c03904ca030c758829b02620b6400380bf10ed030e1328039111a214c8df90bd0416146c06181df1c5908167b28f3908fe3d448e68dcc827b134c09a40b784ee00bc035813f00de006405b802e826b16542d192c0816f02dc02482cd01061e7c1e3859d0b2a1e742d188fd013607242fc813d040a082c09a8f4b2302155449e86950ee9082e754847f1d5908162ce85a31152155424e413d8b2a16742fc8f311ec23d2413385f1182d04d616683d9079e138439782c3206204d48e7870f1e6904d62d3859509a604f465d8c8b05363dd479c84b91be502de00680051d1209dc03fc47f1d0a473428c8e990ef23a52017c01900de04fc006802f00fe03c405b8e8904ce3d82078c00d1b26099c6d940b7859a04fc0378019005e01fc0c480a59fc23cd203fc2cd001a01fc05b80051b4e00cc05288da816f01fc1668083005e1c4c05b84e10e5e306205bc07f059a) (ReplayFast.packedGroup 6 0x82e026841b041625042ec804d080e2432105ca1f0fd24542101c9410bb2082c10181f923de32bc4d3420393e2080c50d420b910a25041058eb323de2652105ca1b03fa261a102c24d245d080e12681c787ce2d720dbc507260906b665789a281e709345ae404d81e606b430a86210f361d5c4e083c7087a1e740db87ed0dfe01343cd8134809b000c238879b0c3e083c1068e951d7a3b9413282671bee3de4785804d095e13347b48f210caa3bfa0dbc0f3000616742ca86d4835b03cc1e38437036e186c30a867f01e60e840d641b781e606dc2f5879d13b60f1c30d8621042608343b789c70ec206b47b68349068e147485d41ad938e18843ce861b0ede276c3b083a712fa3e4c3f58517035a274a0dbc0f3078e10f4001859d0f361e7494987ec81e703cc108821307f20f74004869b09aa06c609c81ab8262267a079c0f3035606c41f981350c2a188410687571382441413390ce836310f40d5c0f30422084c0d583dd03ae267c4ec89c103f21a8c4e987eb13ad06ae21883f7133e27644e086a313ae4064098c1f913a503ce004918d07be0fcc1fb8131086203cc0d5413187ee0fcc1ef81b1138a267c098809f074a27644e385b90f5a24bc44181f90132274c94e89ce83630fdc35c41ad8406267a0d5c09f0c3e185410782110c4227144ec87570e92435486f91190d9a1c7c161911f0536270a079c61f0c36185410786210426267c4e289d91382135c49c880b03560e6c1c886cd12fa271c3f080f3264e0e0a0d5c9d90b72271430a8621041a1d243ab90fb21920c8462d41a79816067651389b482db05b40d381af03623e520b6c16d1f5e06947cb416d835a068c81a413f926e24ec435880d1c1e0ee4215413d8b7a43f2079c20f042620b2071c01d004e038c0798e1c8273075c3cd8405231903c60eb80f0826b2714098c74913b1048620484ee81e3106c1fb918c81871aac06187d50b1e166c8db83c30d31030e1df83cb236e164c34c40c190aa1f4205fc6eb0fad02de3aa903e814b1b243f6409982e60e443b1841122e9024604c8d2b012207fc68f40a1859e48aa04cd2d3169202440fd8d1e812332bc04840978df6131a048cb49012207f46954091957602443f18d3108321fa469791ad169e349464e9243125e45845df88611a5102466578b4903fa0242030c0610fa502469548d2a806f094c83c82e10582462c01b8286811f177c3f1841f0fa5022e34d8a7e810b177c2df87d300c21f52041c7490732320a040c5c1196501fe048808b005501b6053804b00d9018633291b70d1a4042022c68d120501062de85fc807705dc0bd80d280330ba416240078fca3a2c5e64003800e0114001801904ee00341e383cf0f3a0f5401d80110a8e0e0c34e813d0a360d1c28c807f1862020c61f8c3909061d947a0403b879e0f541c08777007614640208f4108ea3c92020c04108ea4312020c519150100ee1e783d507021ddc7834019800e006400140398eb60124464401987aa0f3c3378f5f23ed000e02280070f42000c1078019217600ec8bd402f9f9e0e148e340198032000c1078045000e003401c8e851dea3c447a180411022230c85d80111cb202046d5802f1daa3cb438984f122f612cc3208f4c8083003474280410c5a46d48f08221010a19040524039808a001c00680390f1639da01cc00300320114003813f0072083c7a1878b0c4a3bc40208061011e1ca43928efd1de63c0425986510aa1023e02080610c4a1e6c6ae82b31e0219443c291a10aa23c1447b864123c23bf435381aa80c31bfc1598f010e021e1477e86411e0900e60018019008a001c01c8ec90b4e16741038ef30e2631849198a9080731e2c0224019800e011400180190e8a45ea00cc20f00323bd478284791e86191c77840198f163d4c838820f0f421e7c32386230cda42ea001c045011e00e40018045000e0034047879d0f3604fc1e383cf07aa42ec8bd8061003244fa04ad19906bd01862928347250d006637f800d00321e2c6d58ed51d0a3ab43168033038e3cb200cd0bb001a3bd473b8ec91b3e3a84778862d23fa195402e8139047e0a4c780860b0241000e0228007001a023c09f8061012e1bfc39487250242189c04a8ef51cee367c7508ef31e02443c00c805d0e6e128c2928e0911ee376c77891b523c2041c0258002812b04842d38595012a1e2c2928f2d1e22133c0b64097827e1e6c3ce87ed0b3a16542fc4061800e003405b40198caa126447a88ed0c5a018400c92e51e020d641ab8f8b00223992047c08f027e025c3948007008a09dc1ec85a70b2a41c402480a100d6026404d8109021602c4269845f0c2a4742050c0490b4e165409a84d3021627fc04e4097800e011413b80bf20560f3c1e38437012e028406184290f163b52050c00d07aa0f1c1a383cf0b2a1e6c2d18c4118660e0c050807e812f0f1c00683d5000e0d1c1e78437008a030404b8c3281830e4c06140bf879e0f1c21b83d5070202fc06080c39dea11fc77940c184160d5c72c847f1cad02fe2ce8595188207fc2fc8c44816f0f1c1ea8347186a025e05b807e811f0114003800d078e16543cd83d50b46025c047902b068e028485d40b78f3e16543cd85a30eae191c29440a1a50e14a2047c0a10f421e6c0478ef51d5a39648be885d236a47849048e390a4a3c4402081ab04be)))) (q (q (ReplayFast.packedGroup 6 0x38c06a895481c7002c108820d2676009a011c2b1076e403409f401d849a0aaa005c01d0016008c95480b5939207fc4e9402382060076005816912aa0b3417282eb016a275c4e089d913860fbc126801d139a209c497893722c221ac67088f113b602ec22f899e803b41248d681aa801705a400e80b50016255401180d701c5008e30d8139079a0074005879b094a008c90380bd08dd04e600e800b0272038e0d3817101c500760b489550306077c00e8103094e1fba0efc183001605a44aa861f0c2a1b3408181bb81ae337a0c1c00b02d22554166861f0c2a0b941758433085e46b44eb89c113b2270c3668499133e1a8c1f7824d1072135c0599290801705a44aa84c703060b941758433016a275c4e689c113b206ec4e183ef104e002c49781df22c233844ed418382d225540c181030fde1e74107801d0945083e4aa816903061fbc107816905e9060e0c1895502d212e417a820f81fa083a0c1c169098e060c1ac87f51cfa49b20c1c1690fea16fc0c144b98f3612e44aa44c792aa187c30a86cb0d9e1e6c17584b9803a128c08141bb93ae273435289c0830706ec905416992aa060c25c872502760bc44e4861b004607fc0fd89d312fa3a0486d81688973255417884b91391060e4aa82f1099a060c25cc10303fe4aa44e94183899a255408382f105de0ba416687291382060c26389d9020612e40ff81fb139a274c4be86a7262a13bc4e244cd92aa0bc44e444c7a43e468c0d344bb87de490c3539092897318d441c85cb034d083e1078211084a365225ac7492231129e3ce84a383ae10048c644998b2a165c8c644898dd22b6223ecffd1ef5117e0eb83f703bd0ede1cc83e509de485c1db907288a715f49054441873223ea171c29d05c510c63af8bbf0ac23b1a1ecc30b21d10f562ee9046879f13fc82343b98d4e2072014d2dd00521474287438f8b621d2449088be86b70e6c3a4881b05610d662028f3e86af07648aa83d682cb05942554355825e078a1a4d099067b07d40fd8b8a806f108412982c104821e6c201803722aa0764721403788061e6c210825307ae0c3401b43358baa3d9a16cc42105b10cce1428ab8816f15bc05b43298b6e2e72109c2ef0425030e3ec80c2864b1c7476b40bf884a02fa191c5c90d850c8631d928885fb17647b5426587960992048c09117a90be635a84a6801b003473942f387ce3a6a131c26b04c509863cb8260854f0edc15342db876e392216ccdf11bb10ad62128d8e85670ff479942b187ce33e20f4c2d503d10a3e30d8afe82df18e40b74283801a0cd213cc411071d09961ec88e8847f02f40ed81d908d6034c015845d244908ee20d81a88473178c030c3f9083e1f74030883c844316c454d85b110b216cc5cb91ad03fe315a0c1c40b184102163ed80848263088420181830261088620182208427036458d41bb8af2038a098c211042604c40dd41df8422084c3ce841f07b906ee3cd8e928363100481c41ad8c3e1854108820d050e08e47974131816a27241df80b5020607ec0f5897c81c706b407140f18afa17fa071c355135502d607187e9016a06c42178027231e06aa071c3f9016a1e6c30f86150422084c07180f107ba10f42cb859f05d63584367899f008204c2078c0f1016a41dc30f861b083e1bf420d862113b6270c4e386db04c903c61fc80e31372187c30d86150c4207e48a7893281c702d430f8615185502d605a896301e207dc4a740b581e2253c05a81f912dd02d607887e901c60fe44a7879b0c3608443108213016a25d40fa894b218225843b787611f220f7420e8e870376256a05acd0b016906ee14989730c3e186c3df86db0dfa3f9c81081df03ea07c481e85ff129606ec83440f192e61e6c30f861b0c4204e411d80f1083e10744b0897512b61bf436d823f12de1fa4132c76f203908fe8ad81fd129508ee4b1840503f607ac4a542218d7e3cba0cec5712415007621783bf0422083400e828f01aa040a00ec2810442187c30d82b5085e008c09d823b021e302c00e809308de436c0ce401d803a008c06f809b09263a02110c42f077e041c108820d051e08ec081c221020626aa11dc61f0c2a463c07086ca844307dc4e4421d94d63372105c5792505080e2738276835b07dc08141839e4e3cba0b8c5790ff905a62be846e8207040c0fd89788207432c0ff89b481e70a9414f90d0809b0f841f189e080531f6c2584027809a107c4ed8621009a107c20d861b0ede03cc013841d080e083c011802902060e9c0c181710bb2270c4be876102d2415414c829b1aa905c64be876102d24162081c20d009a0efc0138213068e05740ab86b881e7013420d89c6804f013420d89c7009a107c4ed8027009a10744e189c1138a17641f780f2804f013420f89db035a013420d89610c42013420f841b0c361dbc2ec81ad04061074011802702061e642038427041e25744ab876107220c047558941110a2f9c3e3836506c61b5c0b88f172011080e026841d138506b6026841d1386080c3cc804d0836101c0d6821d17d2082a10ecbe9142506b610e8a0d03fa07e40d68982843b013420d8407138e1e641808eab1381082e4fb858d143d080e026841b1282080c5098a0723de2f9c5068f8d1421080e026841b080e187c30a82030416087450f898709aa07d44d38007235a1b3a10ec9410665) (ReplayFast.packedGroup 6 0x175c35384c5912622e426245398166111c22285cf0b461e5c0ff8893117214e22d1c1ff1459167e0bb817b04cd14e6221844513ca157c511432f81824c4c060832f096332bc0ff8964865f008c4b840c1865e25ec01189970a7216c44cd80c10946168c4ce40c18046265c29c85af132216c44cd84050646493425880ed0d621d2c4c280e3094626742cf87630181167e0118997088e1bbc469888b013203064c48667018114e601189970b9e111c29c87590dde169c4cd8445088e167c46645a789ee267401189970b9a1794030859a8b3f1e5c41745398046265c29c899b09ee26742cf85a38fba166a2cfc023132e4cf420f859b83fe263229cc59b13121e5c01189970b9e111c2cf81730a71166e3cb8023132e173c22384450b36058c0ff8891131a24e480788bf1309167e2238445119d166e01189970b9e0802197c1fd065d157e35384c4899b1714030432f804626dc2af8a5303f6175c0b584cd145223344b885c7258a04bc8d580b307ee107c0118517141e3b9c08d89f3147a166c52887dd0c0612c48db843d071a1d1434d82cd065d166e3cb859a8b2704d4432455f8baa1e640b584a304010f3617891c48047008c83d83cd1442218451285a3131a157c2cf89ad0b2628bc28b8029141228b42d383b51455169e1cd874907d619dc1ad879513ca247c0708931104e288a2d1c023079a164c51785df0415167e01183cd0b7607d485f898c879b164c1e68967137e16ec905857903ea2672253c447094d0f362c9859f20f632bc28b92a90fd21f8c1e68a57133a28dc50b855d073619dc3a485d7099a249c3ca459f8b82164c43092d11495164e43089d120f6164c13b459d92860d7a2cdc5b5040105c62ee81708b2f19dc3c645938aba128c27b454b8aba09da27bc799088e11142ea875f11b913066578990897b110c22285b5097a490a1e6c7eb0fc629520b8c5bf0fd217ea011c1710045080622385928047008c2d484c1079a290a0b8c4f702e2008c3fe85570a9608042d185570af2169a2a5c9bf0b3626ca27bc56b0ff90f36206859710c228e20b8d2d30b52008c0fd899d081a21842cb8992804713040b883cd004600a45204023879a05c4260854b02e213042cf89ed079a145c505874907ca13dc2ce86a30045167e1e6817109822d3c4b5459d879a05c426082d512d62d3c4f6454b876a28fa27bc3cd02e213041ce839913224c5450543cd82e213042ce417182e2155c3fe417182e2152c3fe41718ffa05c41e6839d0732145c2bc898482e305c427b454b8af24b7c30444878fb603b21e6c3e5081603842d4859f0cee16f42ef84870e92152c3c98759079a228440485f905aa1a8c38b86d70fae0efc08d915902ba257a2fcc51713c50f3620580e1079a07ec4f190431301152e070859f20f624a440681e5079a152c4ef448787ca19dc2218795123e24944948931116e203491484870e2210aa2cfd2a10b7a177c2fc85790c1514a6252859909fa076c0ec846b02d200ac22e85288b2f15742cb44c18b76482c260859f0af207ec4ce44c1898216ec9a944a7894e248a260c4c10c2a26ec2bc8201133118561da85790982182e0fd89988b3f15ac2ab857903f6169a27bc1f703f625ea260c4c10bb213dc2cf85bf03f6482c2ab85790ad6169e2cd899289ef111c22284f68b3f167c0fb89bc8b3f13043df86ff084e16563f792a88983169c2ca84c10b3e18260fd899a8b3f16a426085a70b2a167c33b840b262a28541cc91d513f21a9416a83cd12b21c6a260c59f0052167c26086a50c1113062d3859f0886182c48888af0981182e2d4859f06d60b54304c977169e27ea2d4d07b04ed130676184c08b2b110c22285948b4f41ec10145a38af226722cfc1f70c0207ec2bc897a8b3b07dc4d8459587ca16d42ca459b881a165e223875f177e175441245958d4212f44134593894e233429c457f926e22ec26245718aee17ea005c2e1001515464c6915b135914d62e085f889ff177c94944f78b6a1a8462644f381260732278c093021d135623089b289a71a8426b44cf8aee482a251c4a3235e250c7bd44cd888e05ac29c44c78bca2fba25cc7451db50d3e53f8755069d129e2228447105d128e2c185810ebe14da1cac393072a0e4459c449980e224aa22fc5bf0f7911660a0826685db0bb413b43cd87c63e021dbc5b120de47ba1dac5c126a50d5e202845886731ba417786bf0e610ace2009262855710941708686806f243c4889161126236f2005c00b006d09d6005835680c3002c0304239801608e211fc00b047d01b6005806c8183002c060407f801601fa01dc00b007501160058044810b002c0424039801600e2133c00b2059034e00580d28423002c19c420f80160aca106c00b13b9077e0058e82835b002c37941ab80161bc207fc00b01fd069e00586ba8307002c35741698016474209fc00b076904e60058274826b002c8e9413180164552081c00b0e75038e00586228057002c01540b5882e45aa026c7f721fd009e06b81168017002c30d86150422188410680b5004e272408181fb081617044be8955262a06c44e2804d13820e648ad89d90eae04d40f489d726a6436c4ed89cf0eda3dec112875f128243344988267242d009e4aa80b50016009c09883f5042208340d881ad0a6a1fac8a8897c816b002c05a81ab004e)) (q (ReplayFast.packedGroup 6 0x16bc5b5460d851a1914143460b88c2000a242c48508f23eda05bc5c5016d16862c885a08c1316c42d98be28bf3136408c4051851a05d4028925c872b10048ac4249894a0922159c2b3072a0e741cc8b3685670e545a2839b19ed086610c82b28bd31b7c53e89fc8b4f1b1c35a80e28b47157c1ac459982fa166210cc0cb0431049e093923e8b3b0b7c7bb85288b371b5c3ac8de68b3305e4015451f83fa29b2260d1ef0ec20e447fd41279e2632bc20081eb0de9009601281270a3d086606d802a842f085c10c84c08abf1b1435980e28a5b157c296457f9aee1d84694452984a614a22b2c61310f9157e3718e1e8aa310043a04539918a4a3c47845298df60ad482644c18982008a27bcced0ec2334a26ac6a10d4632da0a6c14d01b6412a186c79f06191316096802a8047008c44a44c18046200225fc6770f25129e3f19048888f3dfc0eb907b0006177425283510ff911163ef8a0088871834073927323e511063a4844086fb0254921432f883e3ada11cc7e3031508063f5837c8187108c3b581ee8047008c0fc84a681831b9c06140618ade170c2944023897e008c4db8061018229142b08997195e28a42238a51040228f42d3933523aa02cc11c4201804612fc4db8061018229142b08997262625c20f7c5e50401030601184bf136e171c1978a530f3a075c030855709fa178c2d5844302a227f436f864701821114944846103de0efc26c87d6888b008c25f89b722b6110e25f8023088a0182197c4bf004617642218997088e0cbc5284447897e008c22184c1132d110e0c78442888b265c2b384611465110e01184bf00c2265c2b38a330ac2118452240c1804612fc4db80610aae03044b8432f804612fc4db933512e202cc3cb8023097e26dc2218447088a035c06a8a3d0b4e0cba260d15b136d12fe25f80610ac6156c26a89ae897f12fc03084c10aca266c65785a28983456c03084bf098201842b1856508c2263a260c4c10aca156c8ad89928983156c52444bf80c212fc2b285170b621e5c2238445130a22fc451892e897f16c422284470f2e01842f490a9097e16c465781eb02a20f7c3d4874513fa07fc5118a2510b6156451044bf8be217a42d887970886111c222889311724ce425f44b18b8e0aca060c14f060e2b44133817d010e073205fc24d016901860608061017e129c26284f703fa1304258894c8983130429c8551130210048ab455189822d8c29c89910b6217443cc8447088a42a4921453996c616c42e88799088e11140ff8893125e07ac1ef840107ee1eac4f286a71445130626081510b3513062d885d10f32111c22291ad112624bc26092430aa21b7c29c45518a4a27f429ccee7130113de0ff81fd144a32bc4c944c589ee02fc25380610a7215442e887990886111c22291a3016607f44a691ad132216bc26288930fce22e44cc84e9097d13168d180b30886111c222924d0d3613122a8c4f7094e07f44cd4539894e07fc29c454f83ae16642358135895a04d229cc4f7094e07f44c644f789ee02fc2538061018214e40a885d10f32111c22292dd145a4b142d685cb148220bc47385f309ca118451a4539a2b6292227bc1ff094d08e611c8538897b02cc0f644a780462752251c279110e1672197c89313e622e42af42398d4e27ca05fc0610182008c05f832f14a2291452980230b9a08e451481fb22b6265a197c0c100c202fc19785a303fa32bc4cd432f865e018425185cd047232bc0fe899c894707fc0fe8550865f030403080bf1496292419781ff14490cbe03085cd0afd02fe05f8a4b094628944b68023148a0cbc8d68a4714721a8427484bd1dce27ba251c02303fe291205fc0bf0b621e5c22384450ba607fc4488939094607f445f84a70a2e2822253d1ad0982490c77385f8894707fc4b283f703fa07ac4a6432f883e1f841e642018fa61f5c37487f6817f075c0118a530f3a0cbc011897100460804514840b0bc6171c01185170a9e283c4f9874901060e640f488fb0eb2293c16780bf140508063ce81d704020cbe05e85a68403008c2f183f70f3a075c2e384fd0a2e07ac96285ab141e265c097874907362af41808a1d09b2308a0e0d243059e3b2a030c951004626dc03085b1137a1e6c2d789b1018208fc4d94061804626dc03085d10f32111c22284191122251c0fe87c312f61d6406089b320b638bc4d44061818226cc4df85e30c1226b403084cd137901864df80c11366178c30489ad00c2107c01189b70ba6111c22287971122224c49c81fd11ca22fc4bd89510be626942b78157074e354c47587e1135e13ac4dd4061804626dc2d685b100c226f2060c32f0946030427b89be81830cbc30589ad083e128c01189b70b9e030422384450382058c0b989a9074a180c4de8797094e224c3ac892f209e22fc4d241c1865e182c4d684a3004626dc2e780c104021e5c4de87dd0c063d6c0e08e6a8c170cbc304c02303fe26da251c023065e26dc25181ff1359128e011832f136e111c25186090ddd128e1978023136e16c44de83f90182234c44584a3137e107c3ee8d53096e269404c89a88c13008c4db85b1137a16b43af89bf0aff17940304539888611142bf8eba865f0cbc0608023195e456c8ea93350a72169c52085af14a1169e01185b10b6a28f229cc0b30046110c22384450a72294451e89f30f2e) (q (ReplayFast.packedGroup 6 0xa45938b150b82482c37285570eb2020c39b40298bba16d432c82d50051017e3d1879700be020420b808b16ae2c8c15b868107ca1a9c12684bb038224bc49b9247062a21ac59f931f2645022e2da87a30cda1b6c0458ecf1631022e36d87a30cda16d41f28ec48103017c2da808116ae2c8c15b840b0d4e110475d8b3f126e0ff4435897f099502063d1866d01022c645ad85df0052490a040c7a30cda17742da865900531fec49b401d96122c3400e8a6f02be075c2e0879b2346101446080ab0bba4b741a8920a803b2c3401487bf003a2d640fb859515f100765878b0d160a2bf40fb8ae30052007404085bf2416468c06292dd0ea610140eb879b01160e3432e8147051e1b8c1e8825b0271022e35282d507c6103421588a110120dac042c57704ed02062df80810c86057438e40818d4a0b541f1840d044a10ac597819d114100a658892df1625007600e8b6916a22c745b581f707c616fc57891a325ba02cc96f8b6d0bb206cc34d934306b1007600e815f14de468c01480b314ca17645368a5d0d4a0f8c0d9402982be00a4538401d810200745be8b59164a19b40fb83e30bb2047457c81b3263e2d0202fc05f0caa2d5a02fc2d305a22c6200ec01d161e1a9458c81f703ca028200ec0850b7e00745ab8b23059e0ecc02f401d99c225044a2886910e6202400e8b1903ee0b4c050836b15ca09dc04487ac803b0074077811301664c8c5824085810a022c0428393076716fc0c38b57056e468c3d680b32646219c8b08d8308d62dc21c9cb1903ee079628b8ae4830f17742ec875d09ce1f62042c2cd00bf16fc90585d9010a468c05980a100be15ac0c340a196462c6458b8ce107c20e640f2405f849a017c1d98271036621a45ab8b3f113a0e6405041878d4a2d5c59f8b7107c61d42042c2b7010a1a940c342b796ae07dc57b419d9012067435c4085810a061e58c81f715c902162ec808516ae2ce457683e7017606ca042c1f715ee0474574405f882e1e64126805f07c60f9c59c4081810a02040c392df16fa2d643688b25169619b4169840907c607dc1c990dd08562be415b83aa830f0b340408187090e2df45ac8b25169619b420483e303ee0e4c2158af9056f22741fe886924ee132a0c3c08105660eac96f8b7d0da2061c336911c810b2dfc5ad8b2717020b4c35283e303ee2bec8d180b324a621a4488836b0b51020604092df16fa2d64368866d05a643fc042818796b22df416987db168102060408085884602145ac81f70a2e2be2042c3ff01090206211808116722d0404281f7080a2ba2040c2cd0fb60adc3ac914f16fa2d643688b250cda10240c38399245609340fb8f83113a227c57c82f3100e450c04047db8bbe1f6c5be8b590cda061c1cc922b11421fee40487dd86d61f6694982768faf1d841c8877706022ab20f2c1e512911f563af8b1e8fa71d7c59747d18ebe2bca3e5c75f16e51ede2b58a948f5b0ff4402814704ce498a3d0c86116e51dde1f48b5c8eeb0b5452e46e38cba0e4c371430d88420c323b7c4030f7a29fc70f46e38dc62c0a3add127226611ec7e0474f89ce299a3a5c661093d1c7638e8b2c8c87190c596474194be0b4c532473b85a62c1239bc517162d1cae28b8a608e3b0e64594471195e2145c1588b3a8e1f1b942a2920a871f1d8c1c747098eb20b6a382c5c51c311bf68cc8344897324c425c46f38fce0f32378c3f71fd11bbe4358272865b0f2c73f428985120cb43de434f87423f420aec30502ba0d3c3a744cd8bca1332373c7dd01d9022607d808885b349c416c40898112045209cc1391c151b8e21092568d9b0ba4366460d8802094c06a860c8dab094c0d846c585d203f43b9415b82b6052434cc0f501f200aa256d2330226045425686c484830b9412982410d310a0e1fb81ed24e2099a120c0d5050500661fb81ed24e2099c12080f90dda0062367c6d71fe91b3637686368d9713a446c46c5808603aa361c81b117d1ad635286b48d77244435cc36b04ed1ad6274858910da494a25ec24d05a212f41a245898b5e22f444d8588897b24dc43584bd11e11ace1f88eee80270bc43f383f90f6e1afc146801305111ac62a78f548d5f145c5a046ad9eaa193c2a7c60b0b8e153c96246ab89ca158c2f946a98d4a402a34fc6a71afd1a761fc8c468d330fdc06a81b11a42412a2c6c4170f3216321e6c3cd05e2106c5f5468d879606a2343cae124862aa2311c3f10c4519a633480f381e6401c14d90048d032c8c9218b7c8cdb1a843528b248cd343ac86c8299202519962748a6c8c5b1294316452985be14a21a7c3ff069d01165f880448c371c4430d401d85a2007232ec42721350ce63ec8338879f1e7c1e7465b8b82114a141c84304a6107416f83d707ea0a0a131c79704c509861cc82608cb31a8475d4655859e2c8a327c1ff0c9d02861f180a083830f940e041e5901a0792329c3ef05a2241a327c1fd160919362e890228c8f1d845a24645998e1a84664464387262caa022d27d0089119e8f28467051118de39987310c72118423486828c67106c18640a58d820292141c283050d178e1e8812d24b90f662f18c22830306041ec46319c7e0a32316c5a710bd188e1f58bc68c43183c34f461f8c3e439a2a1c41d04a60fd43e5860d0a861b2a30fc61b226e1c2489e461b8e0a1c3c89c46158b62) (ReplayFast.packedGroup 6 0x305a157d15b05710a3e083813a8327064c629428989f2155c29d42478af607520c9c2470325067e773819e848f07dc7738b928327064c63d41e5851243fa0c9c193048e07946608cef032635e4496813904b7093416784090b6a1e5c1f181c11d7612ec0fb892f126e3004923886b062a4c8c12d8d14851310a488e41e58326091c0f2427b810e00aa0f2c193125a1b440f2425b81662b420f2c7f705ea057487f419383ca064a12ac403051107960fb918f1725064e09c819322b6067e0fb8c008327064c09c81f7033e456c602419f833e456c5d1419f97261a9416a86e50df603f421291a325ba067c22c886908ca1aea0cfc79b03ae17348d192dd22ee101405981411c1e092c16383dd05960abc188419383ee04e40c98b92833b050c0a9802a8327468c96e8459010e03ec17a811482bb0b4c614414b84aa454a09cc00b14b503fe3a483eb08f9007e0b98aea8017002c00f8fa9161903462df87e90bf9026e0979044810b0fb4028c0bb0bb206ca00fc01f10c22c3200fc00b161a007c0288b0901360214587409b97d2177417580fd0a861e0408a80d100d24a4c04d408597d217745a780ff162204e4949827709ce021209cc6a10b6a1efc36b844f00021f441f88ec481ff2fa43df827b0d3617745a7929304ee139c09c80858296176407f808482970bac3df85eb0ee219dc342913922761b6c3e941398f962ccc1af86770db6244a07fc5d90b6a03fc7778b290e9211f207fc3eb07e22ba2042caf30d662cba041d1630875014600f800b161a2fa40288b6916ce2c745b58f7b128224c4462871080a32c340058be90bba007c0288b11252609dc368808316e2135427386771969020e20c8f7b005225045918ae51262134a028cbe90bba075c2e085211efe482c0598b1100a209dc00185170a1616ac250808516e2020c59140858b6a19b427384c3117624dc07f40518b82133a00fcb0d0016259c589400b961a002c00f801d10c22d440288b5b010a2a544448b590b6a057c20c8bbf128224c445f85171671021654a805116b62d4458c921f16b2020e20c802880a31f7c954815e803b2c34430801f161a007400540299fb22efa00ecb53243e175c0148aed16b20fc45a885b7003a2d6c20c847d177e1d7c3a287491282250c59c8841126246bc92184d716321a6c17780510b76177490592930aae020c27c853680a30fec097814b03c602cc08b924b00a1020e29791e51c0100763ef93531ab200741778084805321841da8b5b08322d4490f8b5916a62d3c58c83ef177e25044988028803f002c586801f010629a207fc5b5248622fc58b408382be170490f920b26a629bc2ab85b514e2218428b8a950ebe020c530401f80162c3400f81f708162bc42e083b516da001c28b886116d62cec5b38bbf0e920e643af8943100e452a00fcb0d0142007a06dc1312006045a050cb4f0691021637487cf02761ccc07d91f8803f002c00f8b0c81031a9c0429242805316d492187a90e921cda00fc5dd003e00a404082e901fa12b2014c01d003e00a42e0920b01b60ba437680fd0141036e58a8b35248624bc8b08f7b10c22cba014d21f00522ccc2e082e90dda03f490580a1858a0454337849300d22184237401f803e0d22042c83b126d007e00f85c12416155c28b85b5003a2c4c0428b17010621843ea40858cba070200fc01d1626487c59286af059e0f8c1cc82250f41007690f87df26a6356422286e90f9e04ec21180fb0a8a47e430e88630da61cb2005cb0d003a2c140058a690016102c00f8a6d14de057c1f288270bba24bc8b085c1010a29c43f78bbf0f6e17ea042ca6d0d42057c40b83e5104e24dc404840101b641ec13b811d06d61b5c166874124e203fc43a401f8016057c200801f0d36021422f408b9ef61d7c2ae8943100e165a042c15f0b8210049a19158803f002c2ee8a6d25be29c42ec879b02be17042009159102e036c06580b303ae482c2ab92930e9e067c52f825310c22a5400f92710a3a064c147835914c60c342af401f952a3dec1a889410942431a005cb4f056e2d3c005801f16a22bb42da86a107e202145ad85d91d8a135c77786d712722cb440582e101fa044c08a9079122a0b1474080b301a2031c1e4806b0cde124c0f1802b1ebe04bc0964085969e007c576800b16a21a8426b89371012461459684ff04ee1cec1b5401f80162d3c050801f0bbe0f94413893710121a845a7918501020b4c3ee400b81162d445ac92df16b616fc9058085165a03f40058577168a191c13b84e710c22d4c010877102e6417a042c5bf2416155c96f8b5b080633844a18807010a1a6c22f87450aee09dc2cb875f10c22d4a042cb5b19c2251440486db2416021408ec4e70cee1c52050c1f715e1022e5a78226810307dc573402983ee2be200fc7a30fde2aca00ec01d003e29b45348a650eea1e8c336815f081613bc395401f803a007c5b48b51163a1a8c16a81f7081600a4578405f8db63b12014c4ef0a2e2cea00fcb0f161a007402f8029165a020458c83ef0f4619b42da80fd003e04ec36b86fb1d8a2d6a00fc0fd0bba482c8e487ef0e1e1b9433590af021e007c949846e8103017c5968b190f4619b49218937101217042ee92a901fa482c3f786e5215e045416687dc8053089c00e87a3161a00a43df8594805316d43d1866d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0c641218016048417582e505e20b344968c79182e30ec6338c290b6a09343a48dc7016602ec0f68b9282bb0574242875a82bb11cc23f84811f7504860908193031e057400581ad0fee0ec488e8255033e1a840fd8d3884ab07ec6a141c79eb23efa0d6c27918a5067e0fd8d4482430ba417782cd0016305c6338c790d4e04820aec2cd00160574170869b0241057600586d105d21a6c166812198f2314c61d8121185104760a5802a805f00bc1c0401d98a6057463b400b803a463c250800a823703f40d682c48027063c06f400b803a004c35f836b003a004c177840300160b1c3f38305065a10f2009c01d046a007422282eb0016004c04f83a70151004e222800b00260e9c00e806985d6071a028c30708d604c2009c01d0806111400583a105d6004c129841d01fa1e046d280690229004e22280510016004c08d8c77088a0074201800b0742463c1758013003a176408e8bb319aa33343bb824b0b8a1dba08ec4190f3200746708941188a12b45c98c3b07d20e442e282548237007420183a1231e1ecc3d78c770d3602cc08d8ce51766335466684bf0b6e176420c876107d20c043e182bd128233a442083550ad9046e36d85d919c2250c443811b043a08b46228c3b013211846374051803a100c18684450016014400e82eb017205d4201828d079a045c201808d010e10fc0de83710f7a16442f140518d361ecc3d780508237105c5c98c450fae30ea028cc7700161114009801d231e0bac1e68403074201445d98cd5097e33342ec84190ec20fa45ae83010f86092c15e8941050e119c674887f042a0cac8e14051803a0bac1e686db19c225144048c67023a317a009c051023600740cf82ef06c6351c3f386e10d1a004a0cfc19f003a0bac1978c7a861b03f418643cd8126045a1d0c2eb0d290dae06c84088237007411a8427003a463c08d8427033e0d8e6e4801c846b0364364840880a3172400e80d90d9220e200ec051003a2b2c11a43058fce3d5a11ac01d046a36740284235846a314a156ce03039508d615680df0a2e007205ac2e90dda3fd200ecc171876171400e915b00a21bfc05a842705e21f9c1fc86e10f7606a493a832f1ac21a541c68407172631ec622869b18521d84180879907ce09342c6924712822214633886706c6176405d8271046a3c5c3e3411b82363012157c0f50d6d0ab60c782ac852b0c2c0a28836823707dc6a340b5855e0076028801d016a1f9c1e6803c816b046c028801d0f760fe43f386f30d3a3a8c09c83e7052a1e6420992750ec2117c12680b48237014400e87bb0272046c37983a0847707ec629411b80a20074178823a803b314c06f8405023607ec00e42d9859e30a213cc397187501460288c76816b0c0495a827880a3305c1b5805107f22d941c682e5065e0b6434a841d06ce311463d876106be250c4438c4518f6104c3b084ad06c608cc05a824b2435071e1fc8b9f086d014660b8c29049a071c1b582d900a20e9c3018db50592311463d8b930f322f9c1f6894115b61fe20e3c30500a3305c614836b07fa0cbc16c8051074a071a1fec36b07fa014616c836b07f2180c0288695182e30a40e3c24d18f602d661d8c450bb2071a028cc1718520dac05a84c30c0601448d68b9307da17647b984ad98760c046224051849a0b648ad8b9307da12b43528050895b12b468640b5816a305a123c093048d10262e48838816b30a41b582d922b6106c26182cd0812172416684090db62e4c1f680b50126042c11688390d36087205ac24d0db6105c2ec8ce11ee602d44a282ff01de21cc08782a900763742204c24d0db6105c5c983ed0812219c2208c6689870dac3018c7a897f33341c88cd485b30b6477d43a183ea2f4a16cc51705b10c161b583a1060a1c1216cc36b05b246b477d445f83ea2eca16ccc1706d6117c1fc8b6505b20eb2256cd6b1a4617645ae42d9961a0b64250c1f517250b6622f84a10dae0dac1fc82e50ea60b62250c36b05ca0cbc63d8c670d4a33744a28809023a09dc243c0890505117e60b8b0d03ea117c5c9848718f61b6c6144487a34602cc63d8cdd128230a461d886907ce494c3528c6688bf31a41b5445991a2245a227c24d05a202d40779321036511160c992eb057111061f68d5088570b445b0436b86d6314a214c561056d10362bd88fe88131e648b0886f248e1c243e043fd886a02a21f1c55d097d0f862ec8d74876703dc07d802b01a61174268436b86d60e4e21382b886b3179407e835880fb11c403e438b873230ea1bcc0d3107109262f080d703ae09221b5c1fb080a109c08d819286b31bec98c4333a65a0e2a09ac13506a10b2e049857484ab21fc3fc824b04a90ade3af8ffb1b050ab609c81f722b62e4a12dc1690399064e09c8193033e096a147c2e104a60cca12dc25b23aa00b212dcd39081600b465c8d391ace35a40f482371a19067e0c9813922b600b20c9cc5303260b1c09c819f18ee096c12982e106660ae212dc7bf0fe61b4449686dd056e43fc2068c7907ca16d432c8ec51ab624bc36b916106be1d6412d8ad1051e45da12dc38d1ca20ab421080fd203e0b2c0f890670b3e05fc1bc84f119c5067e0c982c702720d64677819f1af224b412d8cc086b3176463c83e51dde30a2188c0fb00550c36170825323160a1c71b810c858f0abc09c42b785aa) (ReplayFast.packedGroup 6 0x16bc03487cd04362f6a034c05306260bdc034805101da07fc15e86e704410af602985ad22ee17b42f785b30b0616042f386070c120ffc53f8adf15ba2f8434d8bcb04ee0b4433b81730ec61c6c22c853a81db0bdc02985ad22ee07fc15e83f3074e086c16480ec84370e9c0ab8a7f0eaa2b7c16b834d0792086c8c842bd8bce0af217bc05306ce0d642d691770bce07fc15ec2bd0c110bb628b80de85cf055c12340538a2e014c71a40b792423b6a029cf630a2e3cec05b8dc500a60c4c1b38051074e07e42e98b8302ae091c13b8559066e2e52029c05303f22e5a05bc517016d04fe058843f01f2034c90e802a816f38d428b8f6307e6014c0fc83130bce0e9c05b806900a203b409f82c985e2464434a83c9062601442998157055a064c6f2413f882a2a1c5428a750f322efc1f7824d12821fe423e82ff22d103b618985e7016e01442998069074e0fcc0fc87ed065a12dc6a983c902ae24240c982ac816f0e9c1f982e706ce0ecc17b40538a2e014c05b8e3480c307642808060816f180c1d38f6280a7145c02981ff03f2179c06f8be501da29fc56f82bd016e1fd45e587711dee193418482ed08c604fa029cf630bce0e9c02983050eaa29fc56f82d713160f242094053888a0e9c16481f90ba6179c5438f7b0ebe250c8d78adf05ae36740298a78888b0c4c0288367016e2a5221ec1731795104e13e821b8436104a21cc645197910ae0278a7c87671fc41d987ec882702dc0ab8a7f0eaa072c1a6819309b90ece1f982e683c314640f0432b89d22dfa12cc6ed0d8903d63a5849f0cfe18ec31c88fe8163096407a84a9019202c214ec41d0c2d09ce3af8c4a83c30a7428d834c829f1994534410b8b8612941d940618f3a17949b140519e1e014403081e102162a54142814e83c3042c54a81e1029f07e45c8410b8a2e033e0fe81f915e501860288f0f03fa07e454a80cf00c20a145c840cf83fa07e454a806104e62e442f3814f15a2033c4848f8515a2033c062814f074e0fcc085427383fa07e403082c91721018628b8af280a33c3c1f982db00c21ab41d3832b00a20fcc35683a71b8a07e4093841304e632bc0ab8263150a29d473c8a7884e710545438aa9029e2b4412680b304e5104e35682c9247d0cae35683a70bce07e4195843d082610e419581f9087a104c215443d8d5a0e9c21e841f0c0646441758b97172a2e0c2e986cb08c23c7a195c1f9082a1ab4093832b195e2a0c53a830d150d0cae09384150d5a0e9c1f9841f0c064644166845f065629d4542892f049a1e5c1f7924709760bfc10a89e888571ab41d383f30bce1fb4222427395c21a1c3cb83ef0d4e09ca028cf5705e246441e4842b060e1e94046808700a110ae21586ac88bf32bc35644398872049a209c0b70d590186787841300c232bc0fc8b8e888b354c1e4842a887f0454089808701a510f6183814f15a2031406782670b32021c0e5432d865a2a1a21cc2eb1b3110ae2b78157080909ee046827a80db01b40e944138d623c3a139c92f126e491c43582ff13ea09ca08ec1fd16cd0146028811c881302cc6ea406186320f6c03044078db6087202fc6a307de017a1fec0d902e90b6e16d806903fe07e46658caf174d0b8e06c83cc80d30b6c03482e3074e0fcc2d887a30bce0ff40fc840707420bac1428ba9013e46441e5841f0fda2ee42a48baf02ae091c13b8f2309ca1932203c3fd03f2174c1d383f30b6232bc0ab8b9b048e09dc7918337176a0bc421c880323222ee45d483c920b60d2c25c8940866f16c41a284eb066d0786178919107920e9c1f981e0821737b408581e1039601d448243fd995e0ff2202ce0322e1100e2e18e6685c707fc0fc82e280d30b6c201806903f232bc5db4069859201a418283fd83f229da034c1f9059229dc1d3806903f20b241fe81f905920e9c3018bb90ba6179c8f78761128646bc05b82d71762014e1e4817300a609f2201c2db03fe07e466d82c917550ffe56a82bc87fb2b7c5d442db85b607f459442db83fa07e416d436b90563dea1b1cccf01bd0b8e28b8baa8513129442f405382ae1d542e28a7f069a137402982e3051214ba1aac55b1a650c36168830c865b2a0c5428a750dfa1c8a195ca83150a0d1453a43198c1602f218acee7162d0c362e886db0d4a2b3216dc51715cd0af61ff82bc858f034c98c84f123010af63aa80ed0d7a1fd2109c55b1529059606c86c102ca084a0d6c3e7082a06b2136c5b90f2e0f9c05d826d248624bc49c924710164ab2153c301081e3aac7f8428d81ae044a13cc7490f22247448f88cb126233c2132c265058509b635380bb0df2490a131c56f054507b604681c3098904860f6812105e2002c124c7ed0151048661d826303da107c17882e5024246b417582cd001609b407780a9086a31e460b8b9318521e5c1f58415049a1a8c46282491df624bc4238871248e0bfc25682a70e32058c63785d703e509b609081ed235a098c20f82f105d60b34005826d015212942f2843509c61b5c3e48c79182e2e4c3cb83eb082a093435188c5049224bc438924705b612b2136c1ed05ca30a2131c1ed05e231da12ac3bd079e169a124c3eb0f2e3a7211dc1771cb506b612686a30f2e06b418a8263085507b615c8121262608ec58641c78b9609220d6c79725860c646f4826c833f05740e341938036)) (q (ReplayFast.packedGroup 6 0x7f45a6877120d61bcc00f40f380a2193a033c0670229031e0e781d3010e05a2034c0b3022d01460fc806d00d20bbc028809182061bda028c06d00d2014432581ff17150146028806d00d20bbc049811708c2024406c8e4101de031c5d78bfb17e610545df894710962f6c21d821b179d031e028806d00d20bbc0498117018e118404480911c8203bc0ff814105b603cc0a68b8681e72f945ee8d83128e212c17e816301e505363d28f56828316bc034805100da11840ff8b8b04362e645c88419177e03fc4a18887013239345eb40f38af6096a028c06d00d203cc3258ff917b609dc03680691ff203cc19c87cd230a192c17784e50dd2081c2b181ff17562f8c2e984150cd217cc07788e511ce211449881f324b62ef46eb8051084610f2079c27700da01a47fc8b8f173213942d7806d00d202440ff8141082e174427285af00d201b41778563029a17cc47288e706aa458449880510f8a1f0c3ac823506ba2f445dd80f308d6496c13a8e6d17ad08d610d8e2f17b9053627285af0ac619320a0cbab17723c8c10d864d1751024617782530dda03f499784210ee501a6036830d05d60fd40a0806d061a086c0a68091046a0fd41758c070f2e16c4191841f23222f1c311830100d21d2492d8bfd125e24d449c8881117a4a342e98411042a491c125828701b22fdc23086ab17d90c8e60385e70fda302404f83b7074e2f1a0a6c30d00da0fd417583230283040c06a81e7029a04340a0831181ea0c42191c06d061a086c5c48323065a0c341a2874924b601a435083b7126a24dc403880917322e4419b846117190d1611a8b96864701b4186821b17120c8c196823500da0c341fa82eb0602103c5cb879707d61d2492d892f126a22049468215171e0364710828686470cb4191823500da0c3410d82eb176e2ea45d7874924b60e4406c8935079a201c7918aef17590cb611a806d061a0bac2f3832d083e46445c3432d8fda027c1d38b86864708d4036830d04360fd42f385291c3508d6036918f172a01b4186918f046a16bc274832306aa01b410d8b890c9a158c13b846117210c8e036830d231e0bac1978b98846b01b411a918f171d0c3603691d51c690b861e6808902610b5e1f28fe4858f170c1bc42bd9eaa3bea0a7c14f02710476356811c82bb155c0ae40618b86018210dc3f50741064e2e983e082f70b84306415585c21b520a5c61502710146189805081eb031c0a5402583b20092062c4e92001022e2e7900080ff13a41aa406d83f203146578b8303f20314186807f011615ec0628caf01260bc4720811700da0e9415e819280ff0c8c062807f195e2e5203fc07f018a022c07a85b10ba632bc1a28939117a11840aa84e9171d05562f9855b172103d6049857b08aa03d203fc0c5195e0b5c1b2834d018a32bc02982d706ca2f241f38c07011615ec04984610bca084c5ff8bb70ab6086c5eb83a502ee091c0e9815502f601fc07b84f1058e02cc35a8bf885af03141d982d706470314186ccaf14e50b5e062808b195e024c16b846117320c8c1098b950b5e1064274830d06aa2ec2191c0c5195e2e3a16bc3f90645022e1b581f904ee03140458da90ac6031404582d7071e0ee42d885d3195e1d2492d8939117a17cc2728b8f05e232bc1b3832c877303141d9ccaf172d0e3e0628caf00a62e1a16bc0c501160bc4657805307f21f9c2e2832f0d2a1ee43a282d70ac60cb65cc84c11711022e0fc832d018a13340fc808b065b03146578f1f0659022e062805303f21a142e28caf170e2e545cc8f1f171a19dc275808b172215bc899408b89d619dc1fc8f7b011608844a28745171220243de86950d3618a21b3c17706cd0dae0628caf247d01fe03f916d00550d9e085843e86cb133406243378ac60cda191c0930af60c8c22a8e1285930b245b243558ba6156c1b5432d8ba60cb21a6c1f9150901b6049806d11d5064e0498e41022e029c075804b039a11840c942c987860b2219bc67709d61e342cd8714865b2e545cb833717190b5e0fc8b86859303f47e5421385ca1a4a0f5c6db089d03160ff81eb154207fc0f58e350426156c2b18ca3018a327a109c1ff00a607ac6468e3522b632a492d8939117a174c1648ca10b5e17cc272836504ed07ae0ff82c91c6a0d3455f82d7158a07ac2f8815110ca02cc1dc84490dbe084a0f5c2c903fe0d3455f82d7158a490c49a880712721a9c71a80530bce0cb413b815103d621942bd83bf016616242748ab115861d241aa87f1228a451c6fa86410ead0d562f286e903de110c3ac9316869b0b2471a830506990cb692189390d4e1394196434d86ce0d340ff8e3500a60d942e9827706aa28121b3c1ff0592313a1b2c09302a221942bd8247039a167c1d4434d9c6a07fc8ad8c56818b054436f834d10ca116c0628598869b05442b784fd03d621940e781cd0782031404381ec865b4ce42c4430984ce4cd2182c1510ade1b7c432804f018a17a42cc84f285ef1a8c6b842c985921d9a16bd15b1c690b269898e34857b03dc07d810b02d211542bd850123950a562bd81d2843705cc10d413f827e05de0bb8294852f011448a4221813237e41104023a6b6008a110c3910ec60f8a10dc40f0602173c1c8855b0ec60a9c1b2858b052d03b6126826c80d3156c1c8838e80a73d8c02985ad22ee3df402985ad22ee) (q (ReplayFast.packedGroup 6 0x234052860f045e021c08884c101b24c4c07a859108d2127408d809907ea0a1c1e883cb086e06f40f64255898207fa0a9c0d907ae0952088c4c105c5029626080d9022e03d413d830701b21304089808d077a3fe404980fd022205dc03080a5045a1a1402887711212007487a406d87e201b2088c0f502a6050c13d83110221120620981f70901130698984ad85d60ae223cc74907b508fe23c88a511aa117a11ac23f178e07d411a4015802a12b200ec01500390b6600a82d882430054090400b802a002a09cc015027108b600a822c897f005475744bd802a24b225dc0151ca112e600a89a0896f005469344a9802a2c82250c0151911121600a8d78890700546b44481802a300a231c0151475117e00a856888b7005427a4459802a2f4a227c01519f9112600a8d22888b005468e4443802a34b221fc015197d10f600a8d628877005469f442b802a35ca211c01516a9104e00a8d4487ff005469c43e3802a32421f0c0151a190f6e00a8b3c879f005468843cd802a34121dcc0151a2d0ede00a8b6e876b00545a343b3802a2dea1d7c01516ed0e8600a8b78873f0054553438f802a326a1c5c01519850de600a8ca486d700546604367802a2c321b2c01518dd0d7600a8c3a86ab0054614434d802a305a1a2c01518f10ce600a8bde866f0054602432f802a2fd2196c01517890cae00a8c7a864700546334315802a31da186c01509d90be600a8cee85c3005466c42df802a359a16dc01518010ad600a8d46854f00546bd426d802a35aa12dc0151af9092600a8cc4847f08fc11ac235167d08fe00a8d150b82472400a8d1503f6341c5af8d1b08322adc8d68d0f047e324c3f48d1900522184689423f802a34545a78ab6846b00548658d14820316ec2bc8169020108460fd8be081cb1fbc7bf87ec814f029c08280e483fb094c747918a819f00546a28235019e15ac6a040cf802a08d46a28579047e2d6429980cf03ea2f8a067c015046a35142fa81fd019e084211fc0151566351211ac0150c023512067c0151a8a145c10583b51a6e2d3c2648b591a120e6c6a48d3d019e1b4427383b12225084669b8d410aba352c7bd8943235e00546a2833502d615e45ac41fd802a41ec6a241ef8c7e19fa0d3c0151a5a0e4468b419f893a046626d8118813300540f98bdf03fa02646528cd9001635143cb8d3f1a0a069c68e8e51033d069e00a81f319b22f7c0fe8099194a093420a800b1a8a0484682826d06ce34e204cc015001635146828d3f034e347404c91951109069e00a8d3f002a108c682800b1a8a1d2409081ef0eb2461c49a880702ee069c6a182e11a6a15742cb41a7802a002c21181ef0eb204840d386e90e5e19c4093878e83ff036408b41fd802a07cc5ef8d05001634fc66c8415002a351c7198d448137405404d813c83f303f47408e41022a021c8c041f3a1960e4a0cfc76302e60a9a0aec0930d09053e00a8b92829b02340a5c2ef0262045a0a0c0151592002a06ec14104ed03360a889fd266a15bc36f842b01ba073497d80cd0b3105060cf815d02821d6c23b912a8283120c79b4127802a0e2c6294103802a0922080c39f2029033e6a48ca90d4a34f2062d2d3195e40ba054c015152d025e00a8c5280db36243d44053802a3112028c0151b21007e054801583fe005402881dd1ea900560288f5500da014c02881fd028200547b18a60802b005400f8a950b6203fa036c64f00a301b4028812680a7014c0628a7280ff03f4081405380fe014c0a08caf03fa29ba029c07f158a0144029407f80fe033c6578f1280ff033c03f86f481170c641ed823e802b07f400a8a7080ff4754036405383fa2d6200fc6ad024e01b200ac0150c9e007c8ea801500a22c1a00fc07f00da1bd400ac14d002a0d6400f4015824e00540fe806d00a6298200ac14d1c2a07f40a68da9002a022c2ce806c81171ab4537814b029e022c54a4015829a00540368a5a802b094c16f83f50f3a179404b86e50df6040482682f9056a084441486c700290536266814c83530f3c231862c829b07f40a681a90282049a0d4cf55195e014491f411d823a461a0a6c06d1b5205340a08a5f00da05045378a5d097a147a0a6c06d1ea905068d6801e823b237c49740f385d202d407e8e410939033e975801e80ff07f400f807f235a03160288f5480ff01440ff8b04803f007c02886ad03fa03145b9811d00fe2dc407985d3019e0a0c7738b1f0d96119434b40c583f2007c2e9805103fa3d8c03f80c516762d0459f8ae90ab61b2c18a40c5818a01440fe8b08818b01fc02881fd003e052c2e9814d018a05020a6c05103fa007c588407f80fe36a4079407f803e03cc2e980510d5a07f42f3814d0fda01fc08e80cf16ea2dcc5b886f10d4213a4597875d1dce2c7a03fc01f029a01440fe814b1ec607cc0d48b4300fe2cfa0d4c05103fa007c7b181f303fa052c2e98b1101fe0cac800414d829a03cc02886ad0352033a0f9c14b16762db407f8b6a829b053407981a985e20a0c07d806b022905360fc805103fa007c0a58af915f603fc7b18ae8803f03cc266801e828301440fe8b0e82070ebc109401f80a21ab40fe8b0b00a207f4584801f03fa014458985af03fa01441aa84e9161d007e07980511ec61ab400f86f3019d007e02886ad01e60bc40d4841b00423d8c19781f90fce) (ReplayFast.packedGroup 6 0x6420e8fc500ce1d643248843086e027c80c83df07861f8c11a82bb011e025464a8c9706be250449888270ffe323c3a280b10201025661f82350eb20d7c80b8c3c811f192400c82e5203208d404f87e3108610747e280670eb207d45a08b43012a2c5a00cc0190c920d7200cc103003204ac04780670eb20b9411e8337230e24bc8b08229027e0eca11ec019029e019c3ac835f128224c48c3808e82070064095808f00ce1d64081832f158209b2081c08f02063a9a114c35f03ea0cda081c12b00ce1d64497916106be0caa00cc019020506761f1924307c1040e09586490016040a095c12b083a0b948e28f09057904ae03382e50f9204ac1ba8ff48257019c17287c90591025604a88c4811f002c1a2406780ce002c0478344821b2c4463e820101f307d45cb40b5a1e21c0c8794067a0f604341d282e501fa044c08a862f05ca03e4033812a811f023c0ee810d074a0af2047c649021a0e941148b8715c602d4430810d071a023c1148b91033a2e6211dcbc718122bdc430819d17f908a605a82290fd6023c3d180e505ca0a0c430815b0256126c08a4229816a023c08683a5071a19243788b99170e4a745718b91033b05ac0ce404784524a5c0238116816b02d4378814e816b1e8c05a86ff0dca1fb205ac315021a02d40958283029d04ae08683a50c920b9456980f9054d02d61b980b4821b0b9416482e5013e0b9411e82bb084237b45b283c1078a0f1c1c18385057e098c058812b057a00ec11d827b021904ae08980d302560f52131cb65078210841c182bf04fa098a160c2c105aa3f6c63542d58d461a8460a42c1844230643538c7c84fb108417285dd022a044c02188f9250507e61728b9903ea04e42bc817f03f1098e172842104c61b9413e426385ca2d941fc83f505aa19242108ded0fc20b040008345069a053c1ae832306561d24194875f025e04dc1b2826302710aee2108bd8847b0aec11e42d58e3e1b42160c345069a1a9c19142a788420cca147c1fb08250a1e0d18197204d09ce7cd81911f4909563cc879704b50136005804c82b308448c941478bb23bba07ac0df02b20fec06a81e7028e0c4407a42118422048412a82eb05d9084612a82eb014108363b18272821f07d410840f5821e0fec07a81e700d60832142c25501bd09860fd809684ab09542bc803884ab09542dd803884ab482c01c424390c22ff2110c243044204e40fa851717ed090e110813904860b7c0b58284848709546b782431a7608d413082df0fd235b4110813907360674142c8611ac9098613091c905bd09862dd82de84ab0b7c1218d3b16be2fdc110825383ea04e2121c221045f07ec09c4221a1960b7a040c1fb010208bc09c92eb044102060fd90cb010108be0fd8af68443020411090cb15ed088604084270b824b5c2e084270272035c5b190b70a36476a0c5d315199e04e2040c40b084e0b6c1d7800b0fee1214110904315a20a1416f80b306d600a404082a703160be2110c00b084e1fdc11a800b090a0f9420593131dce054499a82df097a1b441b5903b0166490c130893707760c6c377421b873606720f6c1ed06f20b4c25041ed85a20b5417041cd85a20d320dbc67718b9069e1c5800b073d06762ea875f0ac209e20bec5bb0ae1054e0a9835482f30fb4945827082a70b94054414d894a177402284e2828b177494987fd094a44d439f8003036d050e3078ddc826304c464586a719cd04c635186a11909046e0e1931a822310e408886a505ed044634f8d6e81bb2e843518bf8818f2e943548bf6814b127c06e40138026108c1cc83db205e0d8c09c4013873a0e6c1e6851700250186030810b0911024600587f68107025c1a682d5062900e608880910572029407a800b05d60fd404f8437083e00e43f6808302fa16640bc814c810703d401c80a500d900e610d80530072029421382eb07ea10dc1e5841f043601443b8800b013e1fb437f80c70792024407a83910262045407780fb0722064c08d81a7079e020c48d411b833a0d941a2814f02360caa098c00b04f60d941a2814f06560d740a1811b92160fc48b3847c818f097c870911505ba21ec463845b08e2119c886847708ea3ecc1b69116814b002c06382ef0122046c10d83a71b52029208dc0c705de024415c40c7818e046c0e6800b028a0da40a9821b003e090c09841cd8016461414787ed003e07cc19c843b019e0f3456b82b4828b046c08881450307094c07e8781058210841d44145871a031c088811b02a6086c0a241698c36187c3858713229105160a28e4101de0d941ae884900a5054e7738098828b09dc1b2831506ba088402941318fda17947ef411b850a0e9c15c411185d6048414282b8818f031c0be81bd02f204c408b80f5018e16642a884ac818f031c07a856f039a11ac0b440c78bc200e407a800b0126021c046827b06e20724183850321d206042f1855502420f04187846908ce14b40c186310cea1cba052c14f068a0d740298e27065501b62b780c6807303d406c84c107ae095413d80a50f3e1414823827b0a0a021c18793130016163c2f085e523b605dc0a280390a56053c1a283650656014c3a285b900d9029626080d9014a169c5268152814b03d412a827b011a021c05284c101b2002c307822f0222476c0a28501023600e43ab852a82370f046c2411184aa)))) (q (q (ReplayFast.packedGroup 6 0x1fa4178812919e6084464583ef0fc633d44308ceb083200a411091ad176a16e467a886119d61d7c14c835f08fa1a6c4a087451082026c0fa8579166104a608682970fd20b94616810d052e1f8c1728c2f05ca0844606810d02da0a5c17282f1042246b409887e3086a10bc1668c250832490c014892f126e4584404835f0d7211843ac865b025213da0b6c29705e20b9410882cd036e0a6c098841902da2ebc5c19243005224dc5d88809053d05b617282f1042204c416684d7125e24dc8b088091ef605b46428c87053f118435c416d85ca0bc41088131086a309426b8939101624dc40485b9021a0b3405d86b903ea078c09c812f0afa024c0b6429b84220a6c5c1810d05ca08443fe81f50af22c5214dc2e5053616e45c2429b88321a8c08685bd042206dc17287ab125e45845df8c27170a436c418429999d633d45da8ff31ef50a5e559810c85270a4c14b829f0532414a14bcfeb05363fba149d05120ae0a947f641f39d2e20e20f8c2f11f5202a20e4ccaf0271060e25385bd241641241ea87eb052e060a0e1c3ed1a9904863338f46821b048428b810d05e20ae2086c1210a2e04340a982b8837b12e404b410d862a048428b800b04220a4c13181bd02ae07240868215038507261498263024206f41d3815704220fcc28b831500160d341a28053029e070c207821519a208120e1c34d068a1d340a741bd8242145c15e41b787e20fbc5c14185836e31c20c0ced31531026604c81c90c0102660c283a50132024c8174099830a0e94046902e80ff01fc978408d830a0e940e18087011a025c0c081f7045a053a046c185074604840058087011a0e940de81c302ee09ec11681f30132033c1e6843b0672108434c8ad7055e07c437582b4845b099c43241f1845a1a143fb901b03e2418216ec12b07c6461c6578b82830b06f40c283a90152021c16e917715a2099c2c88d5685bb0ae40c2c0a9030a002c1a285b9074e0d743a48797024204ac1a683e7002a014c76d892f08223894923832b04960934995841f24360d5216dc4710cf10b56238845e859311c422d42c388e2112a15fc47108990aee2389226856311c4186427788f609da153c56704ed0a1e23f8276835317940d44067a16a019a139c28704e50a3e07c87f683df198c0f7427584220ff20d8c2110361001e003800a819f033c5624217842209d2104c209042d06b616881ac834b06440d2905c84fb11cc13b427985b20d32132c28f074108161f88797040a2312131c2f504220bea120ca8703ee2b1a04dd131013508f65cc8ec5172d08ee8c883f302ae0e9c1e48404820707d422c832d0206128c19b42398eca17640b98e6911e60f52114c447027105a608a80a8816b05a430f80b50c3e1c1c38690f88427198408cc11908dd08060fd81f514f505b60ea816d027105c60b8800a8283142408f40a18282002c5f480a083f3021c92c413d827a0d9a0e7c53f0b0e14f20d5c5d50ebe15846af4185995e053a0c1c5070b41059e2bc8138827f2fa40054129840e0e1c1c180750252061209ec097072e0d72099c5d702d615841cd82788247059c181813309f6048a09bc1f705c104ae01c80a8821b0fcc1a7410388b21d8419b4101868a03e600580a8816f10940d58264815f02bc1a840958c0215dc43082e5042601ac24e91811fe9023e255851b027901060cb8f988033006411c804080ff184c85240679fa64212020c2e5083a00640339019012a01fc0208fc510c22e546388c7f15ae31f2033c2e500ce19241ba8183074a0e3400c809500fe0104172841d1f8a019c3ac808f170604343a4922d0aae17fc3f581f51645023e081804101f21d241d2838d0032025403f8649027202dc110808f047502de02080f90e920e3400c807f00ce1d643f585ff0aae48b405b85b5171d03e61728019012a0e9420e8fc50219025608182e5083a006404a807f1f8a03e4080409580fe0254081812b074a04e40fa8b988257040c04a80410e920064421807f1732307463681f503f20ca409c812f0af2073a04ac095020700640338213215e1ff204ac2e500ce192404a884306ea060a080d0cb02710256033875902060102047c137065101fe020841d05ca00647e280670eb208048d68fe31bda090409c838d011e01fc04a85db0202040e1af83eb128224c441382b1182904063a48111242e24d4403878f0cee4a4c63240958e920fac04a8111242e24d440387910ac231d204ac5d908320d7c6af89410ac224c426a87a680ff006420e82e51f8a025403f8c80812b00642b5926c80ff019c3ac835f1286201c4a084190f320b94033801903ae0fdc20e91c51bda0dd404a824b071a0904324837b00821d64936807f0202155c3fc83270f21040620e82e51bda0e34120801907ee19241bd804100ce1d64936807f0aae0c743c84095883a0b0c3198832811f006420e82e51bda0e347f191ad027208040208fc500ce1d641108c7d07d61d242da87a9125e24d48b088070f22155c2b0835f0a6a176c6bb40418c92107417280191f8a30f43248095046a023c20e82e500323f14033810116be1f8c3b58e750bbe2e0c784809f00822f0c3518ae906ee1b440b59066820319240338759020246b41208c3f186e0df46074101811e19245c34095811e00643248201170d023e04783a50c9207d4580408f85ca) (q (ReplayFast.packedGroup 6 0x1424780232106001424a90850f0a422c847877f211a1e2c83e803f20fe0a44820805720520d0419f809900d6003419d811b0a6205c421683ad2512006430882830336058409c8fdd0049015e0ca823e800b00140119083001a39c413e828720fe03a4842403f8a66008c01f908f210642143bf908d0f0a422c7ea85610a96018c09c8455095e41fc31582c31156225c0028067056100fe01190830a96015c24a803e80af008c841854b0a66015c05f84951f4e01e404d907d0f12422c983850f02ae0c8205fc0570046420c2a5908d21861e0c820907d0372123428640578046420c2b087fd027100fe01f8023210615842a5853300ae04e422a85c3017e197c0719041018241f400987892116423c98387e12661038e02b80232106158409c84af0a96115483f8fa7006a0afc458881900b601f2060d1ed06ee425c29340bf8046420c2b081390a9639c484690c30ec61d7c3c1877b20820ed41d9907d211e422c1b7863b051206a40ef84c70f5e159202bc03f1f4e008c84185610a96123483f8005006a015c84690c30f06410483e908f25da41b402e807d0152204c0058115112e138426f82c90dfe3f7a02bc023007e3e9c29980570136074a01fcfa70046420c2b0854b0a6642143bf87850f164234845907d0d1241b402e8063027200fc22a907e80c7008c84180bf208219ac84285330f0a423c3c5908b1faa41f48ef868921120d4c1d1906d0ca20cfc031908725ca189c38088ed11ea0b6a05fc66b0a66421401190830f0a1e2c84591ed20f9026e0119083013641fc24680bd8456001204dc0572082016c330818f0046420c13b8035013501e602b904100b6123483f80350cc201e40c780232106074404dc0bd2116026c1a140bd8e7a477c983863b23e2038c1d180c10641015e00880bd1fee41fc01a80050022063c011908300ae01f44088813236a225c1a182c920ea422a02bc12500ae0174836837f031902f6246907f006a198403c818f0046420c0ea91ed0d1e422c836834300ba026e458881900f9021646b82d4807f00d4315823102722044257803e804702142bb809b20fe02142498fa7006a008c842862b017a23dc8da8496817b02f40119085013641fc3158005010a13847e990890ca20b6a05ec085092605a204dc48b010b008c84280851f4e0624002408580464214002821f20fe1464857908b0ef2423201fd1b50575008e24880231f4e00fc00240239ce2008c006806b0922021410985f7211d0216011836d00d612442b98e4f0139008e3308491001a39c4011809b06da03a403585410db2021409d90b2813700142488fa7007f1da497c907e80470014248800d1ce201c410980231f4e1da4289907e8047124424c8e71001a02f40068e7101d241fc04d908d09221384844865700e2001433092b10d064d7c84586250c7240a439c9087007e1a2c25984630045026e0028661092242bc7d3876904fe41fa042c721211d017e60a805f006e0cba02fc42703ba00b201bcee7015100a6178813f042200dc0428029021a0b34160805f0fc616145af86d7036e026c60a8b830b6a459410181f501e204e204dc211010a043402f8b5f0b0a1b5c3f185df027e0bc401b82c1005204a4166809b171e23140fa8937027220240788ed30e2d026e329817d0405017e09f821105e200dc1608085005204a4086809b017e0fbc92980b30a42017c63684411731017e1f7805f028e16e45c740bf90ce21ac8b0893724863384636409b827e08441788037058200a4094810d059a3074203907b1da500de04280290252043410884a7235a06dc01b8b83183a16e436d8ce11d8a25040fa869b108224c457e87ff0e8a15e404d4037842202148d681b7021a129c2de813f005204a417882e5059a093401b8b99082a1d3429c8205042a02cc17f81f320921ff441c91dd0cfa10cc21a85570286042428d848b1ebe0d1c0e58ed3187e0d6c58940378d46105c36d80370e2e3b4c05f823d0b0210240d940bf8b72017a042c13f0422306c0b691ad021a129c2de8085027e00a409482cd19022e5c36d85d90ffa02fc0fa80ef162219f42b984530241021609f802902520bc4108829702f204c40888c1b18d60b040424131852e04343f1813f190204340bc829702621f8c21a842f027e00a409482f105ca08441668417183633842ec824d07da251405f8f7310e603bc17f82a90cfa05341198bf1070221849338c49028a11446394179827e05b48d68b9682db0a5c09f802902520bc4086821102da306c63582c1030d05b609f810d0fc63202098c10d0fc604fc01481290db63202088c129027e04343f1821119920934014843505e20b340888d710b6e110405d81f510d205e409c8911025e1ae42be88ea805300a4178813f18f900a61788131044204a408682cd02da093435383ef248624dc43581c304e202cc290802912ce3022014c2f102da0b340988221025209343539243126e21ac0e1810d07de09c40598521082e00a4121416d84220bc460c4131821a432c1788b0f026207d408691ad05e2090a098c131086a04343f48433235a129c2de812905e2084490584a503c22c8c126816c83c346b417881f5172905b65bf8b2315ee2df420a87990ebe2b5c1af83ed0b7208d44a0847d0ff21d140f0873f05fe25a2098d049021904a6172810d052e) (ReplayFast.packedGroup 6 0x4ac05480070bd603d2040c12b0152059409c81f51dce053a036c17f0595018605480610072020403680a901e60182040c0a9010201840fb8305029d02060308393262602a2036c39301520184080806d262608dc1aa8427097602c2036c4270152001c15c817702a207e4116406180da03a40548061045d01b621380a9000e03e43df87f100da1ccc39a86d70d3602140408361125d021621380f90f7e1fc4054806d010a109c04382b8810b001c291873280db109c3df806d03ee053c04280878152018c04381770611021603180a9000e045c08a817701f6099a036c06d03f6109c06f801302020f94054800702720edc070828d16c60894254815b05b1020621380df020202a491481fb0272333c23c406d884e1efc07c87f100c602a400380811dd63bb40678461010a11a497c868300da18e487785f90e61033e21380630186109c0674081884e1efc05480f90fe21b340788039010103c621387bf015203e43f886cd06aa0b3c0fd81391ff212a2067c0a9000e03e406740e983f60eca066c0a9000e03e43f980830802035407080dd03fa4482031c06304c20d9a064c5b505ae0c52063c38f24861122046c08b0151018e04680f9015200e4003806326260ae2046c0c901f21fc40548039000e09640de80cd21c60ea40468307018e11ac06940c7837a03e40638101088a0ad41ff8e7906f1032607c87f1015200e400380510ee2441c06480cd8152096404040c980a202a400380f90fe21dc488380390105030e230805a81630d340e083228093001c02480e8815b3dec12d409984062a62036d0ed04fa439202dc0cd01f2016c056902f0072030c04c87f10d9a01b405880628133033405680f1013240bc043817f005e0f2c0369153019203fa036c09902fe01b207fc0cd01f202b4817805b018600e403187f1010e18dc57a817f019a02641c380ad215e0a8c0a882b881e340bc04383d1061609ec8a982670571018e3f9808300c502b602d80cd013205fc20d80ad0151016e003902f0256016a066c56f25fe0e9406682b8815b021c00c80ad0d29026e1cd809a81d3013c08b40e38ebe2a7206ec0d5080205540bd90a103cd02b61e0802e80bf0d741a2832b00be0d92049c69104ba02b48f9408d81260232069c00701a6045a02cc3b100b1033e3f881271c8d031e191834d068a07041aa40c18a2e2a3205fd12d1f0e44da05ec007022d02ce39780b5062901ee82e8139032e06947d6903300d62082019c03300f619ea052c4d906a1028e0fd8aaa804b03f4012409b854e00a63a486c28043075c09a40078042001c04d802918a1016605180590ed2087c7d840a3a2123eb40079110811f07ec62a40599f5606248854007800e00860fd8020800f043402c85bb26a600a462c802103ea05ac02c80291716001c28b80cf043630ca02cc02100520cf402c802103f600a462a405981460b34010808f03f6043401480bd25d6468c96f92dd016604bc62c839b03f605ac2b0879908322efc0d58431014a25044a189470e8e19cc434812305e620fc425826f049e09440da82fd00b2082205ec08f014600840fd810d0b82158401480cf06b63b4c2bb90b6814700a428b802103f630ca047c517004200a4108808f03f63232047c021005208440fd8ca7004207ec0b5810d0ac200a4108808f19524b7c655875f06be250c8d78334811f00841cd816b021a1584014821103f61d2410d83eb1956177c9498ed30f2a247c4988e630f4e328434d808e8043043405e857900522c1411380bf05d2008406380a3021a062c97580c11621031e1088afc817f00a405180bf04c5023e5b180d7011d030620581e9160102fe252810d0bba412439487250c6a041c27140bd821a1ff405140a598aa1a9462740a3821a04e42bc860102190036006857e813721840864095818e2e0c35280dc808301040d181911f4501060209024810b16ec054810d0b8e17ac15c407980f20c52040c279012d01f6142893e80f312f436881ed21fd002e005841309a624dc435803908820de2033c1f5029d018e36884bd21fd017e3a48428806b022c01a831880b707c408691c102a500fe1b38139007e412202bc071042500fe09c87e3162600fc01485dd2526000c02b81d90012042c34d811500d60b1a02bc0950bba411c0c18501021500fe09c87fd0aae1fa43f58a6f152a00842ee85bd007e16e407f875f1ef629844a0894325260fcc49888071da6135c3c9869b071a051491a83d31e9d00fe1148a58806b3c9c051402182720c540108b13094e2d5c0108b130f3a04e40fb8a9915ee02045b181c716e1008654c83150bba00d4014831502721efc8ce855700ae08d42f58b4910c200fc5b88771128646bc01084510471015e18a803501a22df41148af7230e24bc8b0803f806a0c54430809516e2360c59840358f7e00d409c831515ee4bac5ab85bd0fde02044568b70806b07dc5ab4031849a0b4429c4025877e4c92011c05f07fd00363b1875f1a6100160119083000a3e9c05e8025000a3e9c0119083035e0032012c0051f4e016c02e904120da0094976907c804b00147d3805d20da19bc02d90410046420c3c48783211647d4846400d804a42140028fa7091a41fc01a803f0046003484140258046420c3c2908b0ce200fc0028fa7014a14948148031001b01f40428814800b))) (q (ReplayFast.packedGroup 6 0x1600a800b0cc61a14002846525d100160058663000a02a400c8245002a1a140038088800b008c0058663002a02a40038005002604f400e867f0122438c06f817b0105004e00280230016198c00a80a9000e004c33f809121c605bc0414005804e00941898015001600d407c802304ca198c054800703de19fc3d8863d000a207c0414005802a0c540548007000a43fc87286a10d46088a013c207001500961d880238016198c00a80a9004a1a14011801923e21ec401c80150152024400380f9010643fc20684bc8047008c012800b0cc600741d280730529007600a80a90122002c0f78663000e1ec400e805d21fd0096005806f1c5602a400381148017005400584950d09008e00a815d0151002e011802500160d5401380a9235a0e3400a831501f20d14191803b0d4216d428b80f9068a19c400a83150152001c1ae86190e9200a47e490fb035e07340958366804f009402d814f06aa03e41a68345002a0c54054800700d200c2005c025002a02a400380f9006a002c03c82b90152001c013400b815203e40058ee70901002e0118025001601f431c80a9080203540168032801702a4003800b080203540ba802d8342079a005c38d0152001c0ff814f002a0c54005840b005a04dc16980c88017053c00a831501520b841ff800b01bd00d600a828e804b02a40038ff50df603e41a28023004a0e343388015062a02a4195803d19ba25044988047006a087426b814f0de2033201ac0f9068a005418a80a90d42017401a8322808f005407c87ec804b0e343388015062a02a400380f90d3618e41a28025065600f410e8cdd128224c426b814f01ba1e1c06683250d224b3201ec0a9000e1b3a012c639015200947ff82aa804b0054054800701f2050c2b280b68047008c0548007004a0a8408b4025804618e400a80a9000e03e4012803d0da2009c15c403d857200ce00a80f901521e1c12b81b0804b014401e8023802a02a400380f900460d1402e8033008e0d34012832b083e017c21b83f306ba186425a4047815209d402340258bb203e41a28015062a02a400383ef03d60d540128b6480bf02a4003809f01f20d1400a831500a21fb41a6841f086e0fcc1ae8391035a014c00c835480bb03e41a28015062a02a435086a3064609d41a640338152008c00a86850122017c01982e7002500ce0548007223a438c7da909d21ae098402e803280bf0054054809101f20d141ae81270c323702011c0a9000e008c0ff80a9000e115c08b4023802a02a400380f90046017c04f87ed083e10dc1f9854c80bf008c00a80f9097a02a40038091010643fa011c015062a02a400380f904be01440488023012e0d1435081e480a30054054800701f23e240ac40478152001c09580b902720354033403d802a03e46f0403b802a03e431087b0806b001c08b80d908ad00560308da9002900be1f887970239005601781010152018c01a803b002a07d425f804704da04e42ec803c808f023401784bf006a07d40318015020202a40c9803f007b04ac003919107920e9c1f9815704760d2c156874502c606fc3ff8115125e03bc8564015805e040401a81dd0206005401e812b04920e3c71383e2807b02a409c81650079005601a802f020200540978047230e24bc8b0803b01520144221844915ae022c25b4047805e040401a81dd020600ec1f083b907b6113c3b0905b1282250c49891af0ffe1d1442d804708060f3c0b981ce808f155c2a5901509fa0f3a00ac25f097e04042dc80a9000e00541dc844f20b62504420893120ca135c1358269008e001200ac5b907e21e5c3a49187126a24e449d88811016419402f80151131017e1dd833080b704ac15e403b805e00ec497916100a6014682d832a807712bc01a81dd005e018c08080a9000e461c3ff92430e8a00ec01e819d07e60e9c88d403b806a04ac1294035805e0404031814f065600ec0288035015246b43b085171dce128c0ce4051815246b477380c6807700bc4979161029e0cac031835f0a9e014201ac14f005e018c05491ad027200bc6578062805f02a400380610bd600bc01a869b00c202a401d91ad029e001c0048319016100be017803b806a1a6c03080a900320d5404280810202016c0a784d7125e458402f803b0771017e0a780a900320d5420a806d177e07d41e780c30271016e040808500c200d408080a900320d5420a841b000e47147f1871f0272021c497916100b609245df854f087d016e05480071bda0e341fb80f906aa105412a83ef049a491c17f80a9000e1a6c00480f900be182c2f0809307b900d604280f900c202a400c8355082a020404d814f06ba00d401d806d034e120c05d85b704a603e41f4841504aa02a41d2805b085602b44a088411d56078c097831f062e091c2a582b680db07d409c83a500b601b40768ad7087901b656b843e80b7016c054403b882a03e412d824901da09b201ac09b029e018401a80b1005f018420d80a90032001c1d281f9086e0f0401780f702ee09ec069402f800e044c01d802e806b020405480070069016e036805a816307d401f409b810a0184054801906aa106c0408007235a37b47f18139071a0d74043892f22c20404054800701f20c8c195805f0b6a337436b80b30ce2118404d408782020674753832280c3018404b408580c236a404b40818102) (q (ReplayFast.packedGroup 6 0x401a8a5b000a000c01a80150002027400980070016003402e85170762426c7d9807f00110036003800b000a00040068a9b00a214740138035002a000404e8fcd002209ca006c01300022a5400281f502660304539400b8026000454a819703f607d45478a7324ca145c28e8a8d00a2086c54d400780022a72002c0010026038c54a4003802a014c0018507000e00d40008005005200dc28d845d003e003c02e40078002141c28d8053006e00540018007006a01840024007805e075c43283950b56013c6e54005802a146c01a8001013a1a1400281390016001c0c08fc0800f1a140c08016800b000400a8181000a014c01b85070a36000400a8003003e11740078685006a004c02d8e3b00ba068c01f40058a0e000400a80030d0a00d404e80051b5a016a002c001002a0602000c0150006000401a802f0036042c0ec80188003003400380350026005409c8053000a017c00d84e1016a1cbc0008055011d006e0038115022601ac3174017834640da007c02f03ae0e54432930501cd003601b80528013426c02c40018002001c08a806b006e138c08980ab008600ac48a8005001203ac0068139006607140df846f025a355c2f1860f07823caa006c007008a0452004c00700020454035803709c6044c0558043005642bc0a4800c8003005c01180070006000408f82c10011000600d80170046001c00280030b4a015c05a80190001003601b802301ca3afc8ac40018046000c2d2819f00ae03ec145854101ee00140158141006a08b409c90910002029c00e8040800301241108005021e009400e8001017e00340c288e103ea05ac11a800f20c500760fa80948037005c07d935f01ee03ec05e804b005605240754017800a03ec00b80f70056085c01180030033140408f4017800e006c06d400f8e92301a002c039000a005c00780191ebd003e00e909f002e001401c80230a2a3d7c3be854700ea00443108a95001e01340138021007600b4018401d807200d400e403b8a8e49fa016d2dd072a1b4200ec0050072004c84840178072008c002802d003a151c3948003002e424495b803a802f00e4011800500ea00b47af8851003a005c030c02900b9005e1ca81490431001601c8017000900860628030802f008400b8729005a00e401180030076000c01c801700521ca40c780210d36002401b8045020a01941a48865015e164a022c1130086063c977403b8d36002408a80fb023e01a4280814b10a1008600b8727004200e4001802300521c7c34d87290012063c016804500c2017401d849d0a16145c08f806300ce066402c40679f3e3e7410f8fa080c70b140cb8293014501860359332808b063c009805d10ca0e54703885108dd008600b80290072146c48c806110ca00d402e4017802e006431087b5004e00e423680370046000c01a805d0042456200bc039006e008c34d8003002e1b4401387b5008a1b4401a805d03ae45641ab88c1014a47ca00bc039006a018c0058017007200dc011800300da075c25880cb080245640348281014a01bc3f78071093a019a038c46b07b2083c1d582b300f501be258828100461ebc2d18067093a01dc2a287430431019e162806680db018c00b805c80d301c408c40638072008c34d80030089005e01c80230d36000c00b8045800e002402280630229011607d8118802f005c01d8388802f00e4009800b004e18140128685152a1274237876d002e01c484f8781001e01141068387086a019e3348a8a80c7004c1c440618092427a02fc00706da126408a4039805e00e202ec20102bd00c63af8240803f007c0ed9188803b00c400e400582ce001202dc3d500090156068800480a72acc002405180aa0012026d2df0009011e9688004807b4d4c002403b90c2001201cd20b000900de2fa8004806b15e400240338ae60012018c5dd000900be2dd8004805b1f9400240298fd60012013c7e9000900963f18004804717dc002401f8b7a001200ec20b0009006628880a10c41003e00c800f1f86087c7e3400f801e1da489d4019a25e3ef40c49128802b15dc00240138ad60012005c0991525001600e80370016005407c80a9000a1a6c25e81bb00cd00160028015062a02a400380f900461fb400986d121fe453438991408027008c00980a901fa001c08980a9002a03e43f6800701ae0064031829d003d0066005818f0152006406f4023802602a40028015000e03e437d83590da202ca009c013003b053c0fa800a8027004c1a68005002a0c54054800701f246b425e86d1003a43c42438ed2803b005418a82d106a9004e005818f002a0c54054800701f207b404880df00f202a406b85cb000e001400a90f7062a03e40dd91db21da49e4383910280170d9c00580a9262602a401c80f9002a1b4425e80130152001c02680150106004e00580a9235a0722005c00b057200fc046813880170054054800701f20ae47dc814f057202a409580f90026006400e838b071e0f8c3cb83f105ba10447138301125e09240059246803b0d7415c801301520064029801305720404180814f002a0c54462892f0f2e0fb405484111c4e491c195800b8496002a009c14f002604ac1a680f906aa0934029835d005e0d12009c0f905720d54054812b002a0c5400383a5039a0d341ae834500be1d2435185528017001c07e86fb1f95) (ReplayFast.packedGroup 1 0x39000a00bc0238015000200240018035013a001c02e4009800a0054017803d0d09001e28b8008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37682 : (runProg 6 (evenMask 217) (s37682,get4 s37682 0) p37682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h79 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7093,(R u1 Z3 1)⟩,⟨(R u16 Z789 16),Z4402,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),Z5183,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6106,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z165 u20 20),Z3566,(R Z7504 u104 104),(R Z165 u20 20)⟩,⟨Z1137,(R Z4763 u8 8),Z1137,Z1137⟩,⟨Z1836,(R (R Z5417 u20 20) u84 84),Z1836,Z1836⟩,⟨(R Z2677 u84 84),(R Z6372 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3813,Z7683,(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),(R (R Z4939 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5596,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2841,Z6520,Z2841,Z2841⟩⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,⟨Z1407,Z5056,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5907,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),(R Z6686 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,(R Z7169 u64 64),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4515,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6158,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,Z7524,(R u1 Z195 1)⟩,⟨Z1160,(R Z4802 u8 8),Z1160,Z1160⟩,⟨Z1871,Z5455,Z1871,Z1871⟩,⟨Z2748,Z6408,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z421 1),Z3860,(R Z7729 u64 64),(R u1 Z421 1)⟩,⟨Z1321,Z4961,Z1321,Z1321⟩,⟨(R u106 Z2180 106),Z5667,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2871,Z6560,Z2871,Z2871⟩⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,⟨Z1440,Z5093,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z5990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z7308,(R u1 Z45 1)⟩,⟨Z979,Z4615,Z979,Z979⟩,⟨(R Z1658 u80 80),(R (R Z5352 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2553 113),Z6216,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3689,(R Z7551 u64 64),(R Z270 u8 8)⟩,⟨Z1195,(R Z4854 u8 8),Z1195,Z1195⟩,⟨Z1947,Z5499,Z1947,Z1947⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨Z486,Z3882,(R (R Z7811 u64 64) u104 104),Z486⟩,⟨Z1349,Z4989,Z1349,Z1349⟩,⟨(R u99 Z2217 99),Z5741,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u113 Z2934 113),(R Z6624 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z601,(R (R Z4254 u20 20) u84 84),Z601,Z601⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R Z6026 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3233 u64 64),(R Z6857 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7387 u64 64),(R u1 Z100 1)⟩,⟨Z1096,(R Z4738 u8 8),Z1096,Z1096⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5378 u20 20) u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6276,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z293,Z3741,Z7641,Z293⟩,⟨Z1230,(R Z4903 u8 8),Z1230,Z1230⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5549,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2810 u39 39),Z6480,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z506,(R Z4002 u8 8),Z506,Z506⟩,⟨Z1380,Z5017,Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z5788,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3006 60),Z6656,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z688,Z4318,Z688,Z688⟩,⟨(R u29 Z1501 29),Z5144,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6070 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3299,(R Z6958 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3335,Z7116,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5189,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6128,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z174,Z3578,Z7508,Z174⟩,⟨Z1143,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1143,Z1143⟩,⟨(R Z1842 u35 35),Z5426,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2681,Z6380,Z2681,Z2681⟩⟩,⟨⟨Z385,Z3821,(R Z7689 u104 104),Z385⟩,⟨(R u93 Z1287 93),(R (R Z4943 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2165 106),Z5606,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2847,(R Z6530 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z562,Z4075,Z562,Z562⟩,⟨Z1411,(R (R Z5076 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z5958,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3068 60),Z6694,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z7203,(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4535,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u16 Z1623 16),(R (R Z5335 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2524 49),Z6180,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7529,(R u65 Z226 65)⟩,⟨Z1170,(R Z4812 u8 8),Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5462,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z6420 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R Z7746 u104 104),(R u65 Z446 65)⟩,⟨Z1327,Z4966,Z1327,Z1327⟩,⟨(R u106 Z2184 106),Z5694,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2881,(R Z6568 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,⟨(R (R Z1461 u84 84) u124 124),Z5103,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6002,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R Z6798 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,Z7313,(R u65 Z65 65)⟩,⟨Z988,Z4687,Z988,Z988⟩,⟨Z1712,(R (R Z5361 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z3696,Z7558,Z277⟩,⟨Z1199,(R Z4859 u8 8),Z1199,Z1199⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,⟨Z2780,Z6452,Z2780,Z2780⟩⟩,⟨⟨(R u106 Z492 106),Z3886,Z7833,(R u106 Z492 106)⟩,⟨Z1355,Z4998,Z1355,Z1355⟩,⟨Z2225,Z5748,Z2225,Z2225⟩,⟨(R u60 Z2959 60),Z6632,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z611,(R (R Z4270 u20 20) u84 84),Z611,Z611⟩,⟨(R u93 Z1489 93),Z5125,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6036,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z6875,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R Z7394 u64 64),(R u65 Z117 65)⟩,⟨Z1111,(R Z4742 u8 8),Z1111,Z1111⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5386 u20 20) u84 84),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2614 113),Z6288,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z297,Z3762,(R Z7662 u104 104),Z297⟩,⟨Z1237,Z4908,Z1237,Z1237⟩,⟨Z2044,Z5572,Z2044,Z2044⟩,⟨(R u103 Z2821 103),Z6488,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4011 u8 8),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,Z5025,Z1388,Z1388⟩,⟨(R Z2264 u42 42),Z5809,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3043,Z6664,Z3043,Z3043⟩⟩,⟨⟨(R Z719 u80 80),Z4331,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5151,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2442 16),Z6078,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3306,Z7054,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z7126,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5315 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6140 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3589,Z7512,Z182⟩,⟨Z1147,(R (R (R Z4789 u8 8) u20 20) u84 84),Z1147,Z1147⟩,⟨(R u99 Z1852 99),Z5438,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2714 113),Z6388,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3827,(R Z7706 u104 104),(R Z402 u104 104)⟩,⟨Z1304,(R (R Z4950 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u106 Z2172 106),Z5638,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2856,Z6544,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z566 16),Z4087,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),(R (R Z5082 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6710 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7209,(R u1 Z37 1)⟩,⟨Z934,Z4554,Z934,Z934⟩,⟨Z1645,(R (R Z5340 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6192,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3641,(R Z7542 u104 104),Z244⟩,⟨Z1180,(R Z4827 u8 8),Z1180,Z1180⟩,⟨Z1928,Z5469,Z1928,Z1928⟩,⟨Z2768,Z6428,Z2768,Z2768⟩⟩,⟨⟨Z460,Z3874,Z7761,Z460⟩,⟨Z1332,Z4975,Z1332,Z1332⟩,⟨(R u106 Z2188 106),Z5704,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2890 u104 104),(R Z6608 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u16 Z584 16),Z4155,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5109,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z6010,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3197,Z6833,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7320,(R u65 Z69 65)⟩,⟨(R u29 Z1051 29),Z4703,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1736 u42 42),(R (R Z5367 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),Z6254,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3722,(R Z7570 u104 104),Z285⟩,⟨Z1205,(R Z4866 u8 8),Z1205,Z1205⟩,⟨(R Z1972 u104 104),Z5523,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2784,(R Z6464 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u106 Z498 106),(R Z3979 u8 8),Z7846,(R u106 Z498 106)⟩,⟨Z1359,Z5003,Z1359,Z1359⟩,⟨(R u99 Z2233 99),Z5759,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u106 Z2989 106),Z6640,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z615,(R (R Z4291 u20 20) u84 84),Z615,Z615⟩,⟨(R u93 Z1493 93),Z5132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6050,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,Z6946,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3538,Z7491,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1119,(R Z4750 u8 8),Z1119,Z1119⟩,⟨Z1818,(R (R Z5404 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2628,Z6354,Z2628,Z2628⟩⟩,⟨⟨(R u15 Z314 15),Z3773,Z7673,(R u15 Z314 15)⟩,⟨Z1247,Z4912,Z1247,Z1247⟩,⟨(R (R Z2053 u8 8) u39 39),Z5580,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2828,Z6496,Z2828,Z2828⟩⟩,⟨⟨(R u15 Z529 15),(R Z4031 u8 8),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1393,Z5043,Z1393,Z1393⟩,⟨Z2273,Z5816,Z2273,Z2273⟩,⟨(R Z3048 u124 124),(R Z6672 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4350,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1510 29),Z5156,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2453 16),Z6086,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3313 u124 124),Z7082,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7156,(R u65 Z20 65)⟩,⟨Z901,Z4474,Z901,Z901⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5323 u20 20) u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3596,Z7519,(R Z190 u84 84)⟩,⟨Z1154,(R (R (R Z4795 u8 8) u20 20) u84 84),Z1154,Z1154⟩,⟨Z1859,Z5445,Z1859,Z1859⟩,⟨Z2731,Z6396,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3835,Z7724,Z406⟩,⟨Z1311,Z4955,Z1311,Z1311⟩,⟨(R u106 Z2176 106),Z5648,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2864 u64 64),Z6552,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4107,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1426 60),(R (R Z5087 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z5982,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6759,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,Z7285,(R u1 Z41 1)⟩,⟨(R Z958 u20 20),Z4599,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,(R (R Z5346 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z6208,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z257,Z3671,Z7546,Z257⟩,⟨Z1186,(R Z4839 u8 8),Z1186,Z1186⟩,⟨Z1940,Z5476,Z1940,Z1940⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨Z480,Z3878,(R Z7804 u104 104),Z480⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R Z2211 u35 35),Z5720,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u49 Z2895 49),(R Z6616 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z594,Z4174,Z594,Z594⟩,⟨(R u29 Z1474 29),Z5114,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z6018,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z6841,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z7341,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R Z4733 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,(R (R Z5372 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6268,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3733,(R Z7608 u104 104),Z289⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4872 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5537,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2791,Z6472,Z2791,Z2791⟩⟩,⟨⟨Z502,(R Z3991 u8 8),Z502,Z502⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨Z2247,Z5781,Z2247,Z2247⟩,⟨Z2999,(R Z6650 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4306 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5138,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6058,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3292,Z6952,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z7498,Z141⟩,⟨Z1132,(R Z4756 u8 8),Z1132,Z1132⟩,⟨Z1832,(R (R Z5410 u20 20) u84 84),Z1832,Z1832⟩,⟨(R Z2651 u20 20),Z6362,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z332,Z3795,Z7678,Z332⟩,⟨Z1251,Z4919,Z1251,Z1251⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6512,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,⟨Z1400,Z5049,Z1400,Z1400⟩,⟨(R u106 Z2281 106),Z5864,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u60 Z3054 60),Z6680,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4363,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6094,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3317,(R Z7087 u104 104),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z7094 u64 64),(R u1 Z4 1)⟩,⟨(R u16 Z790 16),Z4403,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1535 93),Z5185,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3572,Z7505,(R (R Z166 u8 8) u20 20)⟩,⟨Z1138,(R Z4764 u8 8),Z1138,Z1138⟩,⟨Z1837,Z5421,Z1837,Z1837⟩,⟨(R (R Z2678 u84 84) u124 124),Z6374,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z347 u79 79),Z3816,(R Z7684 u64 64),(R Z347 u79 79)⟩,⟨(R u29 Z1260 29),(R (R Z4940 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z5597,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z6522,Z2843,Z2843⟩⟩,⟨⟨(R Z559 u79 79),Z4070,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1408,(R (R Z5073 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5935,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3062 60),(R Z6687 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,Z7174,(R u65 Z26 65)⟩,⟨Z908,Z4519,Z908,Z908⟩,⟨(R u93 Z1592 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6162,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3619,Z7525,(R u1 Z206 1)⟩,⟨Z1165,(R Z4803 u8 8),Z1165,Z1165⟩,⟨(R u45 Z1880 45),Z5458,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2749,Z6410,Z2749,Z2749⟩⟩,⟨⟨(R Z429 u13 13),Z3861,(R Z7731 u64 64),(R Z429 u13 13)⟩,⟨Z1322,Z4962,Z1322,Z1322⟩,⟨(R u106 Z2181 106),Z5675,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2873,Z6562,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z576 16),Z4138,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,Z5097,Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7309,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4619,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5353 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3690,Z7553,(R Z273 u8 8)⟩,⟨Z1196,(R Z4855 u8 8),Z1196,Z1196⟩,⟨Z1948,Z5501,Z1948,Z1948⟩,⟨Z2777,(R Z6446 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z488,Z3883,Z7825,Z488⟩,⟨Z1352,Z4990,Z1352,Z1352⟩,⟨(R u99 Z2220 99),Z5743,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2942,(R (R Z6626 u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z605,(R (R Z4258 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1486 93),Z5121,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6028 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3234 u64 64),(R Z6861 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7389,(R u1 Z102 1)⟩,⟨Z1101,(R Z4739 u8 8),Z1101,Z1101⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5380 u20 20) u84 84),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2605 113),Z6278,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z3756,(R Z7642 u64 64),Z294⟩,⟨Z1231,(R (R Z4905 u20 20) u84 84),Z1231,Z1231⟩,⟨(R (R u103 Z2027 103) u104 104),Z5550,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2812 u39 39),Z6482,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z512,(R Z4006 u8 8),Z512,Z512⟩,⟨Z1382,Z5019,Z1382,Z1382⟩,⟨(R u60 Z2259 60),Z5802,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3009 60),Z6658,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z696 u13 13),Z4319,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z6072 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3300,Z7022,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z7121,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4435,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5192,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z176,Z3579,Z7509,Z176⟩,⟨Z1144,(R (R (R Z4785 u8 8) u20 20) u84 84),Z1144,Z1144⟩,⟨(R u99 Z1846 99),Z5427,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2682 49),Z6382,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z391,Z3823,Z7691,Z391⟩,⟨(R u93 Z1292 93),(R (R Z4946 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2166 106),Z5612,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2850,(R Z6538 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z563 u79 79),Z4078,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1412,(R (R Z5077 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z5960,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3072 60),Z6696,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3388,Z7204,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z931 u84 84),Z4539,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5336 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z6182,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7539 u104 104),(R u65 Z227 65)⟩,⟨Z1172,(R Z4815 u8 8),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5463,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,Z6422,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7748,(R u65 Z447 65)⟩,⟨Z1328,Z4967,Z1328,Z1328⟩,⟨(R u106 Z2185 106),Z5698,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2884,(R Z6602 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,⟨(R Z1462 u124 124),Z5104,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),Z6004,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z6829,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7314,(R u65 Z66 65)⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨(R Z1733 u42 42),(R (R Z5362 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2558 113),Z6240,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3716,Z7559,Z281⟩,⟨Z1200,(R Z4862 u8 8),Z1200,Z1200⟩,⟨Z1968,Z5510,Z1968,Z1968⟩,⟨Z2781,Z6454,Z2781,Z2781⟩⟩,⟨⟨(R u106 Z495 106),(R Z3974 u8 8),Z7835,(R u106 Z495 106)⟩,⟨Z1356,Z5000,Z1356,Z1356⟩,⟨(R u99 Z2229 99),Z5752,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u106 Z2978 106),Z6634,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4274 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5127,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6038,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3243,Z6876,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3531,(R Z7397 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1114,(R Z4745 u8 8),Z1114,Z1114⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5388 u20 20) u84 84),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6291 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z298,Z3763,(R Z7663 u104 104),Z298⟩,⟨Z1241,Z4909,Z1241,Z1241⟩,⟨Z2047,Z5573,Z2047,Z2047⟩,⟨Z2822,(R Z6490 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u15 Z519 15),(R Z4015 u8 8),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5027,Z1390,Z1390⟩,⟨(R u106 Z2269 106),Z5810,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3044,Z6666,Z3044,Z3044⟩⟩,⟨⟨(R Z720 u80 80),Z4334,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z5152,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2444 16),Z6080,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3310,Z7055,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7148 u104 104),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6142,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3591,(R Z7514 u104 104),Z185⟩,⟨Z1148,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1148,Z1148⟩,⟨(R u99 Z1853 99),Z5439,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2719 113),Z6390,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3829,(R Z7707 u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1307,(R (R Z4951 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u106 Z2173 106),Z5639,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2859,Z6546,Z2859,Z2859⟩⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,⟨(R u60 Z1420 60),(R (R Z5083 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),Z5976,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6712 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R Z7240 u104 104),(R u1 Z38 1)⟩,⟨Z936,Z4571,Z936,Z936⟩,⟨Z1647,(R (R Z5341 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u49 Z2530 49),Z6194,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3652,(R Z7543 u104 104),Z247⟩,⟨Z1181,(R Z4828 u8 8),Z1181,Z1181⟩,⟨Z1936,Z5471,Z1936,Z1936⟩,⟨Z2769,Z6430,Z2769,Z2769⟩⟩,⟨⟨Z462,Z3875,(R Z7797 u104 104),Z462⟩,⟨Z1333,Z4977,Z1333,Z1333⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨(R Z2891 u104 104),(R Z6610 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z585,Z4167,Z585,Z585⟩,⟨(R u29 Z1469 29),Z5110,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3198,Z6837,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z7328,(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4707,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u42 42),(R (R Z5368 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2577 49),Z6256,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3724,Z7576,Z286⟩,⟨Z1210,(R Z4867 u8 8),Z1210,Z1210⟩,⟨(R Z1974 u104 104),Z5526,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,Z6466,Z2785,Z2785⟩⟩,⟨⟨Z499,(R (R (R Z3985 u8 8) u20 20) u84 84),(R Z7848 u64 64),Z499⟩,⟨Z1360,Z5006,Z1360,Z1360⟩,⟨(R u99 Z2235 99),Z5760,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2990,Z6644,Z2990,Z2990⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4294 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z5133,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6052,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3260,Z6948,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7493 u104 104),(R u65 Z128 65)⟩,⟨Z1120,(R (R (R Z4752 u8 8) u20 20) u84 84),Z1120,Z1120⟩,⟨Z1829,(R (R Z5406 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u60 Z2633 60),Z6356,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3774,Z7674,(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1248 u84 84),Z4915,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5582,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2829 103),(R Z6504 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4034 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2275,Z5855,Z2275,Z2275⟩,⟨(R Z3049 u124 124),Z6674,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4351,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1527 93),Z5159,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6088,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3314,Z7083,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3370,(R Z7162 u64 64),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4494,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6152,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3613,Z7520,(R Z191 u84 84)⟩,⟨Z1155,(R (R (R Z4797 u8 8) u20 20) u84 84),Z1155,Z1155⟩,⟨Z1860,Z5449,Z1860,Z1860⟩,⟨Z2734,(R Z6398 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z7725,(R u1 Z408 1)⟩,⟨Z1315,Z4956,Z1315,Z1315⟩,⟨(R u106 Z2177 106),Z5649,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2866 u64 64),Z6554,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4115,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1429 60),Z5088,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),Z5984,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6763 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3425,(R Z7286 u64 64),(R u1 Z42 1)⟩,⟨(R Z959 u20 20),Z4601,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5347 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3672,Z7548,Z267⟩,⟨Z1187,(R Z4845 u8 8),Z1187,Z1187⟩,⟨Z1943,Z5477,Z1943,Z1943⟩,⟨Z2773,Z6438,Z2773,Z2773⟩⟩,⟨⟨(R Z481 u42 42),Z3879,(R Z7806 u104 104),(R Z481 u42 42)⟩,⟨Z1346,Z4982,Z1346,Z1346⟩,⟨Z2212,Z5721,Z2212,Z2212⟩,⟨Z2916,(R Z6618 u104 104),Z2916,Z2916⟩⟩,⟨⟨Z595,Z4175,Z595,Z595⟩,⟨(R u29 Z1477 29),Z5115,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6020,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3208,Z6842,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R Z7342 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1753 106),(R (R Z5373 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2590 49),Z6270,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3735,Z7625,Z290⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4875 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5540,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2796,Z6474,Z2796,Z2796⟩⟩,⟨⟨(R u106 Z503 106),(R Z3994 u8 8),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1370,Z5011,Z1370,Z1370⟩,⟨(R u60 Z2248 60),Z5782,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3000 60),(R Z6651 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4310 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5139,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6060,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,Z6953,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3550,Z7499,(R (R Z162 u8 8) u20 20)⟩,⟨Z1133,(R Z4757 u8 8),Z1133,Z1133⟩,⟨Z1833,(R (R Z5411 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2660,Z6364,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z333 103),Z3799,Z7679,(R u103 Z333 103)⟩,⟨(R Z1252 u84 84),Z4920,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u45 Z2096 45),Z5589,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2833 103),Z6514,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,⟨Z1401,Z5050,Z1401,Z1401⟩,⟨(R u106 Z2283 106),Z5865,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u60 Z3055 60),Z6682,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4367,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1531 93),Z5164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6096,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,Z7088,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R Z7099 u104 104),(R u1 Z5 1)⟩,⟨(R u16 Z796 16),Z4406,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1536 93),Z5186,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3574,Z7506,(R (R Z167 u8 8) u20 20)⟩,⟨Z1140,(R Z4766 u8 8),Z1140,Z1140⟩,⟨Z1838,Z5422,Z1838,Z1838⟩,⟨(R (R Z2679 u84 84) u124 124),Z6376,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z380,Z3818,(R Z7686 u64 64),Z380⟩,⟨(R u93 Z1281 93),(R (R Z4941 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5603,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2844,Z6524,Z2844,Z2844⟩⟩,⟨⟨(R Z560 u79 79),Z4071,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1409,(R (R Z5074 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3066 60),Z6690,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z7183,(R u65 Z28 65)⟩,⟨Z927,Z4531,Z927,Z927⟩,⟨(R u93 Z1594 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6170,Z2522,Z2522⟩⟩,⟨⟨(R Z218 u13 13),Z3620,Z7527,(R Z218 u13 13)⟩,⟨Z1167,(R Z4804 u8 8),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5459,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z6412,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R Z7741 u104 104),(R u65 Z434 65)⟩,⟨Z1323,Z4964,Z1323,Z1323⟩,⟨(R u106 Z2182 106),Z5676,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2875,Z6564,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z577 16),Z4139,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,Z5098,Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R Z5998 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z6778 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z7310,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4675,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5358 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6224,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z3691,Z7554,Z275⟩,⟨Z1197,(R Z4857 u8 8),Z1197,Z1197⟩,⟨Z1949,Z5502,Z1949,Z1949⟩,⟨Z2778,(R Z6448 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u106 Z489 106),Z3884,(R Z7826 u64 64),(R u106 Z489 106)⟩,⟨Z1353,Z4991,Z1353,Z1353⟩,⟨(R u99 Z2223 99),Z5745,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2946,(R (R Z6628 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z606,(R (R Z4262 u20 20) u84 84),Z606,Z606⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6030,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3235 u64 64),Z6863,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7390,(R u65 Z115 65)⟩,⟨Z1107,(R Z4740 u8 8),Z1107,Z1107⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5381 u20 20) u84 84),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2612 113),Z6280,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z295,Z3758,(R Z7651 u64 64),Z295⟩,⟨Z1235,Z4906,Z1235,Z1235⟩,⟨Z2041,Z5554,Z2041,Z2041⟩,⟨(R Z2813 u39 39),Z6484,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4007 u8 8),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1383,Z5020,Z1383,Z1383⟩,⟨(R u60 Z2261 60),Z5803,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z714,Z4327,Z714,Z714⟩,⟨(R u29 Z1504 29),Z5147,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6074,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3304,Z7029,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,Z7122,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6132,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3582,Z7510,Z178⟩,⟨Z1145,(R (R (R Z4786 u8 8) u20 20) u84 84),Z1145,Z1145⟩,⟨(R u99 Z1847 99),Z5432,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2708 113),Z6384,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3825,Z7695,(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z4947 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2170 106),Z5620,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2852,(R Z6540 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z564 u79 79),Z4079,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,(R (R Z5078 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5962,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6704,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3390,(R Z7207 u104 104),Z35⟩,⟨(R Z932 u84 84),Z4547,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1639,(R (R Z5338 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7540 u104 104),(R u65 Z232 65)⟩,⟨Z1175,(R Z4816 u8 8),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5464,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,Z6424,Z2763,Z2763⟩⟩,⟨⟨Z455,Z3868,Z7754,Z455⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨(R u106 Z2186 106),Z5701,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2887 u104 104),(R Z6604 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 Z582 16),Z4147,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5105,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨Z3183,(R Z6831 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,Z7317,(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z4694,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1734 u42 42),(R (R Z5363 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2574,Z6242,Z2574,Z2574⟩⟩,⟨⟨Z282,Z3718,Z7564,Z282⟩,⟨Z1201,(R Z4863 u8 8),Z1201,Z1201⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨Z2782,Z6456,Z2782,Z2782⟩⟩,⟨⟨Z496,(R Z3975 u8 8),(R Z7836 u64 64),Z496⟩,⟨Z1357,Z5001,Z1357,Z1357⟩,⟨(R u99 Z2230 99),Z5756,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2979,Z6636,Z2979,Z2979⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4278 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z5128,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6046,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3246,(R Z6883 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,Z7489,(R u65 Z125 65)⟩,⟨Z1117,(R Z4747 u8 8),Z1117,Z1117⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5389 u20 20) u84 84),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z299,Z3765,(R (R Z7666 u64 64) u104 104),Z299⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨(R Z2051 u39 39),Z5576,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2823 103),(R Z6492 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4027 u8 8),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1391,Z5028,Z1391,Z1391⟩,⟨(R u106 Z2270 106),Z5812,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3046 u124 124),Z6668,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4335,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z5153,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2448 16),Z6082,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R Z3311 u124 124),Z7056,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z7152,(R u1 Z18 1)⟩,⟨Z883,Z4463,Z883,Z883⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5318 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3593,Z7515,(R Z188 u84 84)⟩,⟨Z1149,(R (R (R Z4793 u8 8) u20 20) u84 84),Z1149,Z1149⟩,⟨(R u99 Z1854 99),Z5441,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2720 113),Z6392,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3830,(R Z7710 u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1309,Z4952,Z1309,Z1309⟩,⟨(R u106 Z2174 106),Z5643,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2861 u64 64),Z6548,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z569,Z4102,Z569,Z569⟩,⟨(R u60 Z1423 60),(R (R Z5084 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6753,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7241,(R u1 Z39 1)⟩,⟨Z953,Z4583,Z953,Z953⟩,⟨Z1650,(R (R Z5342 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u49 Z2531 49),(R Z6202 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3653,(R Z7544 u104 104),Z255⟩,⟨Z1183,(R Z4833 u8 8),Z1183,Z1183⟩,⟨Z1937,Z5472,Z1937,Z1937⟩,⟨Z2770,Z6432,Z2770,Z2770⟩⟩,⟨⟨Z465,Z3876,(R Z7801 u104 104),Z465⟩,⟨Z1335,Z4978,Z1335,Z1335⟩,⟨Z2199,Z5712,Z2199,Z2199⟩,⟨(R Z2892 u104 104),(R Z6612 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z589,Z4170,Z589,Z589⟩,⟨(R u29 Z1470 29),Z5111,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3199,(R Z6838 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,Z7330,(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4719,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z1749 106),(R (R Z5369 u20 20) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),(R Z6262 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z3726,Z7585,Z287⟩,⟨Z1216,(R Z4870 u8 8),Z1216,Z1216⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨Z2786,Z6468,Z2786,Z2786⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z3986 u8 8) u20 20) u84 84),(R Z7851 u64 64),(R u106 Z500 106)⟩,⟨Z1362,Z5007,Z1362,Z1362⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨(R u106 Z2991 106),Z6646,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4295 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),Z5134,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6054,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z6949,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3545,Z7494,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1121,(R Z4753 u8 8),Z1121,Z1121⟩,⟨Z1830,(R (R Z5407 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u60 Z2636 60),Z6358,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z329,Z3793,Z7676,Z329⟩,⟨(R Z1249 u84 84),Z4916,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5583,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),Z6508,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z536,(R Z4046 u8 8),Z536,Z536⟩,⟨Z1395,Z5046,Z1395,Z1395⟩,⟨Z2277,Z5856,Z2277,Z2277⟩,⟨(R Z3050 u124 124),Z6676,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4354,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1528 93),Z5160,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,Z6090,Z2467,Z2467⟩,⟨(R Z3315 u124 124),Z7084,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7165,(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4495,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3615,(R Z7521 u64 64),(R Z192 u84 84)⟩,⟨Z1157,(R (R (R Z4798 u8 8) u20 20) u84 84),Z1157,Z1157⟩,⟨Z1864,Z5450,Z1864,Z1864⟩,⟨Z2737,Z6402,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R Z7726 u64 64),(R u1 Z415 1)⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R u106 Z2178 106),Z5658,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2867,Z6556,Z2867,Z2867⟩⟩,⟨⟨Z573,Z4119,Z573,Z573⟩,⟨(R u60 Z1432 60),Z5091,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z5986,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6769,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R Z7289 u64 64),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),Z4603,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),(R (R Z5350 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3675,Z7549,(R Z268 u8 8)⟩,⟨Z1191,(R Z4849 u8 8),Z1191,Z1191⟩,⟨Z1945,Z5480,Z1945,Z1945⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z7808 u104 104),(R Z483 u42 42)⟩,⟨Z1347,Z4986,Z1347,Z1347⟩,⟨(R Z2213 u35 35),Z5723,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u113 Z2921 113),(R Z6620 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,Z4183,Z599,Z599⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5116,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),Z6022,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z6846,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z7345 u104 104),(R u1 Z91 1)⟩,⟨Z1091,(R Z4736 u8 8),Z1091,Z1091⟩,⟨(R u106 Z1756 106),(R (R Z5376 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2602 113),Z6272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3737,Z7638,Z291⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4889 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5542,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2808 u39 39),Z6476,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u106 Z504 106),(R Z3998 u8 8),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1374,Z5015,Z1374,Z1374⟩,⟨(R u60 Z2250 60),Z5784,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3003 60),(R Z6652 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5142,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6062,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3294,Z6955,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3563,Z7501,(R Z163 u8 8)⟩,⟨Z1134,(R Z4758 u8 8),Z1134,Z1134⟩,⟨Z1834,(R (R Z5413 u20 20) u84 84),Z1834,Z1834⟩,⟨(R Z2675 u124 124),(R Z6370 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3800,Z7680,(R u103 Z336 103)⟩,⟨(R Z1253 u84 84),(R (R Z4937 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5593,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2835,Z6516,Z2835,Z2835⟩⟩,⟨⟨Z547,(R (R Z4058 u20 20) u84 84),Z547,Z547⟩,⟨Z1404,Z5052,Z1404,Z1404⟩,⟨Z2286,Z5868,Z2286,Z2286⟩,⟨(R u60 Z3056 60),Z6683,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4382,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1532 93),Z5179,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6098 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R Z7110 u104 104),(R u1 Z8 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4422,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1553,Z5188,Z1553,Z1553⟩,⟨(R u49 Z2493 49),Z6122,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z172,Z3575,Z7507,Z172⟩,⟨Z1142,(R Z4767 u8 8),Z1142,Z1142⟩,⟨(R Z1839 u35 35),Z5425,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6378,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z382,Z3820,(R Z7687 u64 64),Z382⟩,⟨(R u93 Z1286 93),(R (R Z4942 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2164 106),Z5604,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2846,Z6528,Z2846,Z2846⟩⟩,⟨⟨(R Z561 u79 79),Z4074,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1410,(R (R Z5075 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z5956,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3067 60),Z6692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,(R Z7187 u64 64),(R u65 Z29 65)⟩,⟨Z929,Z4534,Z929,Z929⟩,⟨Z1606,(R (R Z5334 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6178,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,Z7528,(R u65 Z221 65)⟩,⟨Z1169,(R Z4808 u8 8),Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6418 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R Z7742 u104 104),(R u65 Z440 65)⟩,⟨Z1325,Z4965,Z1325,Z1325⟩,⟨(R u106 Z2183 106),Z5693,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2877,(R Z6566 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z578 16),Z4142,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1451,Z5102,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6000 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z6794,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R Z7312 u104 104),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4679,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5359 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6230 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z3694,Z7555,Z276⟩,⟨Z1198,(R Z4858 u8 8),Z1198,Z1198⟩,⟨Z1950,Z5505,Z1950,Z1950⟩,⟨Z2779,Z6450,Z2779,Z2779⟩⟩,⟨⟨Z491,Z3885,(R Z7831 u64 64),Z491⟩,⟨Z1354,Z4997,Z1354,Z1354⟩,⟨(R u99 Z2224 99),Z5746,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z2950 60),Z6630,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z607,(R (R Z4266 u20 20) u84 84),Z607,Z607⟩,⟨(R u93 Z1488 93),Z5123,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6034,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3237,Z6872,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R Z7391 u64 64),(R u65 Z116 65)⟩,⟨Z1108,(R Z4741 u8 8),Z1108,Z1108⟩,⟨(R u99 Z1800 99),(R (R Z5385 u20 20) u84 84),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6286,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z296,Z3759,(R Z7661 u104 104),Z296⟩,⟨Z1236,Z4907,Z1236,Z1236⟩,⟨Z2042,Z5555,Z2042,Z2042⟩,⟨Z2815,Z6486,Z2815,Z2815⟩⟩,⟨⟨Z516,(R Z4010 u8 8),Z516,Z516⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨(R u60 Z2262 60),Z5807,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3038,Z6662,Z3038,Z3038⟩⟩,⟨⟨(R Z718 u80 80),Z4330,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6076,Z2435,Z2435⟩,⟨Z3305,(R Z7033 u64 64),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7125,(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6138 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3586,(R Z7511 u64 64),Z180⟩,⟨Z1146,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1146,Z1146⟩,⟨(R u99 Z1848 99),Z5434,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2713 113),Z6386,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3826,(R Z7705 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z4948 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2171 106),Z5621,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2853,Z6542,Z2853,Z2853⟩⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,⟨Z1416,(R (R Z5079 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6708 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3403,Z7208,(R u1 Z36 1)⟩,⟨(R Z933 u84 84),Z4551,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1641,(R (R Z5339 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u49 Z2528 49),Z6186,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7541 u104 104),(R u65 Z233 65)⟩,⟨Z1179,(R Z4826 u8 8),Z1179,Z1179⟩,⟨Z1924,Z5468,Z1924,Z1924⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨Z459,Z3873,Z7757,Z459⟩,⟨Z1330,Z4973,Z1330,Z1330⟩,⟨(R u106 Z2187 106),Z5703,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2889 u104 104),(R Z6606 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u16 Z583 16),Z4151,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5106,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z6832,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7318,(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),Z4695,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1735,(R (R Z5364 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2575,Z6246,Z2575,Z2575⟩⟩,⟨⟨Z284,Z3719,(R Z7565 u64 64),Z284⟩,⟨Z1203,(R Z4864 u8 8),Z1203,Z1203⟩,⟨(R Z1971 u104 104),Z5521,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,(R Z6462 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z497,(R Z3978 u8 8),Z7844,Z497⟩,⟨Z1358,Z5002,Z1358,Z1358⟩,⟨(R u99 Z2232 99),Z5757,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u106 Z2982 106),Z6638,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4290 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1492 93),Z5129,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6048,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z6918,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7490,(R u65 Z126 65)⟩,⟨Z1118,(R Z4749 u8 8),Z1118,Z1118⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5403 u20 20) u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6352,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z300,Z3767,(R Z7672 u64 64),Z300⟩,⟨Z1243,Z4911,Z1243,Z1243⟩,⟨(R (R Z2052 u8 8) u39 39),Z5577,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2827 103),Z6494,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4030 u8 8),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1392,Z5042,Z1392,Z1392⟩,⟨(R u106 Z2272 106),Z5813,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3047 u124 124),(R Z6670 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z722,Z4347,Z722,Z722⟩,⟨(R u29 Z1509 29),Z5155,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2450 16),Z6084,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3312 u124 124),Z7064,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7155,(R u65 Z19 65)⟩,⟨Z900,Z4467,Z900,Z900⟩,⟨(R u29 Z1568 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3594,Z7516,Z189⟩,⟨Z1152,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1152,Z1152⟩,⟨Z1858,Z5442,Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z6394,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3831,Z7721,(R (R Z405 u80 80) u104 104)⟩,⟨Z1310,Z4953,Z1310,Z1310⟩,⟨(R u106 Z2175 106),Z5646,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2862 u64 64),Z6550,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4103,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1425,(R (R Z5086 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z5980,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6757,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R Z7266 u104 104),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z4587,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z5343 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2532 49),Z6206,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z3656,(R (R Z7545 u64 64) u104 104),Z256⟩,⟨Z1184,(R Z4834 u8 8),Z1184,Z1184⟩,⟨Z1939,Z5475,Z1939,Z1939⟩,⟨Z2771,Z6434,Z2771,Z2771⟩⟩,⟨⟨Z471,Z3877,(R Z7803 u104 104),Z471⟩,⟨Z1336,Z4979,Z1336,Z1336⟩,⟨(R Z2210 u35 35),Z5715,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2893,(R Z6614 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z593,Z4171,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5113,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6016,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,(R Z6840 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7339,Z88⟩,⟨(R u93 Z1077 93),Z4731,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,(R (R Z5371 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R Z6264 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z288,Z3729,(R Z7587 u64 64),Z288⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4871 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1976 u104 104),Z5531,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,Z6470,Z2787,Z2787⟩⟩,⟨⟨(R u106 Z501 106),(R Z3990 u8 8),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1368,Z5008,Z1368,Z1368⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6648,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4298 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6056,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3263,(R Z6951 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3546,Z7495,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1124,(R Z4754 u8 8),Z1124,Z1124⟩,⟨Z1831,(R (R Z5408 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u60 Z2645 60),Z6360,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3794,(R Z7677 u64 64),(R u103 Z330 103)⟩,⟨(R Z1250 u84 84),Z4917,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2056 u8 8),Z5587,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2831,Z6510,Z2831,Z2831⟩⟩,⟨⟨Z541,(R Z4047 u8 8),Z541,Z541⟩,⟨Z1396,Z5047,Z1396,Z1396⟩,⟨(R u106 Z2279 106),Z5859,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3051,Z6678,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4362,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1529 93),Z5161,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2473,Z6092,Z2473,Z2473⟩,⟨(R Z3316 u124 124),Z7085,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7166 u64 64),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4506,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3616,(R Z7523 u104 104),(R Z193 u84 84)⟩,⟨Z1158,(R Z4799 u8 8),Z1158,Z1158⟩,⟨(R Z1870 u104 104),Z5454,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2744,Z6404,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z420 1),Z3859,Z7727,(R u1 Z420 1)⟩,⟨Z1317,Z4960,Z1317,Z1317⟩,⟨(R u106 Z2179 106),Z5659,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2868,Z6558,Z2868,Z2868⟩⟩,⟨⟨Z574,(R (R Z4126 u20 20) u84 84),Z574,Z574⟩,⟨(R Z1434 u20 20),Z5092,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2321 109),Z5988,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6771 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z7307,(R u1 Z44 1)⟩,⟨Z962,Z4607,Z962,Z962⟩,⟨(R Z1657 u80 80),(R (R Z5351 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2552 113),Z6214,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3677,Z7550,(R Z269 u8 8)⟩,⟨Z1193,(R Z4850 u8 8),Z1193,Z1193⟩,⟨Z1946,Z5494,Z1946,Z1946⟩,⟨Z2775,Z6442,Z2775,Z2775⟩⟩,⟨⟨(R Z485 u42 42),Z3881,(R Z7810 u104 104),(R Z485 u42 42)⟩,⟨Z1348,Z4987,Z1348,Z1348⟩,⟨(R Z2214 u35 35),Z5738,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u113 Z2933 113),(R Z6622 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z600,Z4187,Z600,Z600⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6024,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R Z6856 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R Z7375 u104 104),(R u1 Z99 1)⟩,⟨Z1095,(R Z4737 u8 8),Z1095,Z1095⟩,⟨(R Z1761 u97 97),(R (R Z5377 u20 20) u84 84),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),Z6274,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3739,Z7640,Z292⟩,⟨Z1229,(R Z4890 u8 8),Z1229,Z1229⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5545,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2809,Z6478,Z2809,Z2809⟩⟩,⟨⟨(R u106 Z505 106),(R Z3999 u8 8),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1377,Z5016,Z1377,Z1377⟩,⟨Z2251,Z5785,Z2251,Z2251⟩,⟨(R u60 Z3005 60),Z6654,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4315,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5143,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z6064,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3298,Z6957,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3564,Z7502,(R (R Z164 u8 8) u20 20)⟩,⟨Z1135,(R Z4759 u8 8),Z1135,Z1135⟩,⟨Z1835,(R (R Z5414 u20 20) u84 84),Z1835,Z1835⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6371 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3811,(R Z7681 u64 64),(R u103 Z342 103)⟩,⟨Z1254,(R (R Z4938 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5594,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2840,Z6518,Z2840,Z2840⟩⟩,⟨⟨Z548,(R (R Z4059 u20 20) u84 84),Z548,Z548⟩,⟨Z1406,Z5053,Z1406,Z1406⟩,⟨(R Z2293 u124 124),Z5871,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3060 60),Z6684,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4386,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1533 93),Z5181,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6102,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3320,Z7092,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37682 ok37682)
