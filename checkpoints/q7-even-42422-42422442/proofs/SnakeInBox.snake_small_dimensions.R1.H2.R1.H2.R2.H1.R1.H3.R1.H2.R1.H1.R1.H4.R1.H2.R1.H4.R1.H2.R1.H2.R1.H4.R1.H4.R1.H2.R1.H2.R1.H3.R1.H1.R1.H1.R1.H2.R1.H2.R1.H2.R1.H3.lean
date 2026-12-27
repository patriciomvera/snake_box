import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s12848 : Store4 := (node (node (node (node (node (lf 57349) (lf 15638012103) (lf 9298276040563618382004) (lf 116559910174766)) (node (lf 122889) (lf 14295802005) (lf 3326247) (lf 136354475212896)) (node (lf 31338833174565) (lf 193520556818524) (lf 548904) (lf 8707691939896383438856)) (node (lf 136902151184567) (lf 130857723322570) (lf 95667980976156) (lf 7674728341350577111096))) (node (node (lf 11074117765) (lf 100344827939109294114947084) (lf 140204310323383) (lf 139650057355316)) (node (lf 10256777044239291965458) (lf 16711950551) (lf 3359055) (lf 1008900880973791272)) (node (lf 7046766601) (lf 7852630117) (lf 15033172035) (lf 134149546344456)) (node (lf 2072749) (lf 130307497500845) (lf 95668115193886) (lf 114362497499206))) (node (node (lf 11208417415) (lf 100949364644899552838074382) (lf 139104597410012) (lf 136352327729216)) (node (lf 1302559) (lf 6510321741) (lf 3473761) (lf 1144019866924728384)) (node (lf 925743) (lf 7986864231) (lf 864790088998453300) (lf 114358739402766)) (node (lf 614467) (lf 1144046262788374758) (lf 12080021544) (lf 614467))) (node (node (lf 42334217805837) (lf 101553901350691461298487368) (lf 3383707) (lf 14227767374)) (node (lf 352291) (lf 6510338127) (lf 3219847) (lf 7231862342004387381256)) (node (lf 65424633159703) (lf 108807751488355205487820840) (lf 1144024264971190339) (lf 8560118002699601379364)) (node (lf 1035945575462789314) (lf 132507124957392) (lf 105564659515436) (lf 1035945575462789314)))) (node (node (node (lf 1204357) (lf 15638012101) (lf 69827109511255) (lf 136351119769646)) (node (lf 663565) (lf 12618104422856248672326) (lf 3350935) (lf 138554572243056)) (node (lf 2751782921) (lf 1843423) (lf 13087637548) (lf 7674728314962298044424)) (node (lf 516139) (lf 62129722466349) (lf 109961632350236) (lf 8560226100085774745656))) (node (node (lf 13221798021) (lf 8117504253868195217548) (lf 66528440393833) (lf 116560447045686)) (node (lf 118208171532423) (lf 16711950537) (lf 3391829) (lf 1008911876090232872)) (node (lf 130303739076749) (lf 15638241445) (lf 17046683715) (lf 114358605185036)) (node (lf 4362592287) (lf 1957999) (lf 109961766567966) (lf 127557308317776))) (node (node (lf 4899282953) (lf 5436465229) (lf 14093884496544365527102) (lf 116561655005256)) (node (lf 10671546511) (lf 8389369941) (lf 3195235) (lf 5239505895649074839560)) (node (lf 925741) (lf 16577798375) (lf 918834384642531382) (lf 7674674279463350894614)) (node (lf 1613893) (lf 62129856946281) (lf 13690830888) (lf 1613893))) (node (node (lf 918828892453707914) (lf 132506252353737) (lf 3473693) (lf 16643981390)) (node (lf 810742502000967812) (lf 8523604055) (lf 3441021) (lf 8781388844198808289288)) (node (lf 135252279746710) (lf 136904835915977) (lf 136347495546947) (lf 114360215797796)) (node (lf 1035945575395639430) (lf 135256306770130) (lf 116559775957036) (lf 1035945575395639430)))) (node (node (node (lf 1204363) (lf 8560226109437932765320) (lf 136905775538359) (lf 105565196386356)) (node (lf 1220629) (lf 14430036119) (lf 3522881) (lf 139654889193596)) (node (lf 3825541157) (lf 1892581) (lf 12886237248) (lf 7674737322161552801800)) (node (lf 1581237) (lf 132507057873101) (lf 117658213859356) (lf 127555697705016))) (node (node (lf 4765048839) (lf 8707854109071898083468) (lf 16712114409) (lf 138550679928886)) (node (lf 963870386419851398) (lf 761931) (lf 3408215) (lf 8855301941074556616748)) (node (lf 15973343398) (lf 16443547845) (lf 954849988058832926) (lf 82472901722126)) (node (lf 8523341879) (lf 69826438094895) (lf 117658348077086) (lf 135253889826896))) (node (node (lf 13422895238) (lf 7583965263) (lf 17114775774) (lf 138551887888456)) (node (lf 15101075615) (lf 8389369885) (lf 3244397) (lf 7674485120582419595272)) (node (lf 3691421747) (lf 16040911047) (lf 918839882200670272) (lf 108861718052886)) (node (lf 125908377247941) (lf 7584211025) (lf 15033172008) (lf 125908377247941))) (node (node (lf 5301854223) (lf 14430150867) (lf 3408159) (lf 131955623329876)) (node (lf 8412526040113556504708) (lf 8523603999) (lf 3359103) (lf 7674593206973476683784)) (node (lf 35737953558581) (lf 136905372803273) (lf 1008923970718318659) (lf 101166210285606)) (node (lf 57729796874311) (lf 66528305913909) (lf 136350985551916) (lf 57729796874311)))) (node (node (node (lf 10000343173) (lf 1679437) (lf 136905775440055) (lf 123157382692916)) (node (lf 954862087519248530) (lf 15101255893) (lf 3293511) (lf 9371900838335818137628)) (node (lf 57728185999397) (lf 1990887) (lf 13690830915) (lf 114358336749576)) (node (lf 1482925) (lf 132507057823917) (lf 138548935098396) (lf 8560226106682844512324))) (node (node (lf 13355786375) (lf 61028197523471) (lf 1040507) (lf 116561118134336)) (node (lf 1279072873654468628) (lf 1827027) (lf 3473755) (lf 8855301942174068244526)) (node (lf 385069) (lf 1892455) (lf 1144001175226966046) (lf 7674593210272011567118)) (node (lf 1581121) (lf 132507192058031) (lf 138549069316126) (lf 1581121))) (node (node (lf 1155085) (lf 7583965261) (lf 3449251) (lf 123158993305676)) (node (lf 123158188507292) (lf 14832804045) (lf 3342711) (lf 7231799291609604079624)) (node (lf 64325255864341) (lf 15503777959) (lf 1116998268757762112) (lf 130851950936086)) (node (lf 1630279) (lf 7584161873) (lf 17046683688) (lf 1630279))) (node (node (lf 86871016292486) (lf 12544308438262509879364) (lf 3162407) (lf 131955757547606)) (node (lf 1035923583015338118) (lf 17114587351) (lf 3539327) (lf 7231952413996934955016)) (node (lf 35737953542185) (lf 1117020816129425608) (lf 1135039055815114819) (lf 8781587019075087368230)) (node (lf 44535120437257) (lf 139104933028069) (lf 100067235512366) (lf 44535120437257))))) (node (node (node (node (lf 155655) (lf 13490512009) (lf 9150688575524852891828) (lf 117659421818926)) (node (lf 5435940873) (lf 9003002017000365523092) (lf 3457325) (lf 138553498501216)) (node (lf 22542605918217) (lf 1585320401457348688) (lf 1597480) (lf 8781478916191355863048)) (node (lf 105565532897460) (lf 1941613) (lf 98966515908636) (lf 107764488110136))) (node (node (lf 13221601413) (lf 130305886871749) (lf 140204310192311) (lf 105565330604086)) (node (lf 10256777044238822162438) (lf 15101239497) (lf 3457359) (lf 1080958476085461032)) (node (lf 57728185999369) (lf 15906709733) (lf 16107044931) (lf 135249057988616)) (node (lf 2072733) (lf 9298240007368015970476) (lf 98966650126366) (lf 127556637229126))) (node (node (lf 13355901063) (lf 1712209) (lf 2089087) (lf 138551351017536)) (node (lf 10551816850382935736334) (lf 8389402717) (lf 3490145) (lf 9298113886230101524552)) (node (lf 368681) (lf 7986798631) (lf 918833285130903604) (lf 114359142055956)) (node (lf 680003) (lf 1080995317913796782) (lf 12214255656) (lf 680003))) (node (node (lf 112710479093893) (lf 123709085556937) (lf 3277079) (lf 14362001486)) (node (lf 417827) (lf 8523620447) (lf 3375485) (lf 7305649318299359805448)) (node (lf 101717107859607) (lf 108807456308923179341512744) (lf 112155421147203) (lf 8707691955289546227748)) (node (lf 963880284776317062) (lf 132506990739664) (lf 109962706092076) (lf 963880284776317062)))) (node (node (node (lf 1138823) (lf 13490495625) (lf 69826975031351) (lf 138550143057966)) (node (lf 663561) (lf 12617996332616565440534) (lf 3375425) (lf 139654083887216)) (node (lf 7046766631) (lf 1843421) (lf 11677491246) (lf 8560172030501967134728)) (node (lf 516123) (lf 68726792233005) (lf 112160655638556) (lf 8781587028970692018232))) (node (node (lf 1105927) (lf 8707800064226900869260) (lf 13872496543863466164280) (lf 123157516910646)) (node (lf 118209782210711) (lf 136353804878024) (lf 3424597) (lf 1080969471201902632)) (node (lf 129753983254668) (lf 16443613413) (lf 954848888547205148) (lf 129751768203276)) (node (lf 8523358271) (lf 69826572574827) (lf 112160789856286) (lf 129756331606096))) (node (node (lf 9195012228) (lf 5436465225) (lf 115457101795695841518534718) (lf 117661166649416)) (node (lf 122056462221454) (lf 6241820701) (lf 3228003) (lf 7674476113383164837896)) (node (lf 532521) (lf 15638257863) (lf 100060793167926) (lf 7674728322658879438870)) (node (lf 46734412161093) (lf 62129856946257) (lf 639016) (lf 46734412161093))) (node (node (lf 918828892453707908) (lf 131956429430988) (lf 3490077) (lf 16912449614)) (node (lf 1026919682631049378) (lf 6376054815) (lf 3473789) (lf 90169080578056)) (node (lf 1107986675685179542) (lf 136905372803301) (lf 138546787237955) (lf 127554355527716)) (node (lf 44535120453701) (lf 2007157) (lf 117659287601196) (lf 44535120453701)))) (node (node (node (lf 7158066364012550996100) (lf 5302231115) (lf 140204444672231) (lf 109963242962996)) (node (lf 46732801187861) (lf 16577650839) (lf 3547567) (lf 9298077833243826683932)) (node (lf 2751766537) (lf 1925349) (lf 12885450816) (lf 8560181037701221892104)) (node (lf 1581229) (lf 139104127639757) (lf 123155772080156) (lf 7674737355146901635140))) (node (node (lf 9597689991) (lf 61028331806791) (lf 16712016057) (lf 109964048269376)) (node (lf 237595) (lf 104576584825608356753915930) (lf 3424599) (lf 1116987273641574444)) (node (lf 15973343374) (lf 16443547813) (lf 963857187447791646) (lf 7305649321597894688782)) (node (lf 4228243487) (lf 140203907735787) (lf 123155906297886) (lf 129757942218856))) (node (node (lf 13422895236) (lf 5436448841) (lf 17114710238) (lf 139651399532616)) (node (lf 15101075613) (lf 15101305045) (lf 3285391) (lf 78074452492296)) (node (lf 1482805) (lf 16040911015) (lf 105558351306816) (lf 8560226081394077073430)) (node (lf 117111747289221) (lf 62129722695761) (lf 16107044904) (lf 117111747289221))) (node (node (lf 5301985295) (lf 16309199059) (lf 3440927) (lf 138552693194836)) (node (lf 88859811120682653817520134) (lf 15101321431) (lf 3383707) (lf 8560036922513145774088)) (node (lf 35737953558569) (lf 9150666052579048063176) (lf 1080981565829988419) (lf 7305793449980110340134)) (node (lf 44535120453641) (lf 68727329169461) (lf 138550008840236) (lf 44535120453641)))) (node (node (node (lf 11074084997) (lf 59928820162573) (lf 140204310421719) (lf 131953475846196)) (node (lf 954862087519248516) (lf 14430150857) (lf 3375437) (lf 774706002561171486)) (node (lf 57727112224777) (lf 8929278100447367282850) (lf 639043) (lf 8781695088973470040072)) (node (lf 1482909) (lf 139104396091597) (lf 139648446742556) (lf 114362363281476))) (node (node (lf 10134610055) (lf 100949364644900102929465414) (lf 14020088513050675347548) (lf 117660629778496)) (node (lf 1279072873654468620) (lf 1728715) (lf 3318163) (lf 7822320306140008218676)) (node (lf 7583686701) (lf 7449944167) (lf 963865983540813870) (lf 8781397854696597929998)) (node (lf 175926223028280) (lf 140203907735727) (lf 139648580960286) (lf 175926223028280))) (node (node (lf 3020136461) (lf 6510223433) (lf 3482023) (lf 131955086458956)) (node (lf 15033958558) (lf 16980353237) (lf 3424633) (lf 7674521149379438624776)) (node (lf 64324987297813) (lf 1908841) (lf 109956397858883) (lf 6789149506826970382372)) (node (lf 47834058006599) (lf 132507192107241) (lf 95669054717996) (lf 47834058006599))) (node (node (lf 95668115988618) (lf 12544308438262509879316) (lf 3211559) (lf 138552827412566)) (node (lf 1035927981061849222) (lf 14967038111) (lf 10469531676) (lf 7305739390291907379208)) (node (lf 66524816023605) (lf 1117024664621465800) (lf 86871887822876) (lf 114360350015526)) (node (lf 57729259970569) (lf 139104933028053) (lf 105564793733166) (lf 57729259970569))))) (node (node (node (node (lf 1106053) (lf 128106595147913) (lf 9298276040562678857908) (lf 123156980039726)) (node (lf 663567) (lf 1761367) (lf 3359035) (lf 139653010145376)) (node (lf 57727112241189) (lf 193520556818512) (lf 11544059948) (lf 101164197019656)) (node (lf 136352328261814) (lf 68727060930637) (lf 100066027552796) (lf 7674737348549831868472))) (node (node (lf 11074183301) (lf 130306960629957) (lf 9372063017957968363734) (lf 109963377180726)) (node (lf 10256777044239291965446) (lf 16711950549) (lf 3178833) (lf 864786790262095912)) (node (lf 3154485291) (lf 16443580645) (lf 16643981379) (lf 7674485122781442850828)) (node (lf 4362592311) (lf 9298226494919463764140) (lf 100066161770526) (lf 130855172161606))) (node (node (lf 13356032135) (lf 44535523156041) (lf 14093884496544902529118) (lf 139650862661696)) (node (lf 10551960982613777399830) (lf 6510321693) (lf 3514795) (lf 1135043453861691470)) (node (lf 532525) (lf 6912794663) (lf 954862082686738484) (lf 134150351650836)) (node (lf 1614019) (lf 1144045712696983726) (lf 12885426216) (lf 1614019))) (node (node (lf 112711552835717) (lf 132505178579145) (lf 3375389) (lf 15033172046)) (node (lf 1351843) (lf 6510338079) (lf 3391869) (lf 8560027915313891016712)) (node (lf 135802102669479) (lf 136905372803303) (lf 116553870327875) (lf 101166076067876)) (node (lf 1035937878814244998) (lf 7986913395) (lf 112161729380396) (lf 1035937878814244998)))) (node (node (node (lf 1204359) (lf 128106595131529) (lf 113038991888536552793096246) (lf 139649654702126)) (node (lf 1543675923) (lf 12618104422856248672278) (lf 3408193) (lf 138555109113976)) (node (lf 31338833174537) (lf 1843409) (lf 12080144436) (lf 8781532959386884407304)) (node (lf 1007679) (lf 110016382146554406048989228) (lf 10469621788) (lf 114361557975096))) (node (node (lf 4764803079) (lf 8707854109071898132620) (lf 1693419988264583224) (lf 131953610063926)) (node (lf 963857191810515078) (lf 136354475966664) (lf 3539285) (lf 7084333445201925619756)) (node (lf 131403384938639) (lf 15906676933) (lf 783713201077731358) (lf 7305586271203111387150)) (node (lf 4228309039) (lf 69826572574799) (lf 10603839518) (lf 130855843250256))) (node (node (lf 109960357789828) (lf 62128917192783) (lf 140204243271902) (lf 123158724870216)) (node (lf 12953313437) (lf 8389369933) (lf 3178857) (lf 76974940848136)) (node (lf 925737) (lf 15638257831) (lf 954863182198366262) (lf 8560172038198548529174)) (node (lf 97926681079912863791333380) (lf 62129856913489) (lf 14227767336) (lf 97926681079912863791333380))) (node (node (lf 1171471) (lf 131956429430984) (lf 3522845) (lf 17046683726)) (node (lf 1026915284114751620) (lf 8523604047) (lf 3506557) (lf 6789149491433807593480)) (node (lf 135252212498582) (lf 132506789388489) (lf 139646433083459) (lf 7674674288259443916838)) (node (lf 57729259987013) (lf 68727597867093) (lf 123156845821996) (lf 57729259987013)))) (node (node (node (lf 4630585349) (lf 15772262603) (lf 140204444672215) (lf 12080234548)) (node (lf 810733704834072708) (lf 135804116066455) (lf 3195205) (lf 1116978477548552220)) (node (lf 7046766629) (lf 1990885) (lf 13087801408) (lf 108860778528776)) (node (lf 1581213) (lf 139104396091621) (lf 131951865233436) (lf 8560181070686570725444))) (node (node (lf 10134560903) (lf 44535523106831) (lf 1121531563521933496) (lf 112163071557696)) (node (lf 253979) (lf 1810643) (lf 3391835) (lf 9371900847131911159852)) (node (lf 3154485289) (lf 15369543845) (lf 1116979577060089886) (lf 8781388847497343172622)) (node (lf 8523341871) (lf 132507192090799) (lf 131951999451166) (lf 130857453863016))) (node (node (lf 9597722763) (lf 62128917192781) (lf 140204243271902) (lf 13690847308)) (node (lf 12886196380) (lf 15101305037) (lf 3482023) (lf 81372987424776)) (node (lf 31339638464533) (lf 16577781959) (lf 954868679756505152) (lf 114359276273686)) (node (lf 8412634141899923931268) (lf 7584194665) (lf 16643981352) (lf 8412634141899923931268))) (node (node (lf 43433863667727) (lf 16309215443) (lf 3473695) (lf 139652204838996)) (node (lf 127005875364007) (lf 17114603743) (lf 3473791) (lf 8781397851398063046664)) (node (lf 66524816023607) (lf 1117024664621465828) (lf 1135024762163740739) (lf 8781541983078813581350)) (node (lf 57729259986953) (lf 139104933028083) (lf 139649520484396) (lf 57729259986953)))) (node (node (node (lf 13221568645) (lf 100344827939109294114947140) (lf 140204310421687) (lf 136351522422836)) (node (lf 1237015) (lf 16711868629) (lf 3391821) (lf 864785690750451752)) (node (lf 3825541129) (lf 7852597349) (lf 14227767363) (lf 127552476479496)) (node (lf 2072757) (lf 132507057627309) (lf 10603528222) (lf 127556503011396))) (node (node (lf 11208351879) (lf 100948774286038799349235726) (lf 1711436586065756252) (lf 123158187999296)) (node (lf 10478164980977407000588) (lf 122060556353738) (lf 3375457) (lf 9298059832039456702516)) (node (lf 385065) (lf 7986815079) (lf 1008901980485607470) (lf 7674674275065304383502)) (node (lf 565315) (lf 140203773485231) (lf 11543085096) (lf 565315))) (node (node (lf 5167620109) (lf 7583965257) (lf 3514795) (lf 138552156323916)) (node (lf 15033958556) (lf 16980353229) (lf 3449251) (lf 8559964864919107715080)) (node (lf 12416622757) (lf 66528037642313) (lf 954873077803057219) (lf 8560036937906308562980)) (node (lf 98531217785703672605851654) (lf 132507124990184) (lf 98967589650476) (lf 98531217785703672605851654))) (node (node (lf 95668115988614) (lf 14295916741) (lf 3260711) (lf 139652339056726)) (node (lf 8486322024707295297670) (lf 17114587295) (lf 10603749406) (lf 7674674271766769500168)) (node (lf 66524279119913) (lf 1117024664621449416) (lf 10469310492) (lf 127554489745446)) (node (lf 57729796874249) (lf 136905641205973) (lf 112161863598126) (lf 57729796874249))))) (node (node (node (node (lf 1138821) (lf 14027399365) (lf 2023543) (lf 131953073193006)) (node (lf 106505) (lf 65426780905495) (lf 3506491) (lf 136355548954736)) (node (lf 3825541159) (lf 193520556802128) (lf 11543273516) (lf 7305793433487435923464)) (node (lf 136352328261812) (lf 68727060930605) (lf 105563585773596) (lf 108863999754296))) (node (node (lf 13221666949) (lf 8707854109071898132676) (lf 2039929) (lf 12214452278)) (node (lf 118208171532435) (lf 16711852233) (lf 3211601) (lf 1008901980485435432)) (node (lf 11068532857727317475340) (lf 15638241477) (lf 16912449603) (lf 82472767504396)) (node (lf 4362592303) (lf 9298240007367613317292) (lf 105563719991326) (lf 135253218738246))) (node (node (lf 7305658333200028598407) (lf 53331750412365) (lf 14093884496544902398014) (lf 13422411848)) (node (lf 10551960982613777399822) (lf 6241820749) (lf 3539297) (lf 13288562758)) (node (lf 7583834157) (lf 16040927463) (lf 963869282075697204) (lf 91269531746326)) (node (lf 1630403) (lf 1974385) (lf 13422362664) (lf 1630403))) (node (node (lf 774704907278172292) (lf 132506252353741) (lf 3391773) (lf 16107044942)) (node (lf 1368227) (lf 6376054863) (lf 3416479) (lf 8707601867903835865096)) (node (lf 135252279746726) (lf 132506789404873) (lf 117653516173379) (lf 8781541981979301953572)) (node (lf 8486466154191170060422) (lf 16577896691) (lf 11543363628) (lf 8486466154191170060422)))) (node (node (node (lf 1597575) (lf 15638012041) (lf 140204444672243) (lf 100067638165556)) (node (lf 115458788458643) (lf 16577650887) (lf 3506497) (lf 139654620758136)) (node (lf 57727112241161) (lf 106994141370981130044981282) (lf 12214362166) (lf 107761266884616)) (node (lf 11585104751532353863706) (lf 139104396091627) (lf 116558702215196) (lf 8781695115361749106744))) (node (node (lf 2617434119) (lf 8707854107422429315212) (lf 16712130793) (lf 136351656640566)) (node (lf 963870386419851410) (lf 778333) (lf 3359063) (lf 8265006130714777223212)) (node (lf 11745411214) (lf 15906676901) (lf 900806791725080606) (lf 7674521152677973508110)) (node (lf 4228309023) (lf 69826438324303) (lf 116558836432926) (lf 134154378182736))) (node (node (lf 109960357789828) (lf 6510223439) (lf 17114775790) (lf 136352864600136)) (node (lf 15100797085) (lf 6241755165) (lf 3211625) (lf 6789041405042750504968)) (node (lf 925761) (lf 16577847527) (lf 963870381587324982) (lf 107762206408726)) (node (lf 125907840344261) (lf 7584211049) (lf 14362001448) (lf 125907840344261))) (node (node (lf 3154370575) (lf 5839167571) (lf 3359007) (lf 123159530176596)) (node (lf 1026919682161262724) (lf 6375989279) (lf 3539325) (lf 7305658325498614562824)) (node (lf 1515577) (lf 136904835899593) (lf 1135023662652096579) (lf 8560118003799113007142)) (node (lf 40136939708425) (lf 68727597867061) (lf 131952938975276) (lf 40136939708425)))) (node (node (node (lf 9463472261) (lf 13758980235) (lf 140204444672183) (lf 116560312827956)) (node (lf 954848892909928580) (lf 9076798001593970114710) (lf 3162439) (lf 9298113862040845713436)) (node (lf 31338833158153) (lf 1925351) (lf 13422362691) (lf 8560226073697495678984)) (node (lf 2072769) (lf 132507057823949) (lf 136349911810076) (lf 108864805060676))) (node (node (lf 11208302727) (lf 61028331806735) (lf 1024123) (lf 12885540928)) (node (lf 1286173) (lf 1810635) (lf 3440987) (lf 8265006131814288850990)) (node (lf 4362461229) (lf 9003074085041038983332) (lf 1134993975838007326) (lf 7305658328797149446158)) (node (lf 8523341855) (lf 140203907735783) (lf 136350046027806) (lf 130857722298476))) (node (node (lf 13624254603) (lf 6510223437) (lf 3416479) (lf 117661435084876)) (node (lf 15033680028) (lf 16980386013) (lf 3252619) (lf 6789077433839769534472)) (node (lf 64325255864357) (lf 16577781927) (lf 963875879145463872) (lf 127553416003606)) (node (lf 8412670170696942895236) (lf 7584194641) (lf 16912449576) (lf 8412670170696942895236))) (node (node (lf 96217938911367) (lf 16309182611) (lf 3490079) (lf 123159664394326)) (node (lf 1035927981531652258) (lf 15101321375) (lf 3506559) (lf 91268592222216)) (node (lf 66524279136297) (lf 1080992019110461640) (lf 1135030259721961539) (lf 8560226090190170095654)) (node (lf 57729796874309) (lf 136905641320661) (lf 98967723868206) (lf 57729796874309)))) (node (node (node (lf 10000375941) (lf 100344237589254090412032012) (lf 140204310323415) (lf 138550545711156)) (node (lf 47832447049751) (lf 15101255881) (lf 3457357) (lf 94563234840616)) (node (lf 7046897705) (lf 7047258181) (lf 14362001475) (lf 130851011411976)) (node (lf 1417373) (lf 139104127590605) (lf 94568603549726) (lf 8560226107782356140102))) (node (node (lf 13355835527) (lf 100949364644900102929465358) (lf 1711436586065690716) (lf 131954281152576)) (node (lf 10537312397) (lf 6510321749) (lf 3408225) (lf 1080969471202017344)) (node (lf 532527) (lf 7047274567) (lf 1135002771931029550) (lf 8560181040999756775438)) (node (lf 581699) (lf 140203773452463) (lf 11677319208) (lf 581699))) (node (node (lf 5167751181) (lf 7584096337) (lf 3547567) (lf 139651667968076)) (node (lf 319523) (lf 6510338135) (lf 3187075) (lf 82472499068936)) (node (lf 1098979476296204436) (lf 62129453998121) (lf 1135017065582231619) (lf 91270471270436)) (node (lf 98531217821735768159698950) (lf 132507124990160) (lf 100067101294636) (lf 98531217821735768159698950))) (node (node (lf 122893) (lf 16443416773) (lf 3309863) (lf 131956428636256)) (node (lf 2751782949) (lf 1843297) (lf 1335336) (lf 8560117987306438590472)) (node (lf 66524816023593) (lf 16040960235) (lf 94568469331996) (lf 7305793459875714990136)) (node (lf 128106595147973) (lf 9298276040563618513108) (lf 11677581358) (lf 128106595147973))))))
set_option maxRecDepth 524288 in
private def p12848 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ea1c8c391072e0c6a054c2c30f8e10fa053c0a70152004a1c7c395071e0c6a201c3190622100a41ac2c50f3d20ce162879f0faa0c02418c24f05c220be162879f105b1f54181479f80b602ea136c26d02591e663cc871703de1e7a415c1eb03f21bea414c41505f21142259c2c10fb212ca413c3bb08a51b0e1f783f10d8520961618492904706dc1788448858f0b1c1f9846d09de207a410c2cd087d10b6204842d09211fa603687e881d70cbc075481f87160b3421d481d859a12ca40dc3bb0ff108861098220902b0ba440a44478356111a40cc3f30879205e15d822c895b11b425648158812111a409c213047d1aee1f683ef0d75204627a823e901f0d540f0480d85da084c251480b8f7e124a251c449094608fa404c2c907da10f2403c3ed092112ae25582788ff7102c22347f582a20dca199c333043d0b1e1638061012602f21bbc7d1068e0dda07bc34d01ed0cce24f846881d30ccc0754025804a03a21ffc45b0479010e02181e28037006c07640fd833a0ffa064c03d01f900ee01d80c88fc70bf422847db85ea1142235c03f08d51f260fa85c68e6700f439943818652136a19ac33507011cd619a80290e691f0e2588288870300a40eb437d842a0e021b1c1cd06fa0d8a3b3c32901d91d8600d804c8eb7006c095473581de066407642b7866a03ba0f2c03903c908c600d804a845700cc026412d84560adc11840fd825a0d4c07e4733825a039a30ec301091212fa279c7d109b50c8e1a3832307b60dd2273c32306e9137e17f80d685af0b5c22044d786a21f7226ac2d5044d1316262876102161d6a269c03903c50cfe17e80ca83bb0cfc0ee44cb89961ccc11b8766899708d41198734898b047c083875c81cf0d4c07341e786b2079a261c1b90c3912ce21b84b2888b0ba422244bb864e137a25cc7db0fc502e605980b8818702d406140c7816a031a05dc0b3017502f605980bc818b02d4062444b8872112a223c439088d12de21b87c2892710dc3e4443d886e10f20efc1bf03bd10fe21b843e889310e4224446d892611b225ac4c50985127e26a849e8913139c244449d89ce1272187c4cb061d0ace25b82b2895312e41594489896a0aca243c35103c1121601884ba81e3071c3fd40e581ca03c207cc2ef0fe9039e07380f881ef039c07b40ef81ca03ba075c0e501d503b607280ec83cf071c0f340e981ca03a20b1c04102c507560e281d4812b0254008c01100cd11ae1a887e4831f11ac0c784c5090d02c61aa80b08903139c254440d808a135a14ac2e3052900b6016808d02c20a1c26984ba804f0c9c01340c9819202b2013c281004d0dce2798485031d08161a5837283cb071c1a5820503c90f0e20684890901006600c804a83af07140eb431386260f0a00bc0170095138600b804c893302fc06a447f88fe12621b9c32706e51366207831a8913122426c44c989c2132418740fb81ce03ea402c34b03fe200e193837886e707fc1b9480186fe0f0a013c1c5004d0cc6233847081e7037c1a1816101e5009e01383308977037c1a280f282c70d340b143318412075a007c005001e0cc413f81d688ff12ec23f47df808a1f7a3ffc005015907860e381e089a7028c23e846389a6118a3fec20f00a11fee01f81e481630a3c0f040af8162003405747f9882e113a30ec17908011016072802101d1100630e817f0c210e9e202831508010e8e1d383130745133613182d50461120e26a848284b3096433382490cb5096612c82510ca903c619a80f080ab0154033427384e60fa20eec1bf03b912960738353063511e623c84cc892f125c25247ef801a1fba26ec27909d212ae26e84aa89cb0714105801d03ad137e104837289b70d1c1ba445789ca115c25f8300885b13a4216845988b2136a0e6c1bd0399125e26f849680d70bf4229406980d2001c03547f785f2108c22847f5816a06cc03a80c68fe7103c22844458872102422244b3871610fa239c4c3098a123a146c2f508a5026e1468099896611ca029c0990012026a028c053000a01420f4c04303d10ae6207845105720fa214ac303089213c425e41e9838e0a541aa81e882c7039c0b180fa8fe3065406b47ef802201e23f6c2d90459075619a802903a91fae1a587e483c7071c0f147e5838e07923efc1c70fc911be3ef846e8fd30ea409947e7847a13d622d847488c31184237443b886e10ea251c4f509450f061bf83c08fcb0d640f240fd81ce03f23f1c5a7019e161a3f0c0b701b91f7e27984bc8fbb071c0f447db81a2034c2bd47d98fa60c0a26bc1c706b207a2114c2d504c608a2250c4f30941134626b84d087cf0f9c1ff47d785aa08a224ac4e1092912be25e84f3095d1f5623384be88b7116c251446188c212f418147d38f7e12fa259c4590965133e2dd8645019a166a1bec49509c2133a1bdc37b06220df23e8c31106260f023e7c45d09d91f3627884e2892310dc24847cb886e0b443e4c3ef08791f1e3dd81ba8f8b1234233c4e708cd1f0e1688387087d1f0605982d101711eee3df848c89230b4421e447989be11e203ec0710f7501ee03d800b00f9117e22f849089eb135427a47bf89ce13923ddc4390f751ef6279846e8f770bbc05a83ad036e112406384f708ef131423b44f189e613c222ec45d08d51ee6126830785c20c0a182c215044d0abe18382af0609) (q (ReplayFast.packedGroup 6 0x1446288814b09fd056e3df846702b2056a1c7c26910bd021e17a882680ff104c207838f00f1019e03f80670da2021c392485784be093c33344a58266129409744c1859e01743e2441f886e0b24244439385be0e4a20dc41f08360c6a24bc2e50d91115e17182bf08ae071a10ec4c1043909ee165809304f507760f88261092e077220bc4170fb5212601f81e2907701e415c844f076e0e3a1c9c2bf0601048e09183929047048c41d4225824608923ffc12310ad0af609182bc8ff7048c42444a5824612923b7c1230ff510660918418814f048c053438f82460e3a1c8c12307210c6e091831a8027048c009444d85f2105422646c385860b8c44346bd82e221fa212c31108491aee36186bb0d790c1e12783068a2b10bc1bd45038b8a17540bd85c0801300243ff4123824614540a585028ec7097c157473985ea1132380c8230de604843b541238326048a373c2e30e7114262848763023a1b9a284c11102261c02091c5090286140a08cc12302321baa262c4c50222045407f876e8fb31f64249488982221da21d2c3a507bd128e0da83b100e6128a443c457087d1c1e0f881fd0e0d073e0e787688de7044c07f81150de503a6074885a82171dac085875e910b06bc384c09f013507d60fa87088983127c260447388e606ea405c24706051eee3de884e895b202c25f427b910212b413d43958f760e523bcc37107c51cee25f87bf038d1ce612b830284731cec11c82330e711cee3bc82350e7507b60fd81ec8d971b2c03048738322037215dc07105750cce02e833290db06ac0dd47ef841601421abc357084900ee3f7803a85230a44021412984aa0e14094486b873a0f7a27cc38702510b6e17282c305b504360ba887e820321b408681010dd5111e1068050873f05cc2e9404f8072013a0abc4f9088d025e3b487af02ae1e32006c00d012d0cc63e0833101890e4e03c87e307260e7a40ec34b03c10df61c9837c902b06dc40a40c3835e030a094c2c302511f163e280ba8f9f0c9c43946cb8f9e2072364c06f10d501fe040807f010a1b2a033c08b01121b22005c00b000a019a3bbc11b02061dda141c8850505073e07f81130de1071610881c5039e0c6a439c02303ad1bfe19381d68ddb21cc37f810b023e1bb237fc8730de6041c37f488583aa057a047c0af011d1a4e16182c505821a4a34bc2c3058a0afc34b476180721d82434c2df06011d9e2e185d502ea1712356c2ff01b91016082840508df04f409c869c880b1ab40a186a485b70c0c23780c6836304fc0a585be820b04fc0a285da812b0b7c144407985b60252003c007000a01e2075c1050e2d01360d8804c81d313d411f402581d203ac20280e5004a08ba1fec76710b50cde1fe83368feb0cc443446cd835a1fd2205c1ab08150296052808901161b323f4c74101021c62052c729010e1c62050c7bd09e21fa2026c2e90099000e052800301410fe644087cf038d08fe1098249047d0e7e15e82dd85ba0e7c1fc8440812b0fec220401f803e02521fbc3eb086903be19480ee84e70fdc1394325864a0a0a3e6c7cb0f9a2052441c46d09de1f2a19bc1d1066d056e3e0876502b61242440c2cb012602e243fc1a503751fa60db87e8904320fc3e78820909f06bc427487d87de219a43dc3ed10cd21e62718492856f046c3c8402980520ada0acc4670f7e1f040ac849090b31aa430c483b877a216204bc005012d0b6617881b701890aee0db883a845f0b6411782bb05051aa60cc80fb81f61742225c1430d5111262f681450c79102e27c8448809b102c2254041809a01040974877835e216a07dc1430bd90136099812f06a603ea01ac035009921d63dd849090cf219c40c47c58f8a06ea04dc26f05d6026a251c2ed09451ade0198037025d1a9e35386a9027a1ada439c11d024204243b748718e3a045437541ed83da1c4233fc5d1029a19fa42ec6f702161c7201ac03510b921be23388429047208c37b486d8ee21bdc08b875e90a7105c3f1421b859a086c21f48238dd6041438e422580d60ecc1124767866220fa27cc85309f113661dd84d90ece0d5c09847e990461fa441d423d8496076c11e486b8366031a434c06f03662142433c7cf09212196430847087170b341c5885486270c441894863829e19fa41bc2d1106e2062430c4671031215e21088568d43052c0a286a08ecf04c401e8132804300843b3403d807a03ea42fc37107c1030e04f80c28d4f052c09f86a690bb00cc19f485b80e20bbc063445585fa115242cc3bf0635215e20e831a90ab017c110c24904411f1e0d287c690a7117c0dd485185d6031a427c09f109b0bac06242278576089a410c38510412066168879e896f12dc16887cf0f3d1066208841906351fee1da83b906350a5621c829483cf06c43fd41c785922062058c1c70161011602281e681cb00a4072484b858209541814061859e01823fdc2e90ff521262088419072120fe167883e908f0b7c1628300908b0eec035409b81360312421c2d10175210617f80da907f017405d44d98776113a15ec41309b1089617e806b08a20edc26c42238446089415e4495869210bc1bc41cd892a073241ec00f0fc90cbe0458768839b0c7c0e641298fb210fa076c021065e04a4076483b85e2031a41cc2d1087d20de23684ef087d12961bf84a4872b06a40dd406180c2) (ReplayFast.packedGroup 6 0xccc2a680950a9d05c612d8123080e01e4129833310fe05c412080950a8a06742b7424184b6130c2ba41238fc602d2065c853016901fe120833280f320a412f83330a3e149c16f807900fe048c1c180cb0a45048e12980b50476214c091819d0a92154435e854284bf20a412dc0c7086e0ccc16280b30386070428f82df0c39095611d851284a7123c25a88290666031c423851e84830b7c1f840b5816a13f211dc1970a4e031c19982c5016610dc28d82e10dce12fc41640d985c2146a05ac0c706660b1406c80b5043b10dc2934205843a14a206cc0c1018e02dc102819701b108760638333058a070c0e0843901660b8c30e41e986da0f8a0dec7dd03d200fc19f416f886a0dac1f480f280c7115413882fd02de0cfa009c0630025032e0de81c10582095410e884a818f13ec063833304760b0c21c80b509fa03342898145033e141a053c2f904e2029c22a80cb02df0a5c14d846a818f0a2c27d80c702de08ee2408526834f05ec286416f8a3e14a419982b3066605bc0d384fd058608ec24984ed096a03344168552847703340cd8540834f1564066853482df149419981a702de05d4287842302d202ac27e41a78512094c17081a7091e12d4157825b0aca0a6c2ad41a785f2043422884230a95031e27d828b040a068c29480c7034e08ec4148570847710dc16188290aae02d413c41a7905215d2063c20505ee15dc2ba8415018e15e412f8763097a12840d3853708aa0ea411d856a834f08142bb80c10595031e20a82f9040a15dc0df81c1104e11343f1856b0a7e069c1d4853705c201d412084f5018d0cce102852085ef0ccc159839b0a66053c17b857287e30b842b3439b882a1f8c0dc820501b50cce102857105f219fc413813f0a790bde422813f0a7508ee0df81c105c208ea05ac1c3038202d4172861c85af0a3c36342b385ca0aca165c1a90ad6093c2b642b3816a07040e184370586122425f85108517081429084fb05160b0c159428b85160ace0d185268517081429082df03361434145851304a605e4280428b840a148421b82df0386070406684fd016a1872129c2c30315063616186d10925062e0e181c108e6062c0c6861c812b070c0df8095095e0e4a102c2050a26094c069852901a213f40cb85270516147c21b80b50fb6101c0e181bf05d613ec16884aa84a708142898253056509e6066853284a7094c0cb827901a20b2c168855f0a6e06dc1f842cb816613f421c81c303820bc424484a28567034c27d428b853209e4159855d0516092c2b2428b85320acc129819701a2034c298852b016a0b2c145856485670a8415984a904a6065c29342b389f6034c129428b838606fc0e084dd00e20bbc0c682b284a708142894245842a03ca102c2790a2e146c125820505320c3416b82f704f206fc3d0829103c600fc065420585ae033c12982450386146416a820505160e6c0ce84b108810a2e213828a840b146c1258253084e148c1ae820485af0ccc27e4205861a0812145c5470a3908160de81bf0f421e6c10287a8813302641454253848a14641ff82530a4a0a9416b8527054a033c28e84fb07f2051428681990a0d0b5e06781c30736067416b84b187d61474286827b09f5094e28d84b10496094a251c4710a590fc62b6824b0ad50cce199824b0a350cce3e1851a84a71f0c27e4245829e148c199825305ea209c0d384b109fa146c122850a876f078440783b6848b09141f84253866609e412984a28a5b14b427e44a38ac214bc2ad81ab00e2092425142538666094c29c81ab09fa137428d456d8a6e13742b545398a7215b43e1c1a909b9151e29282890a4d14b615d851a89bb01c425141a7834e06a429644ab8dce1f0a1dbc3b70e710cce26e83330955137613c82530a2d013e00e804e898706742a344b184f2145a1f8c075094509e625882a9054609e429281c30a4e14740ce850d07e209ea258c2a305521474144852484f309e4255c0cf09f50b2e16882cb0add12a629282d1037a070c40383ed09b909e613c84fc866706f40e0883f059e0cca251c1bf03820bbc3f380c6883f068c06a43ff829e148a159c3ff09510a260de81c307da0b2426e880884f302d4154829f0546147c292851d05d609e429382c9056509e617580b5038606fc20f8289096209e41658481834613ea20fc40708121f6c29442b3837a070c0e0843707da12ac15942798382070c20f8527090206f413c83f1033a1432158c4c30a050a5614a82b10945192632487d5107d1b9e0e081c309110a560da824f07620a52324c2c10dcd13fe30985890126192203fc4ff00fd1fd627f87f4883713fc20d412389fe048a0e2c4ff03891fee27f8822844b13fc112477189fe1ffa15ec4ff05791dbe27f87fa883313fc3b7439189fe1062053c4ff014d0c6e27f839081e713fc18d401389fe004a017c02f01e508f6109823c8dd7044c37b410382121baa080c1010ee21d9408187049077067c06e482d85860c1a208c25f09f10dfe1f0837f07c50fee208816885cf04ac014812c80ff01fc1fd883a83db07dc0f6423d85ce08f23fac2f908361142239c4730601045607f81150ef91f4e171882c8f8f1fd440c472582e210f63e3843c872b05ec1ca84928da31f4c43441bb90ea06ea288c2c30601141613383e286c707dc1b144ff8a2213fc0a181930a09))) (q (ReplayFast.packedGroup 6 0xdfe043814b0bb10ac60cc82b086df052c2eb436986d60e641f143638362086a13dc3f304f505ce0b9862e869f1dc43ed434582961722183c25505f317840a185c485830c1c348422b800e08aa12ac14505f103ee38485e880d301a40c980fa80d3196402f863d00d21a9c12a862b0892068412986830d0a216416686bd0e4a0fcc245866f09e2079c14e867684ab1a9c034863d0cb2017c40d868503561744350819f0332164c30c8179098101a6353863d0d02017c32c86a90c3205ec06d88450d0a06ac2608593033e1a8202fc069032e01a4160805f0c7e05142f7405f829e18d42f0838900be068c2c382cf04aa0182199c14f0b890c7e0e5863885c3161c31c80930c210b060d0806881d3140c158840102fa1902034c67f01d20b040c980690cb617941c3883705c101a60748193074601a416043078d96166a165c0d301a20b2c2d042fb80be01742bf406980d217bc36580d30b2901a61c280d300d21cac02f88210afd0b9e06885aa85c3034c2c542cb8b02182441f8417105211942fc87bb0c050b06344819304d705242f9425588d2127c110863681d309ac1608863058203a412a41a587de05ec0dd40e981d2053c32d40e9829e05142f780e90c5a105c34381a50b6a033c0cc85950c36220c41f41a5828a17bc16683950332186a074c0e90b6a069406782cb0b2903a60d2828d01d2199a160c63f029a171212ac2c105c2095405b82e70c7a12e403e863685cf053c170425585c2095c0a782550c690b8631f82db8296174a165c39f09810b06322814f0d1509ae3448257829e190a12ac8210b0d094e1dd87f909b101ce12f8073049b17940a185c8836b1794417858a80e7095c1268145049a0bfc039826b04be06d4160825305c20b6c25f849d04aa033431f838910a90956034805f0e51094e12682ff00e609ac12f81b50c6e017c06680690e51093617f807304d6097c0da85ef049a03340a785e0849b01a42bf805d0e5101ce0398255049a051417d824d84be06d417382cb0c6e094c418824d0346161a165c1b504be0b9c06080cd05960b8416d84bf08ce01842678143060d0b9e2f085e7019a0b9a17dc25f05f3052c2de42f7828615f2173c2e105b612fc233883f0afd0b2e160866d0fa60b9a129c2e105c61b02123c1470b3d06d6420818f85fe1fc2086c3b905ed02860508878820b02cc0c7879e80eb179c03a859e81af04e42f9407380e617f412f807302721792039c25700e502d612385fe815704ec3444073836a01cc12f80aa80e7041405a80cd04be043417082db097a1ef425080f901ae0be4229807304a50436160810d02721a6a05ac25f036a137c17d80b500e6179c145c58d0d9619aa05ac30f016a0b8416d8453097a0ea414540b5861e02d4165430f8272179a145c4a105150c1e324857c85ef0d9c1f042e78b1a01842f342e5859618320dac197020902d60da80b485b70b04405428b848e0a2a053c2e1014d0ac60dc82b085af00cc00b42c9863e0d8a126c6350c8612cc2f040ab8bb617fc055860a820b093408282c8859704e42fa42c98bf6097c23740ab85c212ca031c0ab0846018a090c12102121df215ec12102261daa159c7190f421ea409087c8855f0ecc3fa429b87aa1eaa14ac1190e390a2e170881283bf0d140ef42898fd2022c04286d284eb09d411140818e7a020437e40d78b76035c2d642798b4201c42ff425f83260932120c241023a097a138c3e106fe0f12037c06f00e616b212fc1070de1096e31b807d0b4d095617c8826844f0ad41134253875208fa032c06505cd093e3d483c90f5509360cf86ac84831bf4084876c847704fc0a78606843b0fbc1f68616843717ec10bc13d0b8907d63cc81ed03ea1e4a0e3c1c70ce908161b4836f01e5074e12782570ca9070e09f860083831bac3af41bf815a065c0ba41bd88320f7a0d9c2bd089d05c620787fa8007118c0014123895a0c1a086c2e508c2125a074c3a900e20bbc07440ad8cf605c405640cb85da102a03cc38d09a201e418740c780f21322056c0cb0c7602b406380d3010e03442c8867d0b62198c15d847108ce206409140ad8c76032c0868603015a03442d8806f0366034c2c882670cc601ec42d847108ce20640de85ea815b180c06985910cae02b40d983fd0cc504360868602815b03442d84011802202b2054c3e307061dbc05441bd8e820e741f187fd01161b4a0d3c2c907e610ea0c5c2690ef1032e06581758c7605c60a585ce8197032c33b40d985c2198a065c0cb01b2198c4188123832617aa086c1410cf10366066859081af093c14a40cb8fe2036a063c679029a173a05ac3b1048e2032054c3f7087501d610980f900ea0ec440840a7849a13e204ac1b3049a01d416d407f8182035a03cc07900fe0ccc2b482e1019501fe06c80c706660b1405981c3038201fc10e861c80ff036410280b50476031c19982c505c201fc2b585530512159404a854b021a05d40d2848d091e02a421e87c508ce1efc25a838307d601643e082af0122090c10d8563045e1fb40e881d3042a085c20d80a681b30ccc06c8255018e0ccc162818b033a069a065c205016a031c19982c50166070c0df81c10c3a01ac3f186c7069e0b5c0de4095840a02d421180ab00c6159203cc205105201e411d83330196048c203824102e2155404a85568483) (q (ReplayFast.packedGroup 6 0xc0425f87bf092602d42cb4129816a1662092c2f70afd018601282df106617d202ec0b5022a1a5c02e82e3060212fc263846708be018405c888100e6056440c886d0bd2064c1704061816a045402e858f016a1a5c1718301097e119c22b807280bb0454030805d08da13bc01281c70d21048e0f38584822b065c06cc0b50d59017612f80b500ba0094153406180c202d60cf8255032a067c17c40ab8ba6064c08a40a78bea02560a185d880e71664440867280c300942cd405d804a0b1415f8698804b02ac02e8025108a055202ec0dd004a186c0a7805d0c220096039805d00c202ac053882902ea02540d18225108a049c13982c305be0dac12f8153038602d41cb8025066d02d6422805d03a60c0c263845f027e02d2053c095029e0b6a04ac061105202ac17e805d012a029c413863e814f017410d409580ba05d416f819f012a10442f0409583460174321406180e6068c12f8095015603642f880610c1219a405388450d0d018602e806081b30254161818d07de06fc06c87250fee05142ef40d9812a209427684b500ba20b431b40ab80ba210204ac05d049101ce02e86ac80c304dc320405d8326017403080dd0bba052430d4061832e064c04a80731052063c06c805d10ae03341098303097e1efc233806b05fa1fcc3fd80ad05fe0184055826b04e610fc20885e9070615fc0e8884300b209b2039c25f031e01740668213024601cc0928669106217c2092c7cb07de13b443384b50bde1ee42f340738be620c433540618d26017412c8073015a0b7c18184bf08ce01840da8129015701741264095832e097c04a80cd00ba02ac09286070b0212dc2ed4125812a0554055814100ba17bc2ca80b3024a10dc02e8867106a0fbc23286870d9a0a2a055c05d04d61a2204ac19500ba06cc10b81b1015604ec2f780950bcd04ee14a813b0ccd06c630381b10c1501760ca84df108a064c02e82b10395048e10985990b2e048c2c642a78f3e220435a426d854e09b2082c12502090ac609c813d0b7906ce0d9858083d30c6c0f440f9909e189c07c85f883d307a41ef427b84de09ea14ac86501f10a2e429862c816b17ec05a86bd10a617e213cc369044902d603980d904f202d42fe42798c161f643044179872e05e20e9c1d3007909ce39d83928233052c0a2869e822f045c14a8704822f045c15b8764822f045c08c876a84d3047c08e871680c319742f980610b31092612485f2835306a40d78622822b050c2f7410b822a042a126c5ef0cce20c42ca4249828a190a122c14b0bc104ce20c8132847f0ad440b419b833621ca110c43102bd05760ae8220847b05143514221857a21c2090c12110b906f62ef81e70be90436132810d063605e40de404b806e012a06ec19105fe066c06e40ab815617ca10bc5b5042e167a10fc31b0609085e2d680a70b71084e16182c50b3107a61d980f306d60f8a0d8c5db014e17fa0aac155036206442fb41cb8bb620c42ff41b182aa06c42fd415584be06c40aa81cb0bba160c41886148397033430841b38afe04ec2ca4155832205520bcc26503d105560d8821680f30c8403c40d985be0362093c13f0c1502f605e8155024d04d6210841d063604b43f681d10489038e16e80e3026a1fec1be80f2826b0fd415c40e3862e0efc0d940e181c2038c1b9406f80de09e203ac57b013e161202fc2e905da198a01ec03d0326017a034c5a1027a167202fc03d00d2017c06981cb00ea065c09a85e50b16197440c84650f7a195415d82e6826b01d406981350afe05e40db83fd0bcd04d6069819700ea06440dc813500c211a424f821301a216e41c585ac842706dc1fe866b0c2a0b1c1528660826b16642c6838b09361ef415d84b880eb01d406980870cbe04d42fa41cb849a00f403480d3039617c42bf82cf032e17cc41f846d09de124c0c885dc839700f403481b90396065c10984b901a21b2c2dc421381a6065c0db82f707fa0a2a0e5c03d00d2017c03a80d3010e04d60cb82c081af194402485d680eb01d42f281390bf901d606b8075026a05e6068859e826b01d409c80d10b4101d617880c100ea04e40a185be80eb176c2f3824900e9035e06b813501a6065c17d805d0142210c23287bd02f203e418741798bfe21dc2fc40d781ae04d6068859f0272168206bc0d3032e017405082e501a60bec42184650f7a1fdc05682eb01ae176c07c85e681af034c17d884308da13bc40f819101a60bec42184650f7a1b2416583ef0bed028606b860a80bb15fc2c081350af900f6034805f060e06841b1808702f218d43218645059a028411e85a7019e161c31b805d107e119423484f1093e08841c181cb0c46084c1d4813102660f741b2803c842701341c341cb819e161c02e86370492084c0d08643059a20fc234849f043e08841c1823f04d218cc0e582a50c7108fe1b483df07c60ed420c8371072218cc139831e847b021c0bc8645036e0bc431a80a10c6e01c442d847508b608fc1d4838f0c6608f41c340a18342190c32080a10b4e033c2c3883f08da13bc3e582b08143068432180870c8a190416680a1056306643084179868a0ac40bc837e86df052c2e3417983420dbc0cc819f070a05e40a585c107f20e2615285cc82f315f40bc8582870b06ac2608384870f0a840ba42b186fe06ac0cf8385056213021c2c14b0af9) (ReplayFast.packedGroup 6 0x119c19888190bd2024c2ee4073854a02aa036c1970d1a0aec238846701a60a9403981910c3d01ae04a803d017202ac068826701a6198c2c681930bce00f40cb866b05a216b40db87c70f3e17fc232846d0f7a13c427782d9102a01ac334818101520dac03640b9814e052405580d100ee029c0a685bc8157064c0ac814301b901e61a083af092220e440c8078814f02ac112404187ae077201ac14d0b3900a604a8029006a010403bc19f03260352020c07701a60104043821680ef01043ed8407007a021c071841710520a940538077037206fc04dc1910172026c25c85af0b7209ec2d1409b835e027c04d40b98b0a18a4318827b0c1d026e426809b08e217a42c788610ce501de03b863b0c46169c4428638814f18b42da8679110a19c203bc2470352051c2f580fb0bbd01ae313809f0b59010641481bf082e010401e82a902f601bc03d87db0272145403585b50b5a167401280e50e7d01ae04f862d028217e2020c03d055205ec037807b105206fc20b80af0e5a009409c85cb029a199a01ac095027a094c02e4029812a029c414803d034a21140f48417055201ac05c87db090e0e842178041019201dc0cc8029039600d2014c0a7082e060c014830d0369060e0c98183098a079a020c1a5082e010419f41e9812a0694422805c834b069409ec155027a03720d2c03d014e06941338278834b034410640a7807a029c0d28158814f029c01e81a58272034410b41398fb6104c207826703d1029e02e88450272055204ac0950b76029c0674095812a17d4060819f01aa029e0c980a682fb07343d440cf810205f40d285c5028a16f406781a1033215f42eb83f90b810696040817d0296050c2f080cf034206642c3864307f218420bec1a5029604ec0d2814b0c720d8c11d80cf045e06940a582250b0e0a94043819905321904322861102ea05f41f7842c847706940a18244845f06940a1814b0bc206940a581a10c8506962e281450b7a06940d085d6834b03741c4836301ba08942e285d5010e05142ec85bd0356033c0cc857d034a1702112c1e70296053431f41e78666174a099c5cd029618e2040c83b0101035e02485d90b9615f42ce82bb03ce11c443780d680db2144426806d013a04ca10dc34f0766114a106c23b0419085e10b814b029a050c3584217842e05240a7869c842f08f435540398072005a0ebc265007902fe01781610785003605f800c818700140eb409985de09bc04f80250132030a008c09f00ea18c42fc87c70bbd002e004800b0021084e0cb8122842301440da416b901e05aa106c20d03a60504352420d83a61aaa072c35f01c907ee0fd80e48093012407241fd849603920fcc25d01c907de0fc80e483e707dc07241f183e603920f7c1f101c907b60f780e483d707ac07241db83fa03920e6c35d01c9036606c81cc800307c4000417b905205ea048c34d012105c6193817083a7052c0a6813d0d7107363c783d10f11071e1ac834d036905fe0e380e481b30f641e7878a804b076c072400181b200942538001039905de13a831a82e71d9c0bb81730c8105de0bf81770c45071e0e3882b0df207cc3bf413387f604ca0d8c1b103ad06d610881b501c9054e13e822681cb0dbc319820d0b1203940cb86511032064c2f140e581ca064430940e588ca1ef40a9821303da0304072864b109e189420b81d283db039406885a883a7085c2d4415381ca0a840a9821b041a014c07281ed0c9e065c1d381d284370a6407242178ca60aec3234213841a1624109846d09de1f2c3274213832e1942106c0e501a60dbc31941f5873a14120f6c0d309fd079e0cb841e83bb0f643d9403f807e135a0d1c123010b02140d18124810b065c3f04081810a02020e0c3150849040e0e080ff0205074e35d8744836706cc12783cb079a1eca0e5c4e10eb5071e3c0878503de1bf2075c7690eee03ac37841c38406134a0dec20906f506d60da81f503da1c1a0dac1f5036a07e40f58712836b1c2c0f9879483671edc3da83d30f5905ee0f0880f06a21ce20abc1ab02ad045609d811502f6066c09b41b1864e0cb41f1418f825a00f20c6c75d02121b920b8c20d003a075a012c02503b9056e01285b282b300942f64155804a181209fc0250cdd04ee012863c826f009430c4129804a18aa092c0250b25048e0128682822b009434040e5804a193206ec0250ba10366012826081770094332403d804a00f205cc7db02e20a32048c32906e9021601286a08103009422586ae80c30204042808b0d9d017633f802581ba018401282e300ba097c41985dc80c3017405a8582804b0094310805d80ba0454048806105c602e41628301097a12fc27884670f7e02ec12f849301b202b414e815881b3009441a81bc81770b8c419813e8173018402e8115017202b414e82e302520b0c09b40b9822a0244030812905860b8c18084bd09e202d40914091822a017405a80d9024a0b1409d818100c20b8c18084bf08ce1efc05d80b900b202440aa825f0d86124417d838307d620cc2f2822f01ca056a0aac2e31066064c2f9406180ba045406c81250276097c030829d015904ee162813b02aa0b8c18084bf0f7e124c0c98159906617c20aac25f004a1a3c43e85f482770b1409d82e3060212fc23380bb00b604fe12f85f282770094348412581b2064c05a8124826f)))) (q (q (ReplayFast.packedGroup 6 0x9c203bc07701e6087c1ba408f840201ea03cc079014d021e03d80870406026c2068120810f01fc03b834b03fe0ca40798215060a03b4065407b810e1d8403d87df0241021e03d87df0215020602182aa80f70d2c040832900f50206008837880f707943ef810280f303ac37983d9031901b60fe805780ae01942c6806d00de198406a81970cd60fe40c8861480db018c032c04b0c6e067c08c40638012035202fc0810079004e0238013007a021c1ce84048027004c02bc085019d004e049806306da0334008809b002600240b940138126018c1b680cd013602bc00881d70026011c0c28749041e022c36b404781360022009c09b00c601b4004820900ca0274043806301260db406680f706ce075c01e807701920c1410782010932035402b80f3008e017c009406d810e01ea032c06303ae08240c7406383ae0f8a02fc31504ee0314047405b8f4e1ec40f88722808b0cf41b08479005d008e02e87a88023017400884330132028405580450046016c3d4871903f6030c3cd405b80be030c02d405f83ee07cc38e405b8e1e076c3ce40458022026402e843300a201ca008c05d01420264022881d002201b2022c0110132016c0da82910022016c04c806300ca02840ba81b5008a01e4035805f0b3a027c0b585c280f3019406780d480bf0264050801100b606d402286ec80b702840e1809900220842011c0a1038500763aa81f30ead004601e8023002201740688099015606c400e807280470044055802309ca0cb402e8029014e110c3e881b28047004402e80d1013201ca008c05d013202ac19a80a106b610c40b8802700be008c0088029014e016c1d6861503f2025a011c365013202ac37f8023085e10c403c805d00ca036c1ce830681b708b411f821502dd034e06a819f060d034605080ab0132030a034c0d10ea10196050800880c701a403181fb03b61d2a021c06500de02a440e80a900ba010c036c0510075019602e80430152014403781b510920a22021c06f0012017405480510156010c0c2817300c9010e03680a900a2010c039c2b301a601cc0f8871c808701bc05480450162010c0b6407383de034a036c0a900a202ac1bd832706f20c5c1a3807301ba01b406d40dd830e06740cc83a481b703a40324073815202ac1938379068e0dec1ef827d00e6088a06cc11d02221b8206bc3d70e31019e21480668187078c0f083110185034e3d181db0e29019e1f2806681a31d3c0f5875480d31b6c36c81f30db90046034801080db01b400840cd84360042065c7d70021032626a8010818b0d3c00840bf83ea004205ec7390021021e043801081771f6c00840b9899a0042059c229002102b6179801081570a9400840a985460042050c2a10021026e14f801081330aa4008409385ea0042042c0d100210206133801080ff098c00840798616004203bc2d5002101d6074818701b10106020829b0f5101ce184801080df0a64008405d861a0042025c0d30021007e01b80e68023007c008815a80770164025401f8182036c0ca807e8023007c0558095027602140d58439002201741e3811500e60494059886d0982122c24680e108ce1efc09181bb01760bb4065806f02ad004601d829d002100ee0cd8075024a01dc01d813e80eb033403a4077842601d60cd81370276068c09f83f9024a01ce0a2819f02b101be1f28078803f021400f406d85a60a8c140827d04fe0a0a035c0cd019d01a61bd8377085e1f6a033c343017d00c601881de80cb0194382878d03e2076c3c388050f210196382878303ee1e32031c75303ee1d3202fc4330441016e3d6871f0f6a07c440e87a480b301640f581f10e1d016638a81f70f2d01360cc821680971e6c38c81ed0f41007e00f805c80770fe409b401f801610dc008819b026e007c031812902a202040668845024a055416881ad020a064c0ac401f8022110c014803d05fa114c1568179055d004600480808017048c00580a701a2021c09386428017048c0688256801302ac05c80090016021c0688068801702e4055800901a2065c005803d015602e4004813905aa06fc3ed82f504ce034c0c9803b0556004410d8191026a0e5c0e8801f0a0a054c192401181720024055803d037e064c01d83b701a2021c03d806f032e099c06980af01f20044238872d0e5e119c01280891086163201dc03d0fb6101c17a819701a2034c0dc81790546086c04d400b810e01dc0504009832e02b400480950016205427b8477057601aa005c009012a00f405c8197015603442dc80d30af616c4133800b0322168a005c2d1081200f41f787cd0f96062427184e909d613b427884590906117422283a907be0f84435838306b6167c215805b017900260358095007a02e40cb80ab01a2099c06980ad001215ec2dc85b705a2064c2cf881900b6119423684f109de002c1f083a9009a16940c080a880170dc440e802503fa014406b8710801300f405c80ab00d6025413380d300da00242cb8191057611c42338819108617c402c839d03ea04ac03280ee8013064c05580d3007a02e4068826700be0604039816902ce0024005803b0096019a039c76f085e141202fc19100e602540db80b9032e02ac056806b00be0344069809300ea027c15d88650bbd024e06284710f7e024c2c1858f0b0a01c40d380990706062a049c0c508e2) (q (ReplayFast.packedGroup 5 0x54000874f0eae076c0f786df009e1d4200ac00100421d3a000c0150002072412181f700d2079436f4015802a022c36f4015841e000600e8015000100760448726802b0f643ab4001848600743ab81c9007a086404d80010dbe06d400a80830e6200fc3ac833b059210340124001807a08643ab8243003a080c3a88001046a0b5c3984025821e1d1a010c20b0dbe081c0458754803f06fc01280568037121423f803080331f3c11f401780ba005c0238012802f004c00d8017021a02fc20240178026005c00d8011003205740c340138036005c00980728037010c00880170026006c010805f00ae007c01b808500721bfc4018007069a0d1c01981ce8073005c009802100be007c01d40378042007c02f8011002e004c01b8347100600ea01bc021003e004401b8803069a015c02f801b002e07f40e740378042007c03b80ad00ae017c00d8011002e004c01c81c70636089c01b818502ca058c14b4039839e00e40f881f702121dca01cc0390dc603fc3774039846607ac386403782fe00e406c81110ed207ac371402180220dec0108019009a061a010c011008e0dea00dc01100420dec04881bd01360044004801b03a5008602180170026017c00f83350075007e02f8209006d006e03f80170032061c0cc8013036a006c09680210205006e00b807f002606d419181308033006c03f80170026074c00c81310082007a00cc07f002e004c00f80190083024401cc113065d007e0da8735022d006e00b807f0036029c00f801906a600e4189880109b6010201cc01b00fe005c00f801906a6029c01c80bb09e60f040204039803601fc00b8013003e026c00c8353014e0d5c1de81c50646024406b8508803f029c00f83d1048209a40488888803f044408f81070dd21c6c04886f48037005c009807f0dfa1bec00d870304660f440a586be80370064399806080331bb41c08100802f005c00c80850036074a00cc0190037005c028806300720f8400f80bf02f2006c08540638072111c01b40198032005c03a806280ef004404040758096074a01bc01106ce0db403b4033899603fc11c8737046e1dd200cc09b00a1005e3f780510136002401c8019025a1adc00b40198ffa006401b80330462042a01bc12f0033006425283970742085a00cc039006e006411880510ffa010c008873300ea066403c818501ea0c6c10b407982be0cac07e4075802201d408680a6807301fc028401380f600e4009808f010e01fc049820300f1024e04d840c811f0d2c0ff80b30172085410284e6802701ec100801300f500e601c807b011e004c043807f0136103403c401380fe004c1f08351021a) (ReplayFast.packedGroup 4 0x14009871903e61c3c1ad8073002200341558335050a0a3c39187df0fca1c0437b800f00ce1c82009c00103f6076c3cd80b10f62004c41e87ae8027076c0fd879b001a0cd43b4811b00220aac14287df00ce1dea006c06f03c10016001835b00e6000419c835106b20d5405e800d03f6076c3cd87ad0ef61ec400280df021e1ebc0178095063a0f94214847b008a0eac063400d86b601cc1aa835906a20c6438c871f0dee1c8c0f983cd0e1e0014390831d0852011400981d50e0100161888319002209fc07e84028007000c38e87190022000401e801706f6005400c8715000a1f7c3f5881d0162015c07886f700560a1403787230da60584017823708fa1c7c23183db014604b4046800d0da90066001871d0022000401e80170e3207644018058802f1c6418c834d068e0d2c1a480170dee1c7c38a805b02c208cc143801a8007000403687a90006009c3a1803d000a1e8401087b100320c641a68013005a1dea00cc005002212ec00f80ad00de05dc00c829680430c9c24a401d87da1eba001c011000200ec1a580570fbe207405880f10ef60a143d8874102c200f400a802f08fa01c40014015802e0c541bc4001800201743aa400180021d3c00a801d00421d440f884470dbd008600e801500021d3c002c7eb103a001403786fe803b))) (q (q (ReplayFast.packedGroup 3 0x1600880048033001c0fc81cd0045005600a80650b19005e05b80c101a9005600180b7018203540238013800e004402e800503f205f2003c007010a003c0088640801f053c00140078006053c00340038006029a003c003014e001c025800f04b600a2007c00700961902003c0d5000e00442db400d80fa0252003c011032e064c006825100e201743a0800700aa011c11580a4801b1b1434a84b70d6500161bd8003800a064c00280090136015c0fe8003000a002404d805100be1c62001c0050012026c00881970086012c0248002800b033c06940038b7a17542eb857d10f61732000c05100ba0004001835b00e6) (ReplayFast.packedGroup 2 0x190c128801c802b0684009c009060d003e00080070012003c002809b02ea10243f18094801f015c00182510f6100360048132800b001400c80028003000401a80028003002400b80008013004c0044001802a000c006800f003602d42c380bb00120a4c000401b8006053c05a80470b0d004e001809b0025)) (q (ReplayFast.packedGroup 1 0x240038015001a002c001801300d60014054819900a60e9c10e8745029e0b82006c0110012001c0018015000a026c054800f03820f9c006814f0c6e) (ReplayFast.packedGroup 0 0x2e80010022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12848 : (runProg 6 (evenMask 217) (s12848,get4 s12848 0) p12848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12848 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u108 Z1852 108),Z2995,(R (R Z4972 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z359 8) 24),(R u108 Z2177 108),Z3506,(R (R Z5048 u12 12) u76 76)⟩,⟨Z991,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z4059 u12 12) u76 76) u84 84),Z6834⟩,⟨Z1446,(R (R Z2731 u85 85) u125 125),(R (R Z4907 u12 12) u76 76),Z7689⟩⟩,⟨⟨(R u65 Z67 65),Z1948,Z3043,(R (R Z4990 u12 12) u76 76)⟩,⟨(R Z535 u12 12),(R u108 Z2274 108),Z3680,(R Z5322 u84 84)⟩,⟨(R u24 Z1008 24),(R u49 Z2527 49),(R (R Z4103 u12 12) u76 76),(R (R Z6882 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z2779,(R (R Z4923 u12 12) u76 76),(R (R Z7775 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z128 65),Z2003,(R (R Z3205 u125 125) u128 128),(R (R Z5009 u12 12) u76 76)⟩,⟨Z724,(R u45 Z2331 45),Z3761,(R Z5731 u103 103)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u49 Z2586 49),Z4427,(R (R Z7151 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z2834 u103 103),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨Z267,Z2051,Z3341,(R (R (R Z5029 u12 12) u76 76) u103 103)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2384 45),Z3868,Z6796⟩,⟨Z1380,Z2650,Z4587,Z7516⟩,⟨(R Z1812 u103 103),(R (R Z2891 u88 88) u128 128),(R (R Z4955 u12 12) u76 76),(R Z1812 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u108 Z1858 108),Z3005,(R (R Z4976 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z369 8) 24),(R Z2210 u44 44),Z3613,(R (R Z5052 u12 12) u76 76)⟩,⟨(R u24 Z995 24),(R u108 (R u80 Z2468 80) 108),(R (R Z4064 u12 12) u76 76),Z6840⟩,⟨(R u29 Z1474 29),Z2750,(R (R Z4911 u12 12) u76 76),Z7706⟩⟩,⟨⟨(R u65 Z71 65),Z1972,Z3054,(R (R Z4995 u12 12) u76 76)⟩,⟨Z556,(R u108 Z2285 108),Z3708,(R Z5368 u84 84)⟩,⟨Z1140,(R u113 Z2552 113),(R (R Z4119 u12 12) u76 76),(R (R Z7015 u64 64) u128 128)⟩,⟨(R u29 Z1556 29),Z2787,(R (R Z4927 u12 12) u76 76),(R (R Z7807 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z160 8),(R u8 Z2034 8),(R Z3235 u64 64),(R (R Z5014 u12 12) u76 76)⟩,⟨(R u80 Z755 80),(R u45 Z2335 45),Z3767,Z6713⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u113 Z2603 113),Z4479,Z7345⟩,⟨Z1712,Z2841,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1712⟩⟩,⟨⟨(R Z297 u72 72),Z2073,Z3455,(R (R (R Z5033 u12 12) u76 76) u103 103)⟩,⟨(R Z930 u84 84),(R u45 Z2394 45),Z3876,Z6802⟩,⟨(R (R Z1409 u89 89) u95 95),Z2662,(R Z4639 u103 103),(R (R Z7545 u64 64) u128 128)⟩,⟨(R Z1817 u103 103),(R (R Z2942 u89 89) u125 125),(R (R Z4959 u12 12) u76 76),(R Z1817 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1867,Z3029,(R (R Z4980 u12 12) u76 76)⟩,⟨Z459,(R u108 Z2224 108),Z3619,(R (R Z5056 u12 12) u76 76)⟩,⟨(R u24 Z1000 24),(R u113 Z2506 113),(R (R Z4078 u12 12) u76 76),Z6848⟩,⟨(R u94 (R u93 Z1527 93) 94),Z2763,(R (R Z4915 u12 12) u76 76),(R (R Z7722 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z104 1),Z1976,(R u108 Z3092 108),(R (R Z5000 u12 12) u76 76)⟩,⟨(R Z563 u76 76),(R u45 Z2299 45),Z3718,Z5460⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u113 Z2556 113),Z4227,(R (R Z7067 u64 64) u128 128)⟩,⟨(R u29 Z1566 29),Z2807,(R (R Z4931 u12 12) u76 76),(R (R Z7817 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u8 Z2040 8),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5019 u12 12) u76 76)⟩,⟨(R u80 Z813 80),(R u45 Z2339 45),Z3813,Z6740⟩,⟨(R u29 Z1255 29),(R u113 Z2613 113),Z4519,(R (R Z7369 u64 64) u128 128)⟩,⟨Z1755,(R u24 Z2850 24),(R (R (R Z4947 u12 12) u76 76) u84 84),Z1755⟩⟩,⟨⟨(R u8 Z309 8),(R u109 Z2110 109),Z3462,(R (R Z5038 u12 12) u76 76)⟩,⟨Z934,(R u45 Z2398 45),Z3880,Z6810⟩,⟨Z1414,Z2671,Z4675,(R (R Z7587 u64 64) u128 128)⟩,⟨Z1824,Z2962,(R (R Z4963 u12 12) u76 76),Z1824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1924,Z3034,(R (R Z4986 u12 12) u76 76)⟩,⟨(R Z508 u76 76),(R u108 Z2269 108),Z3649,Z5177⟩,⟨Z1004,(R u113 Z2512 113),(R (R Z4087 u12 12) u76 76),(R (R Z6862 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z2773,(R (R Z4919 u12 12) u76 76),Z7742⟩⟩,⟨⟨(R u65 Z118 65),Z1996,(R u45 (R u29 Z3121 29) 45),(R (R Z5005 u12 12) u76 76)⟩,⟨(R (R Z694 u16 16) u30 30),(R u109 Z2318 109),Z3738,Z5538⟩,⟨(R u24 (R u8 Z1204 8) 24),Z2575,Z4251,Z7099⟩,⟨Z1606,Z2820,(R (R Z4935 u12 12) u76 76),Z1606⟩⟩,⟨⟨Z247,(R u8 Z2046 8),Z3333,(R (R Z5024 u12 12) u76 76)⟩,⟨(R u80 (R Z826 u76 76) 80),(R u109 Z2360 109),Z3857,Z6769⟩,⟨Z1323,(R u113 Z2617 113),Z4543,(R (R Z7394 u64 64) u128 128)⟩,⟨Z1765,(R u24 Z2859 24),(R (R (R Z4951 u12 12) u76 76) u84 84),Z1765⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z2157 u44 44),Z3498,(R (R Z5043 u12 12) u76 76)⟩,⟨(R Z985 u84 84),(R u109 Z2420 109),Z3886,Z6829⟩,⟨Z1424,(R Z2678 u84 84),Z4715,Z7608⟩,⟨Z1831,Z2983,(R (R Z4967 u12 12) u76 76),Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u108 Z1853 108),Z2996,(R (R Z4973 u12 12) u76 76)⟩,⟨(R u8 Z360 8),Z2187,Z3531,(R (R Z5049 u12 12) u76 76)⟩,⟨Z992,(R (R Z2459 u16 16) u64 64),(R (R (R Z4060 u12 12) u76 76) u84 84),Z6835⟩,⟨(R (R Z1460 u76 76) u84 84),Z2734,(R (R Z4908 u12 12) u76 76),(R (R Z7696 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z68 65),Z1956,Z3044,(R (R Z4991 u12 12) u76 76)⟩,⟨(R Z536 u12 12),(R u108 Z2279 108),Z3684,(R Z5323 u84 84)⟩,⟨Z1009,(R u113 Z2549 113),(R (R Z4107 u12 12) u76 76),(R (R Z6883 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z2784,(R (R Z4924 u12 12) u76 76),(R (R Z7786 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),Z2030,Z3211,(R (R Z5010 u12 12) u76 76)⟩,⟨(R Z745 u16 16),(R u45 Z2332 45),Z3762,Z5772⟩,⟨(R u24 (R u8 Z1213 8) 24),(R u49 Z2590 49),Z4435,(R (R Z7271 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z2836 u103 103),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨Z291,Z2067,Z3427,(R (R (R Z5030 u12 12) u76 76) u103 103)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2385 45),Z3873,Z6797⟩,⟨Z1394,Z2651,(R Z4591 u103 103),Z7517⟩,⟨(R Z1813 u103 103),(R (R Z2892 u88 88) u128 128),(R (R Z4956 u12 12) u76 76),(R Z1813 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u108 Z1859 108),Z3018,(R (R Z4977 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z372 8) 24),(R Z2211 u44 44),Z3614,(R (R Z5053 u12 12) u76 76)⟩,⟨(R u24 Z996 24),(R u108 (R u80 Z2474 80) 108),(R (R Z4067 u12 12) u76 76),Z6842⟩,⟨(R u29 Z1475 29),Z2754,(R (R Z4912 u12 12) u76 76),Z7708⟩⟩,⟨⟨Z88,Z1973,(R Z3074 u64 64),(R (R Z4997 u12 12) u76 76)⟩,⟨Z557,(R u108 (R Z2292 u76 76) 108),Z3710,(R Z5369 u84 84)⟩,⟨(R (R Z1144 u85 85) u88 88),(R u113 Z2553 113),Z4163,(R (R Z7030 u64 64) u128 128)⟩,⟨(R u29 Z1557 29),Z2789,(R (R Z4928 u12 12) u76 76),(R (R Z7811 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u8 Z2037 8),Z3237,(R (R Z5015 u12 12) u76 76)⟩,⟨(R (R Z776 u77 77) u95 95),(R u45 Z2336 45),Z3769,Z6723⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u113 Z2604 113),(R Z4483 u103 103),Z7354⟩,⟨Z1723,Z2843,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1723⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z2080 u72 72) u103 103),Z3456,(R (R (R Z5034 u12 12) u76 76) u103 103)⟩,⟨(R Z931 u84 84),(R u45 Z2395 45),Z3877,(R (R Z6805 u64 64) u128 128)⟩,⟨(R Z1410 u89 89),Z2665,(R Z4643 u103 103),(R (R Z7556 u64 64) u128 128)⟩,⟨Z1819,Z2946,(R (R Z4960 u12 12) u76 76),Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z1873 45),Z3030,(R (R Z4981 u12 12) u76 76)⟩,⟨Z478,(R u108 Z2225 108),Z3620,Z5163⟩,⟨(R u24 Z1001 24),(R u113 Z2507 113),(R (R Z4079 u12 12) u76 76),Z6850⟩,⟨(R u94 (R u93 Z1528 93) 94),Z2768,(R (R Z4916 u12 12) u76 76),Z7733⟩⟩,⟨⟨(R u65 Z115 65),Z1983,(R u108 Z3098 108),(R (R Z5002 u12 12) u76 76)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2312 45),Z3719,(R Z5485 u103 103)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u113 Z2557 113),Z4231,Z7086⟩,⟨(R u29 Z1567 29),Z2815,(R (R Z4932 u12 12) u76 76),(R (R Z7836 u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u8 Z2043 8),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5020 u12 12) u76 76)⟩,⟨(R u80 Z819 80),(R u109 Z2356 109),Z3823,(R (R Z6747 u64 64) u128 128)⟩,⟨Z1307,(R u113 Z2614 113),(R Z4523 u103 103),Z7371⟩,⟨Z1756,Z2852,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1756⟩⟩,⟨⟨(R u8 Z310 8),(R u109 Z2115 109),Z3463,(R (R Z5040 u12 12) u76 76)⟩,⟨Z960,(R u109 Z2409 109),Z3881,Z6812⟩,⟨Z1418,Z2675,Z4679,Z7588⟩,⟨Z1825,Z2965,(R (R Z4964 u12 12) u76 76),Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1940,Z3037,(R (R Z4987 u12 12) u76 76)⟩,⟨(R Z511 u76 76),(R u108 Z2270 108),Z3671,(R Z5214 u103 103)⟩,⟨Z1005,(R u113 Z2521 113),(R (R (R Z4091 u12 12) u76 76) u103 103),Z6870⟩,⟨(R u94 (R u93 Z1532 93) 94),Z2774,(R (R Z4920 u12 12) u76 76),(R (R Z7747 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z125 65),Z1998,(R Z3179 u64 64),(R (R Z5006 u12 12) u76 76)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2322 109),Z3756,Z5610⟩,⟨(R u24 Z1205 24),(R u49 Z2576 49),Z4399,Z7103⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z2822,(R (R Z4936 u12 12) u76 76),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z261 8),(R u8 Z2048 8),Z3335,(R (R Z5025 u12 12) u76 76)⟩,⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R u109 Z2361 109),Z3860,Z6771⟩,⟨Z1327,Z2628,(R Z4559 u103 103),Z7490⟩,⟨Z1770,Z2867,(R (R Z4952 u12 12) u76 76),Z1770⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z2159 u44 44),Z3500,(R (R Z5045 u12 12) u76 76)⟩,⟨(R Z986 u84 84),(R u109 Z2421 109),(R (R Z4051 u12 12) u76 76),Z6830⟩,⟨Z1426,(R Z2679 u84 84),(R (R Z4904 u12 12) u76 76),(R (R Z7611 u64 64) u128 128)⟩,⟨Z1834,Z2984,(R (R Z4968 u12 12) u76 76),Z1834⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1854,Z2998,(R (R Z4974 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z363 8) 24),Z2189,Z3589,(R (R Z5050 u12 12) u76 76)⟩,⟨Z993,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z4062 u12 12) u76 76),(R (R Z6838 u64 64) u128 128)⟩,⟨(R (R Z1464 u76 76) u84 84),Z2748,(R (R Z4909 u12 12) u76 76),Z7697⟩⟩,⟨⟨(R u65 Z69 65),Z1967,Z3046,(R (R Z4992 u12 12) u76 76)⟩,⟨(R Z537 u12 12),(R u108 Z2280 108),Z3689,(R Z5329 u84 84)⟩,⟨(R u29 Z1044 29),(R u113 Z2550 113),(R (R Z4111 u12 12) u76 76),Z6893⟩,⟨(R u29 Z1554 29),Z2785,(R (R Z4925 u12 12) u76 76),(R (R Z7793 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z2031,(R Z3232 u64 64),(R (R Z5011 u12 12) u76 76)⟩,⟨(R Z747 u16 16),(R u45 Z2333 45),Z3763,(R Z5835 u103 103)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R u49 Z2591 49),Z4443,(R (R Z7291 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z2839 u103 103),(R (R (R Z4941 u12 12) u76 76) u84 84),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z292,Z2068,Z3451,(R (R (R Z5031 u12 12) u76 76) u103 103)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2386 45),Z3874,Z6800⟩,⟨Z1395,Z2659,(R Z4623 u103 103),(R (R Z7521 u64 64) u128 128)⟩,⟨(R Z1814 u103 103),(R u49 Z2895 49),(R (R Z4957 u12 12) u76 76),(R Z1814 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1860,Z3023,(R (R Z4978 u12 12) u76 76)⟩,⟨(R u1 Z408 1),(R Z2212 u44 44),Z3615,(R (R Z5054 u12 12) u76 76)⟩,⟨Z997,(R u108 (R u80 Z2479 80) 108),(R (R Z4071 u12 12) u76 76),Z6844⟩,⟨(R u29 Z1476 29),Z2757,(R (R (R Z4913 u12 12) u76 76) u103 103),(R (R Z7711 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z92 1),Z1974,(R (R Z3075 u44 44) u64 64),(R (R Z4998 u12 12) u76 76)⟩,⟨(R Z560 u76 76),(R u108 (R Z2294 u76 76) 108),Z3715,Z5420⟩,⟨Z1193,(R u113 Z2554 113),Z4199,Z7059⟩,⟨(R u29 Z1564 29),Z2795,(R (R (R Z4929 u12 12) u76 76) u103 103),(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z2038,(R (R Z3258 u125 125) u128 128),(R (R Z5016 u12 12) u76 76)⟩,⟨(R u80 Z806 80),(R u45 Z2337 45),Z3793,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R u113 Z2605 113),Z4487,Z7356⟩,⟨Z1735,Z2846,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1735⟩⟩,⟨⟨Z300,(R (R Z2081 u72 72) u103 103),Z3458,(R (R (R Z5035 u12 12) u76 76) u103 103)⟩,⟨(R Z932 u84 84),(R u45 Z2396 45),Z3878,Z6807⟩,⟨(R (R Z1412 u89 89) u95 95),Z2666,(R Z4647 u103 103),Z7580⟩,⟨Z1821,Z2958,(R (R Z4961 u12 12) u76 76),Z1821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z1905 109),Z3031,(R (R (R Z4983 u12 12) u76 76) u103 103)⟩,⟨(R Z506 u76 76),Z2235,Z3633,(R Z5169 u103 103)⟩,⟨(R u24 Z1002 24),(R u113 Z2508 113),(R (R Z4080 u12 12) u76 76),(R (R Z6855 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z2771,(R (R Z4917 u12 12) u76 76),Z7735⟩⟩,⟨⟨(R u65 Z116 65),Z1984,(R Z3100 u128 128),(R (R Z5003 u12 12) u76 76)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2314 109),Z3735,Z5493⟩,⟨(R u24 Z1202 24),(R u113 Z2558 113),Z4243,Z7091⟩,⟨(R u29 Z1568 29),Z2817,(R (R Z4933 u12 12) u76 76),(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z2044,(R (R Z3263 u95 95) u125 125),(R (R (R Z5021 u12 12) u76 76) u103 103)⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u109 Z2357 109),Z3830,(R (R Z6763 u64 64) u128 128)⟩,⟨Z1321,(R u113 Z2615 113),Z4527,(R (R Z7376 u64 64) u128 128)⟩,⟨Z1761,(R u24 Z2853 24),(R (R (R Z4949 u12 12) u76 76) u84 84),Z1761⟩⟩,⟨⟨Z320,(R u109 Z2121 109),Z3464,(R (R Z5041 u12 12) u76 76)⟩,⟨Z980,(R u109 Z2411 109),Z3884,Z6814⟩,⟨Z1420,(R Z2676 u84 84),Z4687,Z7601⟩,⟨Z1828,Z2973,(R (R Z4965 u12 12) u76 76),Z1828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1945,Z3038,(R (R Z4988 u12 12) u76 76)⟩,⟨Z512,(R u108 Z2271 108),Z3672,(R Z5316 u84 84)⟩,⟨(R u24 Z1006 24),(R u49 Z2524 49),(R (R Z4095 u12 12) u76 76),(R (R Z6873 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z2776,(R (R (R Z4921 u12 12) u76 76) u84 84),(R (R Z7758 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),Z1999,(R (R Z3181 u30 30) u64 64),(R (R Z5007 u12 12) u76 76)⟩,⟨(R Z696 u30 30),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3758,Z5615⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u49 Z2577 49),Z4403,Z7120⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2828,(R (R (R Z4937 u12 12) u76 76) u84 84),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u8 Z262 8),(R u8 Z2049 8),Z3337,(R (R Z5027 u12 12) u76 76)⟩,⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R u109 Z2363 109),Z3861,Z6773⟩,⟨(R u94 Z1344 94),Z2645,Z4563,Z7495⟩,⟨Z1788,(R (R Z2888 u88 88) u128 128),(R (R Z4953 u12 12) u76 76),Z1788⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R u108 Z2164 108),Z3503,(R (R Z5046 u12 12) u76 76)⟩,⟨Z988,(R u109 Z2424 109),(R (R Z4055 u12 12) u76 76),Z6831⟩,⟨Z1428,(R Z2680 u84 84),(R (R (R Z4905 u12 12) u76 76) u84 84),(R (R Z7622 u64 64) u128 128)⟩,⟨Z1837,Z2986,(R (R Z4970 u12 12) u76 76),Z1837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u108 Z1855 108),Z2999,(R (R Z4975 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z365 8) 24),Z2209,Z3595,(R (R Z5051 u12 12) u76 76)⟩,⟨(R u24 Z994 24),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z4063 u12 12) u76 76),Z6839⟩,⟨(R (R Z1465 u76 76) u84 84),Z2749,(R (R Z4910 u12 12) u76 76),(R (R Z7704 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z70 65),Z1971,Z3052,(R (R (R Z4994 u12 12) u76 76) u103 103)⟩,⟨Z551,(R u108 Z2282 108),Z3690,(R Z5335 u84 84)⟩,⟨(R Z1120 u30 30),(R u113 Z2551 113),(R (R Z4115 u12 12) u76 76),(R (R Z6931 u64 64) u128 128)⟩,⟨(R u29 Z1555 29),Z2786,(R (R Z4926 u12 12) u76 76),(R (R Z7796 u64 64) u128 128)⟩⟩,⟨⟨Z139,Z2032,(R Z3234 u64 64),(R (R (R Z5013 u12 12) u76 76) u103 103)⟩,⟨(R Z748 u16 16),(R u45 Z2334 45),Z3764,(R (R Z6599 u64 64) u128 128)⟩,⟨(R u24 Z1216 24),(R u113 Z2602 113),Z4447,(R (R Z7331 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2840,(R (R (R Z4942 u12 12) u76 76) u84 84),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z294 u72 72),Z2070,Z3452,(R (R (R Z5032 u12 12) u76 76) u103 103)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2393 45),Z3875,Z6801⟩,⟨(R (R Z1408 u89 89) u95 95),Z2660,(R Z4627 u103 103),Z7535⟩,⟨Z1815,(R u113 Z2921 113),(R (R (R Z4958 u12 12) u76 76) u103 103),Z1815⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u108 Z1864 108),Z3026,(R (R Z4979 u12 12) u76 76)⟩,⟨(R (R Z455 u77 77) u89 89),(R u108 Z2223 108),Z3618,(R (R Z5055 u12 12) u76 76)⟩,⟨Z999,(R u49 Z2505 49),(R (R Z4075 u12 12) u76 76),(R (R Z6847 u64 64) u128 128)⟩,⟨(R (R u29 Z1483 29) u30 30),Z2762,(R (R Z4914 u12 12) u76 76),Z7719⟩⟩,⟨⟨(R u1 Z102 1),Z1975,(R u108 Z3086 108),(R (R Z4999 u12 12) u76 76)⟩,⟨(R Z561 u76 76),(R u45 Z2297 45),Z3716,Z5459⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R u113 Z2555 113),Z4215,Z7060⟩,⟨(R u29 Z1565 29),Z2801,(R (R Z4930 u12 12) u76 76),(R (R Z7816 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u8 Z2039 8),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5018 u12 12) u76 76)⟩,⟨(R u80 Z807 80),(R u45 Z2338 45),Z3794,Z6737⟩,⟨(R u24 (R u8 Z1221 8) 24),(R u113 Z2612 113),Z4491,(R (R Z7361 u64 64) u128 128)⟩,⟨Z1750,(R u24 Z2847 24),(R (R (R Z4946 u12 12) u76 76) u84 84),Z1750⟩⟩,⟨⟨(R u8 Z308 8),(R u45 Z2084 45),Z3460,(R (R Z5037 u12 12) u76 76)⟩,⟨(R Z933 u84 84),(R u45 Z2397 45),Z3879,Z6809⟩,⟨Z1413,Z2668,Z4667,Z7582⟩,⟨Z1822,Z2959,(R (R Z4962 u12 12) u76 76),Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z1906 109),Z3032,(R (R Z4984 u12 12) u76 76)⟩,⟨(R Z507 u76 76),Z2241,Z3642,Z5176⟩,⟨Z1003,(R u113 Z2511 113),(R (R Z4083 u12 12) u76 76),Z6857⟩,⟨(R u94 (R u93 Z1530 93) 94),Z2772,(R (R Z4918 u12 12) u76 76),(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),Z1987,(R u45 (R u29 Z3115 29) 45),(R (R (R Z5004 u12 12) u76 76) u103 103)⟩,⟨Z671,(R u109 Z2315 109),Z3737,Z5537⟩,⟨(R u24 Z1203 24),Z2574,Z4247,Z7098⟩,⟨(R u29 Z1569 29),Z2818,(R (R Z4934 u12 12) u76 76),(R (R Z7845 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R u8 Z2045 8),Z3331,(R (R Z5023 u12 12) u76 76)⟩,⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R u109 Z2358 109),Z3854,Z6768⟩,⟨Z1322,(R u113 Z2616 113),Z4531,(R (R Z7387 u64 64) u128 128)⟩,⟨Z1762,(R u24 Z2856 24),(R (R (R Z4950 u12 12) u76 76) u84 84),Z1762⟩⟩,⟨⟨Z343,(R u109 Z2128 109),Z3465,(R (R Z5042 u12 12) u76 76)⟩,⟨(R Z984 u84 84),(R u109 Z2412 109),Z3885,(R (R Z6817 u64 64) u128 128)⟩,⟨Z1422,(R Z2677 u84 84),Z4703,Z7606⟩,⟨Z1830,Z2975,(R (R Z4966 u12 12) u76 76),Z1830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1946,Z3042,(R (R Z4989 u12 12) u76 76)⟩,⟨Z531,(R u108 Z2273 108),Z3675,(R (R Z5319 u84 84) u103 103)⟩,⟨(R u24 Z1007 24),(R u49 Z2525 49),(R (R Z4099 u12 12) u76 76),(R (R Z6880 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z2777,(R (R Z4922 u12 12) u76 76),Z7770⟩⟩,⟨⟨(R u65 Z127 65),Z2001,(R (R Z3182 u30 30) u64 64),(R (R Z5008 u12 12) u76 76)⟩,⟨(R u80 Z708 80),(R u45 Z2330 45),Z3759,(R Z5728 u103 103)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u49 Z2578 49),Z4415,Z7139⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2831,(R (R (R Z4938 u12 12) u76 76) u84 84),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u8 Z263 8),(R u8 Z2050 8),Z3339,(R (R Z5028 u12 12) u76 76)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2383 45),Z3866,(R (R Z6778 u64 64) u128 128)⟩,⟨(R Z1357 u89 89),Z2647,Z4583,(R (R Z7500 u64 64) u128 128)⟩,⟨Z1791,(R (R Z2890 u88 88) u128 128),(R (R Z4954 u12 12) u76 76),Z1791⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R u108 Z2176 108),Z3505,(R (R Z5047 u12 12) u76 76)⟩,⟨(R u24 Z990 24),Z2435,(R (R (R Z4058 u12 12) u76 76) u84 84),Z6833⟩,⟨Z1431,(R u113 Z2708 113),(R (R Z4906 u12 12) u76 76),Z7688⟩,⟨Z1847,Z2993,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12848 ok12848)
