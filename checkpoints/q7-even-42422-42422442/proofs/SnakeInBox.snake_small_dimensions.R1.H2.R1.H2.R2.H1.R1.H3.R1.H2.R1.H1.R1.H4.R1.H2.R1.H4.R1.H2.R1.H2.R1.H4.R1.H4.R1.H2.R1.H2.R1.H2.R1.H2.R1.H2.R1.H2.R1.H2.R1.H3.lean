import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s37101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 134150485868566) (lf 57349)) (node (lf 5972893705) (lf 878296495806578716) (lf 5972893705) (lf 5972893705)) (node (lf 532535) (lf 8855401004873196158992) (lf 532535) (lf 532535)) (node (lf 16443285653) (lf 7896026214343152943150) (lf 16443285653) (lf 16443285653))) (node (node (lf 22541129293831) (lf 3293449) (lf 130857722298476) (lf 22541129293831)) (node (lf 6641602578041397330052) (lf 810740302842593320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 8265042148516679974936) (lf 12819226783) (lf 12819226783)) (node (lf 14094516378) (lf 8855401037858544992332) (lf 14094516378) (lf 14094516378))) (node (node (lf 112710479093893) (lf 3178821) (lf 8707836094666878156880) (lf 112710479093893)) (node (lf 59926403915789) (lf 864791188510081078) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 8855337961075482624028) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 140751448268880) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 878287698908119056) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 6641530507245635469328) (lf 106114751733905) (lf 106114751733905)) (node (lf 1062962225558880396) (lf 7895990182247599030312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 81373255860236) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597587) (lf 958569) (lf 17181212708) (lf 1597587)) (node (lf 1302683) (lf 918823944650850332) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 6715326495137909162008) (lf 499755) (lf 499755)) (node (lf 135804250415315) (lf 7379517383576880857140) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 92919001325701) (lf 3277077) (lf 8707908128071660404772) (lf 92919001325701)) (node (lf 100616656707719) (lf 864785690750451747) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 7895918118056491204636) (lf 680003) (lf 680003)) (node (lf 140752589619408) (lf 936833944040112140) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9961376916589078724614) (lf 3457357) (lf 1153056760912593012) (lf 9961376916589078724614)) (node (lf 6936768500368374268044) (lf 918841539252813888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 7084324430306089467934) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161893) (lf 1153002877594271752) (lf 7584161893) (lf 7584161893))) (node (node (lf 99516071190661) (lf 900799095143686160) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8855148803294062952464) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 7896107275837910876200) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946257) (lf 140749300662284) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13221568645) (lf 17249001663) (lf 15973351534) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 878296495940796446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 6420241640352802766872) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288983) (lf 8265105214304626065460) (lf 6510288983) (lf 6510288983))) (node (node (lf 9597722763) (lf 3195173) (lf 1098992670099800144) (lf 9597722763)) (node (lf 57727112241161) (lf 878301994572759086) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 7527046286976412385308) (lf 15369609413) (lf 15369609413)) (node (lf 1925351) (lf 14496522328) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 963880284506996808) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 7896017198347805163550) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 109412288176133265261412394) (lf 1153011673687425032) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84022336846697872777953286) (lf 711652308504789016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702859460757) (lf 6641611572038928285712) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432081) (lf 7896017206044386557996) (lf 14027432081) (lf 14027432081)) (node (lf 141303419347177) (lf 127552879132686) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617434119) (lf 17248821441) (lf 118761215164496) (lf 2617434119)) (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 7084360455804573614104) (lf 1548461) (lf 1548461)) (node (lf 15101272217) (lf 8855446061760190873654) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143932933) (lf 3359023) (lf 1153040265016705092) (lf 42333143932933)) (node (lf 1044931881915957412) (lf 1080971124630487086) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503777927) (lf 8264952078723155656732) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524526761) (lf 5829855753602429288464) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551661581) (lf 8855337962174994251806) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 8560181037701221892104) (lf 15906726093) (lf 15906726093))) (node (node (lf 6715326495144419672198) (lf 878307490654584856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730988573316399126) (lf 7896026197850478526480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 8265042159511796252716) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 17181081620) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138821) (lf 16577880279) (lf 1153030366324899862) (lf 1138821)) (node (lf 119307280507017) (lf 810737553593761820) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362510377) (lf 6346382606463792283672) (lf 4362510377) (lf 4362510377)) (node (lf 134154513055892) (lf 7896071250339426730030) (lf 134154513055892) (lf 134154513055892))) (node (node (lf 40133852274697) (lf 3293453) (lf 134156391448686) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 918826693899681832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 8855355973274968883224) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 738675560167014408) (lf 6510338135) (lf 6510338135))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 1153051260938453072) (lf 7526974222789667537028)) (node (lf 11068532865973856059404) (lf 963870381587324982) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 8265105201110486532124) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 1098997064589541464) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 756694357259911184) (lf 29139004497941) (lf 29139004497941)) (node (lf 7084346957107568115856) (lf 7526974222785304559632) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14027415695) (lf 7527082322370501181480) (lf 14027415695) (lf 14027415695)) (node (lf 1974511) (lf 11812306956) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1409359877) (lf 1007731) (lf 114360350015526) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 963856087936163868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 8264852997332330070040) (lf 417835) (lf 417835)) (node (lf 135804250415255) (lf 7379562419573154644020) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110511187435657) (lf 3522841) (lf 8707800042780114944038) (lf 110511187435657)) (node (lf 127005875364007) (lf 900814488306475052) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 6420223628153316507676) (lf 1728707) (lf 1728707)) (node (lf 140752589619408) (lf 10403102742) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9731956875) (lf 3244369) (lf 9731956875) (lf 9731956875)) (node (lf 8707709974640019669132) (lf 963877535526600768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8264916051025648255006) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 91268592222216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537312389) (lf 918841536031588368) (lf 10537312389) (lf 10537312389)) (node (lf 3557187621) (lf 7084306408210998558736) (lf 3557187621) (lf 3557187621)) (node (lf 44535388905489) (lf 8265060171711282511912) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662171728) (lf 1153040261258608652) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 11074183301) (lf 140753999085758) (lf 108864805060676) (lf 11074183301)) (node (lf 87421510402190) (lf 810737553727979550) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575901) (lf 7527046284777389129752) (lf 4362575901) (lf 4362575901)) (node (lf 5973401625) (lf 7527136373262611120182) (lf 5973401625) (lf 5973401625))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 1108004267401068632) (lf 7453250302387237781643)) (node (lf 7046766601) (lf 878307492130979886) (lf 7046766601) (lf 7046766601)) (node (lf 56630687899719) (lf 6641611578635998052380) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 15973179502) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458762415) (lf 963882476215304227) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 7379517371482252951582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 882802293115224072) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879251) (lf 774708756306296856) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098981675319574676) (lf 7895990169053459496976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16175079633) (lf 7379517379178834346028) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347121) (lf 17181032462) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 135253889826896) (lf 10134560903)) (node (lf 55528894341157) (lf 963859941058854942) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 8855247886883911794712) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 8855337980866691924032) (lf 778333) (lf 778333))) (node (node (lf 95117487743115) (lf 3359031) (lf 7969930297422576746566) (lf 95117487743115)) (node (lf 1044931881915941000) (lf 864790088998453300) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166964805) (lf 7527091322972686172188) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 140750642249755) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256140) (lf 3424633) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783081) (lf 6641512492847125954576) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114947084) (lf 8855401012569777553438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 8560226073697495678984) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026205551489900678) (lf 963877532842246168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 7527136352371890192400) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 8265105209906579554348) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 1153040261795479572) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138823) (lf 16577650871) (lf 11812503588) (lf 1138823)) (node (lf 118757524684948) (lf 819740898585133084) (lf 118757524684948) (lf 118757524684948)) (node (lf 434217) (lf 7084252369413516525592) (lf 434217) (lf 434217)) (node (lf 48934106488855) (lf 8855337970971087274030) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 17181868148) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1080956280485314600) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151792) (lf 6198817663272125448220) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332555800657) (lf 1071931486360158216) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7527046286980976582788) (lf 3227975) (lf 1153052360986968152) (lf 7527046286980976582788)) (node (lf 95119232770189) (lf 1080963977066709046) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135164195684672269221896) (lf 6715371534432717832222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 878297594512916496) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497287824) (lf 6198817656675055681552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16040681671) (lf 7379517376979811090472) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 118756651761676) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483134469) (lf 17248919741) (lf 135251071254566) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 1008913529384468508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 6641584554839210524696) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 8855301945472603127860) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 1153049059096592422) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 963864884029186092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 7379454319987958022172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1441947) (lf 942183) (lf 942183))) (node (node (lf 10671497359) (lf 3539287) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 1080969471201902627) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 7084333437505344225310) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 114358336749576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1237015) (lf 1008895936393117712) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 8855193839290336739344) (lf 3557072917) (lf 3557072917)) (node (lf 62128917192777) (lf 6641611587432091074604) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 82472901722126) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1105927) (lf 2105585) (lf 129755526299716) (lf 1105927)) (node (lf 1335331) (lf 819741998096760862) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 6641611576436974796824) (lf 12953559221) (lf 12953559221)) (node (lf 5973286937) (lf 7527172402059630149686) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740957888523) (lf 3260711) (lf 8560181070686570725444) (lf 24740957888523)) (node (lf 97318121824393) (lf 918841538044854318) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821732469624815622) (lf 7895990175650529263644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 2097307) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080250834952) (lf 3244397) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131403384971407) (lf 1080976071694614604) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 8855256897381701435422) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 7305793433487435923464) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 100615582834823) (lf 810737553325326360) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 8855256905078282829868) (lf 114912724066449) (lf 114912724066449)) (node (lf 132506789224625) (lf 8707908115977032499214) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 134154915053656) (lf 11208351879)) (node (lf 99517413531813) (lf 1008893184392585246) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 8855256894083166552088) (lf 4228243487) (lf 4228243487)) (node (lf 778315) (lf 8265105220901695832128) (lf 778315) (lf 778315))) (node (node (lf 112711552835723) (lf 3506491) (lf 8560262136579375169606) (lf 112711552835723)) (node (lf 11745468587) (lf 963869282075697204) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 7379562406379015110684) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 972886379418288198) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 7526956208386795044880) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713566560397) (lf 7084324435803647606824) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1153040260990173192) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 1080947480969371672) (lf 1677910037) (lf 1677910037)) (node (lf 1107986125593821334) (lf 7527172381168909221904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564352197) (lf 7084360467899201519662) (lf 14564352197) (lf 14564352197)) (node (lf 7852679221) (lf 91269531746326) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1204363) (lf 974965) (lf 127554355527716) (lf 1204363)) (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 532505) (lf 8855139800492854706200) (lf 532505) (lf 532505)) (node (lf 103366625961301253300994070) (lf 8265105211006091182126) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869320014209028) (lf 3490065) (lf 972874287541846052) (lf 79791760605869320014209028)) (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906352) (lf 6715326497336932417564) (lf 140750441906352) (lf 140750441906352)) (node (lf 1585320401457348688) (lf 9396248588) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25839664226311) (lf 3424585) (lf 9003074085033454960744) (lf 25839664226311)) (node (lf 103915728511117) (lf 900827140743299136) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125765) (lf 8855193846986918133790) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925139) (lf 864780748316999696) (lf 12147925139) (lf 12147925139)) (node (lf 7717953587) (lf 7084261372214724771856) (lf 7717953587) (lf 7717953587)) (node (lf 130855844004038) (lf 7527136365566029725736) (lf 130855844004038) (lf 130855844004038)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630814725) (lf 17181868220) (lf 13960085584) (lf 4630814725)) (node (lf 103364630364300) (lf 756694358199435294) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564827) (lf 7527028270378879615000) (lf 1564827) (lf 1564827)) (node (lf 1108004270018969750) (lf 8855337974269622157364) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 140750643134532) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 1080958476085649452) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 8855193845887406506012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3408225) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594852366) (lf 918844280247222307) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013001) (lf 6715425577628246376478) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 134149546344456) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650327059) (lf 1080971122617221136) (lf 30238650327059) (lf 30238650327059)) (node (lf 99517816152213) (lf 7379472327789397770256) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 8264925065921484406828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074417) (lf 107761669537806) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4764803079) (lf 17248952513) (lf 118760544075846) (lf 4764803079)) (node (lf 417827) (lf 864777994370547742) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7895990173451506008088) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 8265060179407863906358) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 24740957921293) (lf 3391789) (lf 8560226106682844512324) (lf 24740957921293)) (node (lf 128104984289445) (lf 1008901984982138926) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 7084360458003596869660) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559503) (lf 3285391) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781442908838841073806) (lf 1080981565829988419) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 8265006123018195828766) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 8707745983091911983112) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532435) (lf 819738699561877528) (lf 118208171532435) (lf 118208171532435)) (node (lf 7986405399) (lf 8855247882485865283600) (lf 7986405399) (lf 7986405399)) (node (lf 123709085524113) (lf 8265006130714777223212) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107209818288) (lf 114359142055956) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 130857453863016) (lf 13356032135)) (node (lf 125906229469349) (lf 1080971123556745246) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 8265006119719660945432) (lf 1581247) (lf 1581247)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293082253) (lf 3473729) (lf 1153049061244076102) (lf 95118293082253)) (node (lf 15772016811) (lf 1080962877555081268) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8855301932278463594524) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1098987168984891462) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 684626312694005776) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 5829873768000938803216) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886822541) (lf 6715398561528040243240) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 9003074032256896827400) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5972893719) (lf 756694358065217564) (lf 5972893719) (lf 5972893719)) (node (lf 3691421721) (lf 7896125277042280857616) (lf 3691421721) (lf 3691421721)) (node (lf 14161584277) (lf 8855247898978539700270) (lf 14161584277) (lf 14161584277)) (node (lf 16443662517) (lf 114359276273686) (lf 16443662517) (lf 16443662517)))))) (node (node (node (node (node (lf 548871) (lf 2023543) (lf 135249997512726) (lf 548871)) (node (lf 10330573011789929414664) (lf 783715955829489692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3691323417) (lf 8855446040869469945872) (lf 3691323417) (lf 3691323417)) (node (lf 134154915823812) (lf 8264961095818015064110) (lf 134154915823812) (lf 134154915823812))) (node (node (lf 40133315338247) (lf 3326217) (lf 134156257230956) (lf 40133315338247)) (node (lf 8412526040113757855906) (lf 819747502097350696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564847) (lf 8855337958876459368472) (lf 1564847) (lf 1564847)) (node (lf 6510321741) (lf 8855446073854818779212) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3195205) (lf 8707908152260916215888) (lf 112711552835717)) (node (lf 11068316684945203691532) (lf 878307492667850806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 7896125283639350624284) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1044953871208480856) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944596496403) (lf 734173610343907344) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607913) (lf 6715317483540607893520) (lf 132504104607913) (lf 132504104607913)) (node (lf 1062963875027648652) (lf 8264925063722461151272) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 7158066364012550996100) (lf 958553) (lf 11812519974) (lf 7158066364012550996100)) (node (lf 1269907) (lf 918820090991370268) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 7084261376612771282968) (lf 1007677) (lf 1007677)) (node (lf 119311441748119) (lf 7527091336166825705524) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 110511187370117) (lf 3162391) (lf 1153049058962374692) (lf 110511187370117)) (node (lf 127005875314855) (lf 864785697394393132) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 8264852999531353325596) (lf 1614019) (lf 1614019)) (node (lf 15101264080) (lf 1044920335097200652) (lf 15101264080) (lf 15101264080))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 963875879145439267) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 7379472335485979164702) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 82472499068936) (lf 7584161865) (lf 7584161865))) (node (node (lf 10268876933) (lf 900827137522073616) (lf 10268876933) (lf 10268876933)) (node (lf 16308953267) (lf 6346436645261274316816) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 8265042157312772997160) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7969930265536739541004) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10000375941) (lf 17248936127) (lf 16376004724) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 783715955963707422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 6641602569237720039448) (lf 1548349) (lf 1548349)) (node (lf 53332287348761) (lf 8855401024664405458996) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11476770955) (lf 3227941) (lf 1044953872617767000) (lf 11476770955)) (node (lf 2751766537) (lf 864786790262095907) (lf 2751766537) (lf 2751766537)) (node (lf 13758931077) (lf 7895981168451274506268) (lf 13758931077) (lf 13758931077)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524477583) (lf 1008916274136809539) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 8264952079822667284510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 792724803009429512) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546404981246148614) (lf 878288798956634136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 6715398548333900709904) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 8264952087519248678956) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 129751902421006) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4764917767) (lf 3162371) (lf 127557308317776) (lf 4764917767)) (node (lf 1351717) (lf 918823944785068062) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 7527082313574408159256) (lf 1548445) (lf 1548445)) (node (lf 14564270233) (lf 7527172407557188288576) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217805837) (lf 3408175) (lf 8707908145663846449220) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 819754099167117364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466154191170060422) (lf 8855247889082935050268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1044942873944719428) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3539313) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783085) (lf 6198790635077291409424) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 7896125284738862252062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 8707754990291166740488) (lf 15906726061) (lf 15906726061))) (node (node (lf 7895918115861830975622) (lf 900827138058944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 8264961079325340647440) (lf 135801968418983) (lf 135801968418983)) (node (lf 7718232147) (lf 8855337969871575646252) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 936845489449074708) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204357) (lf 16577880247) (lf 8707800033984021921814) (lf 1204357)) (node (lf 119307280490633) (lf 810733699330375708) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362510361) (lf 6420169582758764707864) (lf 4362510361) (lf 4362510361)) (node (lf 134154915709076) (lf 8265006131814288850990) (lf 134154915709076) (lf 134154915709076))) (node (node (lf 40134926016521) (lf 3162383) (lf 135255903092846) (lf 40134926016521)) (node (lf 1368103) (lf 963862690173468712) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8265105198911463276568) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 8707908156658962727000) (lf 7527046280383705464964)) (node (lf 11068532865973856010252) (lf 1008906383028650038) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 8855401011470265925660) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1108004263844298840) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 878294295977984016) (lf 29139004465157) (lf 29139004465157)) (node (lf 8855301943827497320616) (lf 7895909104260166680592) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040730823) (lf 8264952085320225423400) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 107761535320076) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2483101701) (lf 1007723) (lf 127554489745446) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 963877533110681628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 8855148807692109463576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164807) (lf 7527136372163099492404) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110512261177481) (lf 3375389) (lf 8707836071577133973542) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 900827139401121836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 6641584557038233780252) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 11007123492) (lf 843877) (lf 843877))) (node (node (lf 96216999387271) (lf 3359063) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 1008911880586788928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 8855211861385427648542) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 11812274184) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147990677) (lf 963849490866135056) (lf 12147990677) (lf 12147990677)) (node (lf 3557187605) (lf 7379454313390888255504) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192781) (lf 8265105207707556298792) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 8707908114877520871436) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 13221666949) (lf 17181884606) (lf 114362363281476) (lf 13221666949)) (node (lf 104464276209814) (lf 810734798842003486) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074925) (lf 7895981166252251250712) (lf 4094074925) (lf 4094074925)) (node (lf 6510288969) (lf 7896071254737473241142) (lf 6510288969) (lf 6510288969))) (node (node (lf 1155085) (lf 3162407) (lf 140751985311832) (lf 1155085)) (node (lf 97318121824421) (lf 900815593925050414) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504451858498) (lf 6715398554930970476572) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 16375832692) (lf 1925315) (lf 1925315))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403519221903) (lf 963882476215304259) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 7527091324072197799966) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 891809492369981448) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301511) (lf 783709901133471768) (lf 87421443301511) (lf 87421443301511)) (node (lf 1098977826827436180) (lf 8264925050528321617936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101206673) (lf 7527091331768779194412) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 8707800029585975410702) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 17181573200) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 963857187447791646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 7084369463003828371480) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 7896125303430559924288) (lf 761939) (lf 761939))) (node (node (lf 112709673787531) (lf 3359035) (lf 8560226107782356140102) (lf 112709673787531)) (node (lf 1400875) (lf 878307492533633076) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 7896026204447548293148) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 140750642700356) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248256136) (lf 3449251) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524493969) (lf 6715299469142098378768) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114897932) (lf 8855446048566051340318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 8707800026287440527368) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551422750854) (lf 1008895936929988632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 7896071233846752313360) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 8855401020266358947884) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204359) (lf 1112522164304265398) (lf 108862657576996) (lf 1204359)) (node (lf 972861642219094152) (lf 878301993364799516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434201) (lf 7526974227183351070744) (lf 434201) (lf 434201)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 17181884534) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 1080971124227833896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922748) (lf 6346391615862070296604) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517712) (lf 140747891343368) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3293511) (lf 1153055659521900632) (lf 1171471)) (node (lf 130303739125925) (lf 1080963973643788342) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877768) (lf 7084306415907579953182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 140753058881640) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876947) (lf 810737552788455440) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827363070096) (lf 6346391609265000529936) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 13624729743) (lf 8264961092519480180776) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630618117) (lf 16443613373) (lf 17181229094) (lf 4630618117)) (node (lf 103914386137229) (lf 1080953531236483100) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 6715371531134182948888) (lf 1548443) (lf 1548443)) (node (lf 1108004270019068102) (lf 7527172400960118521908) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 891820490170613828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 1008900885470511148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 7527028272577902870556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843843) (lf 1441915) (lf 843843) (lf 843843))) (node (node (lf 11745239183) (lf 3391835) (lf 11745239183) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 1080969474624847936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502109321) (lf 7895990176750040891422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 118756383326216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 30238650343447) (lf 1008913528579162128) (lf 30238650343447) (lf 30238650343447)) (node (lf 7852171301) (lf 6641602564839673528336) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 6715398563727063498796) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 90169483231246) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1006706695) (lf 2105569) (lf 135253084520516) (lf 1006706695)) (node (lf 303139) (lf 878301993499017246) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 6715398552731947221016) (lf 12953559213) (lf 12953559213)) (node (lf 15101272279) (lf 8265042165009354391606) (lf 15101272279) (lf 15101272279))) (node (node (lf 15944059559941) (lf 3309863) (lf 8707755023276515573828) (lf 15944059559941)) (node (lf 128104984289447) (lf 963865988708352046) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 8264925057125391384604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 2097275) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 1080976068271767619) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 7379562407478526738462) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 7674728314962298044424) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118207768879239) (lf 810731500307120152) (lf 118207768879239) (lf 118207768879239)) (node (lf 3691405351) (lf 7527082309176361648144) (lf 3691405351) (lf 3691405351)) (node (lf 132506252353741) (lf 7379562415175108132908) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419117745) (lf 1153003977911222292) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 135254426697816) (lf 13355835527)) (node (lf 95119098552453) (lf 1008913529518686238) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 7379562404179991855128) (lf 12953575607) (lf 12953575607)) (node (lf 1007711) (lf 8855401031261475225664) (lf 1007711) (lf 1007711))) (node (node (lf 86321394720901) (lf 3350935) (lf 8707836089169320017990) (lf 86321394720901)) (node (lf 11611234443) (lf 1008905283517022260) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7527136358968959959068) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 7895891089861657165840) (lf 132503030849681) (lf 132503030849681)) (node (lf 130306155323589) (lf 7895981175048344272936) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 8707908112678497615880) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945346069) (lf 734173611149213724) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220062870) (lf 7896107262643771342864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443449555) (lf 7527082325669036064814) (lf 16443449555) (lf 16443449555)) (node (lf 7852564533) (lf 11812388886) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1335435) (lf 7986815065) (lf 129753378816036) (lf 1335435)) (node (lf 237595) (lf 900809546141335580) (lf 237595) (lf 237595)) (node (lf 335897) (lf 6346391613663047041048) (lf 335897) (lf 335897)) (node (lf 103367511432038939215151126) (lf 8855401021365870575662) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 84122371432583) (lf 3522833) (lf 1044931881579905060) (lf 84122371432583)) (node (lf 100617059377319) (lf 810742495423397932) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 7084261378811794538524) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 738675560435449868) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 25840603766799) (lf 3457353) (lf 1153051262549065832) (lf 25840603766799)) (node (lf 130304007577741) (lf 918839882200645667) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 6420241643651337650206) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 864770297789153296) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 7526983229984559317008) (lf 12282405043) (lf 12282405043)) (node (lf 114362766901390) (lf 7896071247040891846696) (lf 114362766901390) (lf 114362766901390)) (node (lf 1958063) (lf 135249326424076) (lf 1958063) (lf 1958063)))) (node (node (node (lf 9463472261) (lf 17181802684) (lf 14496956504) (lf 9463472261)) (node (lf 846763051944411276) (lf 756691603313459230) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 7895963151853741735960) (lf 1466539) (lf 1466539)) (node (lf 1108003719927611542) (lf 7896125296833490157620) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1138699) (lf 3473695) (lf 1044943977013116998) (lf 1138699)) (node (lf 57727112241189) (lf 810743593928343587) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576645) (lf 6641602571436743295004) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 13288562758) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 918844280247222339) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 7084360459103108497438) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110232232) (lf 135249057988616) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322573477) (lf 7895981161854204739600) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 7084360466799689891884) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363537) (lf 108861181181966) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1543626759) (lf 17248821441) (lf 127556637229126) (lf 1543626759)) (node (lf 1351843) (lf 878307491057238046) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 8264925054926368129048) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509721) (lf 8855355989767643299894) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42333143965709) (lf 3457325) (lf 8707800059272789360708) (lf 42333143965709)) (node (lf 128104447385737) (lf 1008913530592428078) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 7379508363183486566428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 891820486613844036) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316510998665) (lf 3342703) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715651726) (lf 1080987066810892384) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 8855301933377975222302) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1153029265873731592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488007) (lf 864774695634100248) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 7084369458605781860368) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178546321) (lf 8855301941074556616748) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464106941382832) (lf 118757188632596) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 134155988795496) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 774711505823563816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 8855301930079440338968) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 8855401035659521736776) (lf 1728715) (lf 1728715))) (node (node (lf 112710479126669) (lf 3506497) (lf 1153051260267364422) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1080962874132160564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 7527172387765978988572) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1107994368239648838) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 6198808649475800924176) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 7084333443002902364200) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856897071) (lf 1153051256106614792) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677893641) (lf 756690503801831452) (lf 1677893641) (lf 1677893641)) (node (lf 450613) (lf 8265060158517142978576) (lf 450613) (lf 450613)) (node (lf 16443449541) (lf 7084369475098456277038) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 118757322850326) (lf 2007269) (lf 2007269)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986896983) (lf 17181098006) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 783712101566103580) (lf 84122774184073) (lf 84122774184073)) (node (lf 450601) (lf 5829873772398985314328) (lf 450601) (lf 450601)) (node (lf 118761350267028) (lf 8855256906177794457646) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 13745036271621) (lf 3178765) (lf 135255768875116) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 864783498371137576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564831) (lf 7896125281440327368728) (lf 1564831) (lf 1564831)) (node (lf 6510321693) (lf 1269883) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552966797) (lf 3227973) (lf 8781713142954398154832) (lf 112711552966797)) (node (lf 11068532865973856059428) (lf 900827140072210486) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 8265060165114212745244) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1044953869060997208) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 711647910458277904) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030800529) (lf 7084252365015470014480) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027415751) (lf 8855220874082240544808) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 90169349013516) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1089541) (lf 860249) (lf 107763280150566) (lf 1089541)) (node (lf 1269899) (lf 918841536836894748) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 7526983234382605828120) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 8264961099116549947444) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110512261111941) (lf 3211543) (lf 972874287676063782) (lf 110512261111941)) (node (lf 127004935774343) (lf 878307491996762156) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 8855148809891132719132) (lf 1630403) (lf 1630403)) (node (lf 17181712600) (lf 10403037198) (lf 17181712600) (lf 17181712600))) (node (node (lf 87420906365067) (lf 3178833) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 963875884313002048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 7527046288075924013086) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161833) (lf 1153003977105915912) (lf 7584161833) (lf 7584161833))) (node (node (lf 12147957909) (lf 918823943845543952) (lf 12147957909) (lf 12147957909)) (node (lf 8929043885775664726162) (lf 6641584550441164013584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 8855337967672552390696) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 1153035863212032012) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074117765) (lf 16577847487) (lf 16510222454) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 783713201077731358) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 6715389545532692463640) (lf 4362575925) (lf 4362575925)) (node (lf 5973401673) (lf 8855446060660679245876) (lf 5973401673) (lf 5973401673))) (node (node (lf 13624254603) (lf 3260709) (lf 1062968271127281752) (lf 13624254603)) (node (lf 7046766629) (lf 864786796906020910) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 8264916049926136627228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 15570264168) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221927) (lf 1008916280780783688) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 8855247890182446678046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301523) (lf 756694357796782104) (lf 87421443301523) (lf 87421443301523)) (node (lf 846776247694688404) (lf 7084333429808762830864) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948553) (lf 8855247897879028072492) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 130851414065166) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 129756331606096) (lf 4765048839)) (node (lf 29140078370853) (lf 918821190502998046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 7896017195049270280216) (lf 1564735) (lf 1564735)) (node (lf 123709622395033) (lf 7896107289032050409536) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 1153049061109858372) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 819754092724666420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 7084369465202851627036) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1098986069473263684) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 3277173) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524526737) (lf 6346364587667236257808) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 8265060166213724373022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 1153030365385375752) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551489900690) (lf 918817891968114712) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 8855256889685120040976) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151123) (lf 7896125292435443646508) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 972874286468104212) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335429) (lf 16577781975) (lf 1153040261929697302) (lf 1335429)) (node (lf 84122707067016) (lf 878300893853155356) (lf 84122707067016) (lf 84122707067016)) (node (lf 532533) (lf 6641530511643681980440) (lf 532533) (lf 532533)) (node (lf 1761367) (lf 8855301942174068244526) (lf 1761367) (lf 1761367))) (node (node (lf 40134926082057) (lf 3211535) (lf 17181818990) (lf 40134926082057)) (node (lf 30239724216359) (lf 1008898686447255592) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728433) (lf 8855401009271242670104) (lf 141300197728433) (lf 141300197728433)) (node (lf 6376054815) (lf 891787501265010696) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582794) (lf 3162439) (lf 1153049062452035672) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1008906378532118582) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 8855446047466539712540) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 140751985139800) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182836929063844724740) (lf 774708755769425936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8855234388183685070992) (lf 8264843985735028801552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027382927) (lf 8855247895680004816936) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 108861046964236) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 17248985325) (lf 129753513033766) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 1008895937198424092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 6346436649659320827928) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 7896071253637961613364) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261243017) (lf 3391773) (lf 1153040263003439142) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 918828892922937388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512800755778) (lf 6715371533333206204444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 827459) (lf 11141341222) (lf 827459) (lf 827459))) (node (node (lf 9731956871) (lf 3408215) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 1008911876090257472) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 6641611579735509680158) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 107761266884616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147925125) (lf 963849490866397200) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 7895963147455695224848) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 8855401018067335692328) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792527921232) (lf 1153049057351761932) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 13221798021) (lf 17181819070) (lf 118760409858116) (lf 13221798021)) (node (lf 104464276209806) (lf 878300893987373086) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094074909) (lf 8264916047727113371672) (lf 4094074909) (lf 4094074909)) (node (lf 53332287234073) (lf 8265006136212335362102) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 15944059559947) (lf 3211559) (lf 7674737355146901635140) (lf 15944059559947)) (node (lf 92919941079177) (lf 900827139535339566) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664485213765386246) (lf 7084333436405832597532) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 16375570548) (lf 1925283) (lf 1925283))) (node (node (lf 1225023080250851340) (lf 3342697) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 96218744414351) (lf 1008918477656555596) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 7896026205547059920926) (lf 7181279307) (lf 7181279307)) (node (lf 1071986469458493610) (lf 972874285662797832) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 783715955561054232) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 6715425569931664982032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948497) (lf 7896026213243641315372) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314385) (lf 8707836058382994440206) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 127557845188696) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 963877533244899358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 7527091320773662916632) (lf 4228309039) (lf 4228309039)) (node (lf 761931) (lf 8265060184905422045248) (lf 761931) (lf 761931))) (node (node (lf 95118293049483) (lf 3391803) (lf 8707800060372300988486) (lf 95118293049483)) (node (lf 3154485291) (lf 900827139937992756) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 8264961085922410414108) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 936857582399258694) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248239752) (lf 3187075) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030849705) (lf 7084234350616960499728) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912724082885) (lf 6641602578033813061672) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 8560262102494514708488) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 1008889885857701912) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 8265006115321614434320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16309215443) (lf 8855446056262632734764) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 1153049057888632852) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1335431) (lf 7986913385) (lf 114360215797796) (lf 1335431)) (node (lf 118757524684936) (lf 864780749122306076) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362412057) (lf 7895909108658213191704) (lf 4362412057) (lf 4362412057)) (node (lf 65426780905495) (lf 8265060175009817395246) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869319544422404) (lf 3408145) (lf 8707610890496253411364) (lf 79791760605869319544422404)) (node (lf 88859811084653856798556166) (lf 783720904101576748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151792) (lf 6420178592157042720796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12986944728738600517712) (lf 9395462156) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25839664226315) (lf 3342663) (lf 1153056759033544792) (lf 25839664226315)) (node (lf 97318390243469) (lf 900825489529700416) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 7895963155152276619294) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 140753863925876) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 819744752043212816) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 6641539514444890226704) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 8855256902879259574312) (lf 16040681615) (lf 16040681615)) (node (lf 1958119) (lf 129751768203276) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2483200005) (lf 17181868268) (lf 13154779204) (lf 2483200005)) (node (lf 86321998758028) (lf 1080949679992627228) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564851) (lf 7084306412609045069848) (lf 1564851) (lf 1564851)) (node (lf 972895731106496662) (lf 7896107282434980642868) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 972885283463430212) (lf 7379454317793297612932)) (node (lf 1384489) (lf 1008913530458210348) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 7895963154052764991516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106994141370981130044981282) (lf 13154607172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 3318163) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852390) (lf 1080969471201927232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595131529) (lf 8264925058224903012382) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 127552476479496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 47830836387863) (lf 1080953530431176720) (lf 47830836387863) (lf 47830836387863)) (node (lf 7852171285) (lf 6715389541134645952528) (lf 7852171285) (lf 7852171285)) (node (lf 62127843385361) (lf 7084333445201925619756) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 91268994875406) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1543577607) (lf 2105537) (lf 17181474884) (lf 1543577607)) (node (lf 319523) (lf 864777994168983582) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 7084333434206809341976) (lf 12953559197) (lf 12953559197)) (node (lf 14564384969) (lf 8855337975369133785142) (lf 14564384969) (lf 14564384969))) (node (node (lf 24740152582149) (lf 3326247) (lf 1153030369411907652) (lf 24740152582149)) (node (lf 128104447402121) (lf 963865983540813870) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 8855220867485170778140) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3162479) (lf 97316511015053) (lf 97316511015053)) (node (lf 7010555477762724118670) (lf 1080976073842098252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925323) (lf 7527136360068471586846) (lf 1925323) (lf 1925323)) (node (lf 62129722662957) (lf 7969876220142187741192) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782161559) (lf 878300893584719896) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691307031) (lf 7896017190651223769104) (lf 3691307031) (lf 3691307031)) (node (lf 123709085556881) (lf 7527136367765052981292) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107210014928) (lf 90169885884436) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 17181638744) (lf 11208417415)) (node (lf 125905692598437) (lf 1080953531370700830) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 7527136356769936703512) (lf 12953575599) (lf 12953575599)) (node (lf 778267) (lf 8855446067257749012544) (lf 778267) (lf 778267))) (node (node (lf 95117487743109) (lf 3375425) (lf 1153040265150922822) (lf 95117487743109)) (node (lf 15772000427) (lf 1008905279020490804) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7896071240443822080028) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1044943973456347206) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 94568939282476) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 8264825971336519286800) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 8264916056523206393896) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1153049057083326472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910025) (lf 711654507528044572) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 8265042144118633463824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352149) (lf 7896017207143898185774) (lf 14564352149) (lf 14564352149)) (node (lf 1675403390463279156) (lf 107762206408726) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1597579) (lf 974953) (lf 130852890460196) (lf 1597579)) (node (lf 253979) (lf 900805692213452828) (lf 253979) (lf 253979)) (node (lf 516157) (lf 6420178589958019465240) (lf 516157) (lf 516157)) (node (lf 103367511432038939215052822) (lf 8855446057362144362542) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 110510650499207) (lf 3178773) (lf 8707836070477622345764) (lf 110510650499207)) (node (lf 96218610196615) (lf 819749701120606252) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 7379409283991684235292) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 96766419492876) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 25840603750411) (lf 3539273) (lf 1153055660595642472) (lf 25840603750411)) (node (lf 130304812884133) (lf 918839888039215168) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 6641602572536254922782) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 878307490117713936) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 7895918111459421437968) (lf 12148170899) (lf 12148170899)) (node (lf 130855844003982) (lf 8265006128515753967656) (lf 130855844003982) (lf 130855844003982)) (node (lf 1974385) (lf 17181016076) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000343173) (lf 16376496316) (lf 15570698344) (lf 10000343173)) (node (lf 1302559) (lf 878294296917508126) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 8264898033328603856920) (lf 1466523) (lf 1466523)) (node (lf 1777753) (lf 8265060178308352278580) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3522847) (lf 972891880533196880) (lf 1006739467)) (node (lf 2751782921) (lf 810743601377476654) (lf 2751782921) (lf 2751782921)) (node (lf 13490495621) (lf 6715389547731715719196) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 13959913552) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3473761) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510375) (lf 918844288233209928) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906121) (lf 7379508364282998194206) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 17180983304) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832446984211) (lf 702645109250031640) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573461) (lf 8264916043329066860560) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 7379508371979579588652) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363505) (lf 114358739402766) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2617368583) (lf 17248952545) (lf 135253218738246) (lf 2617368583)) (node (lf 1368227) (lf 900809546275553310) (lf 1368227) (lf 1368227)) (node (lf 1548469) (lf 8855220865286147522584) (lf 1548469) (lf 1548469)) (node (lf 119311441666201) (lf 8265105215404137693238) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217707533) (lf 3506477) (lf 8560262135479863541828) (lf 42334217707533)) (node (lf 128104984289417) (lf 1080959579020197934) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503909063) (lf 7527082315773431414812) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3441009) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715618958) (lf 1080987068958376032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 7527172388865490616350) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 7674737322161552801800) (lf 16175177963) (lf 16175177963))) (node (node (lf 118208171532423) (lf 864780748853870616) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258023) (lf 7379517363785671557136) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353681) (lf 7527172396562072010796) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818463007429755056) (lf 129752305074196) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1122313) (lf 3211529) (lf 135255500439656) (lf 1122313)) (node (lf 125906229502117) (lf 783718705078321192) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 7527172385566955733016) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 8855446071655795523656) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 3522881) (lf 1153056757825585222) (lf 112711552868493)) (node (lf 1417261) (lf 864791188308672547) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 7896107269240841109532) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 140750776918086) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 14161436819) (lf 14161436819)) (node (lf 132504104607917) (lf 6346382602065745772560) (lf 132504104607917) (lf 132504104607917)) (node (lf 936861435992506508) (lf 7379481348182792060968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1648379043718709350) (lf 1153055654153191432) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 48929945329673) (lf 774708756574732316) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362526761) (lf 8855355968876922372112) (lf 4362526761) (lf 4362526761)) (node (lf 14564237461) (lf 7379517380278345973806) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 1106053) (lf 7986667575) (lf 140749300744214) (lf 1106053)) (node (lf 119307280507029) (lf 878297595318222876) (lf 119307280507029) (lf 119307280507029)) (node (lf 450585) (lf 6198808653873847435288) (lf 450585) (lf 450585)) (node (lf 134154915823764) (lf 7527136368864564609070) (lf 134154915823764) (lf 134154915823764))) (node (node (lf 22541666230281) (lf 3244301) (lf 17181802604) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 900812295390167080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 8265060162915189489688) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 10402988040) (lf 6241755165) (lf 6241755165))) (node (node (lf 6346382602072256233604) (lf 3260741) (lf 9003074071839315427408) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 918834384642531382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 8855355975473992138780) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1071975466825269336) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496389) (lf 878288798419763216) (lf 15944596496389) (lf 15944596496389)) (node (lf 132504104607889) (lf 7379400270195359711248) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040730827) (lf 7084360464600666636328) (lf 16040730827) (lf 16040730827)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 872488965) (lf 1693418338862825560) (lf 108862791794726) (lf 872488965)) (node (lf 1286173) (lf 963859940924637212) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 7895918115857467949080) (lf 1007679) (lf 1007679)) (node (lf 119311441649815) (lf 8855256909476329340980) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 92919001391241) (lf 3277079) (lf 1044931881714122790) (lf 92919001391241)) (node (lf 100617059360903) (lf 900814494413422636) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 6346436651858344083484) (lf 1663171) (lf 1663171)) (node (lf 17181712592) (lf 1044920335231418382) (lf 17181712592) (lf 17181712592))) (node (node (lf 96216999387275) (lf 3211601) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 963875879145463872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 7895981169550786134046) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 90169080578056) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626117) (lf 918813493921603600) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 6715371526736136437776) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 7896125290236420390952) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8707836057283482812428) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 13221601413) (lf 17181884654) (lf 2097328) (lf 13221601413)) (node (lf 855771350710796430) (lf 878297595452440606) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 7084324427007554584600) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 7379562420672666271798) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 11476787339) (lf 3309861) (lf 1071975470382039128) (lf 11476787339)) (node (lf 57727112224777) (lf 864786790463569966) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8855211860285916020764) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015240155279) (lf 1080973874818842696) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 7084369466302363254814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 1153012773199069192) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834835) (lf 756688304778575896) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319574692) (lf 7379481334988652527632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027399313) (lf 7084369473998944649260) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347153) (lf 135249460641806) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 130855843250256) (lf 9597689991)) (node (lf 29140078338053) (lf 918841536971112478) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 8264952076524132401176) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 8265042170506912530496) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 86321394720907) (lf 3506479) (lf 1153051260133146692) (lf 86321394720907)) (node (lf 1044931881915957384) (lf 864790095440904244) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120453701) (lf 7379517370382741323804) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1107993268728021060) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638247921714299016) (lf 3252619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849709) (lf 6420151563962208682000) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827885064449117683724) (lf 8855355976573503766558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 7969930263337716285448) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026202252887867526) (lf 963853888912908312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 7379562399781945344016) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 8265060173910305767468) (lf 1761491) (lf 1761491)) (node (lf 16443662515) (lf 8707800032884510294036) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 91270471270436) (lf 1597573)) (node (lf 972861642219094152) (lf 819744752848519196) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557105689) (lf 6715317487938654404632) (lf 3557105689) (lf 3557105689)) (node (lf 65426915254343) (lf 7896107279136445759534) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 135256305746036) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 1008913530189774888) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624304816) (lf 8855446045267516456984) (lf 106115624304816) (lf 106115624304816)) (node (lf 1843297) (lf 1044920334828765192) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 8781713147352444665944) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1008913531129298998) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 6641584558137745408030) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 140751984877656) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 783715955024183312) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320592) (lf 8855139796094808195088) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730767) (lf 7084369471799921393704) (lf 16040730767) (lf 16040730767)) (node (lf 1958123) (lf 114358605185036) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1409392645) (lf 17248985277) (lf 130853024677926) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 1008892084880957468) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 6420223625954293252120) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 8265006135112823734324) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 8707908129171172032550) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 963864889196724268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953832472922519257092) (lf 7084306414808068325404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827427) (lf 1441819) (lf 827427) (lf 827427))) (node (node (lf 96217938927759) (lf 3424599) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 1008913531800387648) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 6715398556030482104350) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 108860778528776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6641530511650192507012) (lf 963877532305375248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 8264898028930557345808) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 8855446054063609479208) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 81373390077966) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 7231862348606289805445) (lf 16510730430) (lf 127556503011396) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 819744752982736926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 8855211858086892765208) (lf 4094009373) (lf 4094009373)) (node (lf 6510288921) (lf 8855301946572114755638) (lf 6510288921) (lf 6510288921))) (node (node (lf 42332338626571) (lf 3227943) (lf 7969885260326791331908) (lf 42332338626571)) (node (lf 128104447402149) (lf 918829992434565166) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 7527055294175667142684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 16510050422) (lf 1990851) (lf 1990851))) (node (node (lf 1225023080250851336) (lf 3359083) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403384971431) (lf 1008918479804039244) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679563) (lf 8264961087021922041886) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1044931879700856840) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 878297595049787416) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098981675319459988) (lf 7084360451406527102992) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 132505178579145) (lf 8264961094718503436332) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 1153040261392826382) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 129756868477016) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 1008895937332641822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 8264961083723387158552) (lf 4228309023) (lf 4228309023)) (node (lf 1007709) (lf 8855355995265201438784) (lf 1007709) (lf 1007709))) (node (node (lf 112710479093899) (lf 3473723) (lf 1153035867104346182) (lf 112710479093899)) (node (lf 7181033515) (lf 963869287243235380) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 8855256896282189807644) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 972886381565771846) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 7379382255796850196496) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871749) (lf 6715389554328785485864) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 8707836055084459556872) (lf 15906676941) (lf 15906676941))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161174) (lf 8855301925681393827856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14430134419) (lf 6715425586424339398702) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 7986913369) (lf 118758262374436) (lf 1597575)) (node (lf 118757524668552) (lf 864776894858919964) (lf 118757524668552) (lf 118757524668552)) (node (lf 532521) (lf 8264843990133075312664) (lf 532521) (lf 532521)) (node (lf 103367511432038939215151174) (lf 8855355985369596788782) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605869320014209030) (lf 3457297) (lf 1153012775078117412) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 810742494416699427) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922736) (lf 6641539521041959993372) (lf 140750441922736) (lf 140750441922736)) (node (lf 1585320401457348696) (lf 10403020812) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 17043571204103) (lf 3375433) (lf 8781713156148537688168) (lf 17043571204103)) (node (lf 130304007577765) (lf 900825483422752832) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 8264898036627138740254) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312403) (lf 864770297587589136) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 6715326490739862650896) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 7379562412976084877352) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 130851279847436) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630683653) (lf 140753864851644) (lf 13288996934) (lf 4630683653)) (node (lf 103364630364308) (lf 1080971123422527516) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564843) (lf 7379454317788934766616) (lf 1564843) (lf 1564843)) (node (lf 1108004270019068054) (lf 8265042163909842763828) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 1044942877501489220) (lf 7379454317793767399558)) (node (lf 2751782949) (lf 1080958479508570156) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 8264898035527627112476) (lf 13758963909) (lf 13758963909)) (node (lf 1892581) (lf 13154345028) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 11142328842320922066958) (lf 1080971125838446656) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668971721) (lf 8855220868584682405918) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 129751499767816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447000599) (lf 1080943082922860560) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 7084324422609508073488) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 7895990184446622285868) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 11812323342) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617319431) (lf 17248952545) (lf 114362497499206) (lf 2617319431)) (node (lf 352291) (lf 864780749256523806) (lf 352291) (lf 352291)) (node (lf 1581245) (lf 7527055291976643887128) (lf 1581245) (lf 1581245)) (node (lf 14564384921) (lf 7896125297933001785398) (lf 14564384921) (lf 14564384921))) (node (node (lf 42332338626565) (lf 3375405) (lf 7969930296323065118788) (lf 42332338626565)) (node (lf 97318121808009) (lf 963877534318641198) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 6715425576528734748700) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 3211631) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 1008923970718318659) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663115) (lf 7896071241543333707806) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 8560172030501967134728) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 819744752580083736) (lf 100615985488019) (lf 100615985488019)) (node (lf 7986405415) (lf 8264952072126085890064) (lf 7986405415) (lf 7986405415)) (node (lf 132505178579089) (lf 7896071249239915102252) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 11812372500) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 129757942218856) (lf 13355901063)) (node (lf 99517145063557) (lf 1080950779504255006) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 7896071238244798824472) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 7896125307828606435400) (lf 680011) (lf 680011))) (node (node (lf 112709673787525) (lf 3408193) (lf 8707908146763358076998) (lf 112709673787525)) (node (lf 11745452171) (lf 1008913530995081268) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 8265006121918684200988) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1071965571220619334) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 734170311808974864) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 8855121781696298680336) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323533) (lf 6641611585233067819048) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8781713103371979554824) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 878288799225069596) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362526773) (lf 8855337954478412857360) (lf 4362526773) (lf 4362526773)) (node (lf 16443400389) (lf 8264952088618760306734) (lf 16443400389) (lf 16443400389)) (node (lf 2007283) (lf 108861718052886) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1335443) (lf 7852597337) (lf 135250937036836) (lf 1335443)) (node (lf 1286299) (lf 900827138327379996) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 6641539518842936737816) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 7084369478396991160372) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 92919001325703) (lf 3227925) (lf 1153040262869221412) (lf 92919001325703)) (node (lf 127005338443943) (lf 819749694678155308) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 7526983236581629083676) (lf 614467) (lf 614467)) (node (lf 141302345441489) (lf 882790748511567884) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 25840603750407) (lf 3391821) (lf 1153056760107286632) (lf 25840603750407)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 6715389548831227346974) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584161895) (lf 8707529810309797806088) (lf 7584161895) (lf 7584161895))) (node (node (lf 10537345173) (lf 900809545336029200) (lf 10537345173) (lf 10537345173)) (node (lf 16308936883) (lf 8264852992934283558928) (lf 16308936883) (lf 16308936883)) (node (lf 130855843971214) (lf 8855301938875533361192) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129856946281) (lf 972874285931233292) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074084997) (lf 17249001711) (lf 15839133804) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 774708756708950046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 8855193843688383250456) (lf 1400987) (lf 1400987)) (node (lf 53332287348809) (lf 8855355988668131672116) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 2885787659) (lf 3178789) (lf 1044949474571255888) (lf 2885787659)) (node (lf 7046766631) (lf 819750800632234030) (lf 7046766631) (lf 7046766631)) (node (lf 125907571875973) (lf 7084324429206577840156) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 14496784472) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 963880277192015939) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 7527082316872943042590) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460773) (lf 8855211853688846254096) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 7527082324569524437036) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 118756785979406) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4764852231) (lf 17248952513) (lf 17181491270) (lf 4764852231)) (node (lf 1400995) (lf 900806791725080606) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 6715425574329711493144) (lf 12684992669) (lf 12684992669)) (node (lf 15101272265) (lf 8855401025763917086774) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957888517) (lf 3522861) (lf 8707836088069808390212) (lf 24740957888517)) (node (lf 792726454291169416) (lf 1080959575597277230) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430036103) (lf 7896017197248293535772) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 972885279906660420) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 5756068777307456864272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 7896107270340352737310) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 7969885227341442498568) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 864774695835664408) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 7527091316375616405520) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855446076609772716176) (lf 7896107278036934131756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1990771) (lf 135249863294996) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13745036271623) (lf 3227913) (lf 17181769832) (lf 13745036271623)) (node (lf 125905692565637) (lf 878297596123529256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564855) (lf 7896107267041817853976) (lf 1564855) (lf 1564855)) (node (lf 1663131) (lf 8265105227498765598796) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3547567) (lf 8560262142076933308496) (lf 95118293049477)) (node (lf 24741897609229) (lf 864791194952532022) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 8265042150715703230492) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 972891876976427088) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 702640711203520528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 6420169578360718196752) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062963875027697804) (lf 7527055300772736909352) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1648378493627318318) (lf 78074720927756) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5972893717) (lf 774704902311346204) (lf 5972893717) (lf 5972893717)) (node (lf 4362526745) (lf 8265105194513416765456) (lf 4362526745) (lf 4362526745)) (node (lf 16443449493) (lf 7527091332868290822190) (lf 16443449493) (lf 16443449493)) (node (lf 2007221) (lf 129752439291926) (lf 2007221) (lf 2007221)))))))
set_option maxRecDepth 524288 in
private def p37101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240a93cc02d24c949de01684b2a4eb1c3c16987cf0e6949ce12a8707052d49c6441926f91e62454909526d868a472a935c485049549a62f3863a86330c6418684408c47188c3405267a3ee2522932c49b0dc212ca931c65723a149863f186f50da5497e04a8881926a220292ec20900d202d21f9c71700da138a1f8c3f1086a0fca92dc6e90e71479612991e4919f233c447c967111d496631384e2a413001c0f1495984aa0af414a92090129234612a817103e20f5414b81c311a2229e4ac88a6a4af172c35143cf84ee06b41e5c3cf085e0f2a92ac4d50c65461e03c9186a4a7067c30352518b921a9a927c789108d46562419194a49b11fc42541e983f608047ed41e583d2004c0f2524b88124912924c25b008a0a02923c46b0d16471a922c41b082e3182921c54f0b3549060b981aea47f197c351523d90ba1a9a91dc42d10a6213246dc96111b5237e47f88dea4730bb419c52378df20a222fcc5f90d0148d60608106a46704d401142b388fa1204159523188f60faa917c17303c5341606e8d04929b23cc4a6426d84a600c4180826ca45b06ac1e4522b818204fa914c0c10215489e8b684410fd60e928aec22122ba1a020cbc1972255489638c82b2a4470dd424a52218c0244aa126c481049908e610f8238a43f0304084521d84be0bcc01151ff80b247fa90dc3d7052d486623a848ea42f17a43f65215802a1b4a909c707099f12742675211893a0194268520f8fea23144b2c95912c948361cd8440a417097438a86d2a413232c43d520788661a02902c5eb0d012306460896f92de21f2901c8cb129148062f88680a3ff12742678093121b24348fec96d10f547ee3cd813f0b3547e636987e90d0125a6384873490e721cc4b4428d8e4a0a3485344b1893612c27c1c03100723e0a265c49d099547de4b6890ca3eb404481e82bb204547ce33f857ca3e3094c13651ef80d202c22f9c5f30d0147b67678ebf10363b0a8f5c49b0db213f425851e9910e230a8f3c54f0af91f963f28680a3cb0ec436d803504dd478e17880c7027d47863ff8838849f073c1274111890a2132086c10d001204428efc5ad0299453e23e914ea38f471c34b51dd896e15f28edc8111095476610e846f0366090a8ebc7fb0fee1b4a8eac699238f122449f894111f5092e110824a8cdb11e442d884b0e22115c2b5c83b0e86125a2b3c5670cda15aa8e1c85b238311e442651738c36409e49788b8893315543c7884d086e1d3224bc83910761f8c37786d2817312642168496816f02e400380b690cf21f4432c00510ce21927dfc36322e53ec6241884e8103015402b805900a601440408fbb1fee40dc81383432396416c7df87191f613efe8e5905b04ba0acc1f48fb1903a4172041c6db04d902060a4805500a602047fc858d1f6102060a4805700a6014404090391f7a40a41a191cb2326418c1f4881d20d102060a4808100fe020c02b805900a601448cd91c10e3646dc8e1858d23963efc7e051c38e3646dc1a191c31f7f20947df51b7894a46da8e1c25d0e360d0c7e0852105a6471c8e182b0a3a711fc42451d18bce18da8e7c62509c547362fb8680a397097438782d3055d47261d18440a38f1294290870d09c547161cd83eca387075461b51c18b1a3ed28dfc4a304b6013401151bd8bce1a02316c5850c5a1a028ddc6f9009a1312484c935121146e64b788c0a36f189c28f84e2919305d4220487190e22322064c22501910cf61a0833d0881469e2a785bd0af921e645e869910f2250a45ad1a7116946d63798774a3670acc38a8719109d46c638c82b0a35f097415951ad82e607828d5c2f106c20d6a8cbc54f232d46a622f8236a34f25cc49b51a58352065c01151a38326068c01151a184e60c828cfc2f106b546762c7859720ad466e81c8fb70b1a40da8ccc5bb2071465e2dd859c849b088409e824ca32b1e6c426519384ba1c6c15951918ee61602443c967110d463e22b8494a31b067c3055181843e46028c5c85310a23a0a11dc21f047522864ac88a092a3259c4a8518992de240a8c3c71b056146164a88967120924ae4b9892aa307226449c48d992e22362497c873125d45ee10f917aa303115411c517f921224d4463517d920625bc4a5517b88c608e284dc72504ca426a8bcc369091d45de1788356a2eb1c2c399473d9042208c836473b8e761adc39e507ba0e2209483d495f835a130c305487590ea257a8b9c453091d45c621d835ea2df040411c516d84be0984220516b85e20c9a8b4c5530d01459e23087731079459639287aaa2c70aec80f516190ea225c0a648ad91ee22664b888ac90ef21dc44c515f84e21164190515d82f6092a8adc4a709521a028acc10304f60ca28abc39b22ab0bc422c8440a2a7116c0ce912aa2a30a34811514f84420734125514d917e232e4b688caa297046c7db48fd90f223f28a4c09f03a20852472c96111c923864b988e0a28f05cc0115145844209328a1c5e70c0d450610e846b0912091489fc8f5227b25cc45a513b88a2123a89cc21f020a117c11c513788d244d6224821b0912036447d822f226721dc458513184360364117912f829a22b44b88894a25b118c11bc21f033e08da895c21f046d44a610d8685089208b2893c21d0d1611ac121469d8aa215ea34dc69d0cd21a6a892c74d087e1a02891c5550b31) (ReplayFast.packedGroup 6 0xb6c92e44d38c1a134a9b4c06107aa0a5a9b3c6f7050d4d961cd847b07dd4d8e37685290e1a1ce29b0c1a522854d7e0e4817ea6bb071c90e535b85b600fc035934ea6b31bb41425357921621c4137535580721b949705353a63a22fa4a4c9490e514d462f5817ea6071c2498148c5918a22840c6517f8dca47c48bf84b2a69f1c3c37682b1055e0a1c8ab8284a69b1f4439b46f98df20a129a5c86f269324542695347a3720fec137534580da14a40595343808214d40595341807212ca99fc6ff05820a52257c037095d0d4e1a9933d8e2a46ba092c173024a48ba8d9c35323654cee01181d7027d4ad697392b4838305c40f881c0a65b1d1c996492580661574492529f91b623b2493c6970cf224e2492c5b9124e24948c491f7253d4ce61cd83c4a66f0e8c90b533585f21b4a999c35b08760bdc011817f266319ec2ce532f8cfe166a996c0c305f54cae327864119194ca623b91448f5f1c2437387af0e6947ae2ad91eaa64f11fc220532591a60a62991c89922514c8641f859ea63f193c3208b72a4cf133c3d192669293252498ed1f724254c6e2a791dca63306640bf52b580664ad298bd17d09594c5621683f490d321a4091531380824c4637584c4a61f1154895530d88ee091a985c03724c94c0623d9300a61311f41235307818a0422982c78d0e754c0e3da8732a6034bf41af52ff85aa01ac05952fd88760faa97dcbe5037e3002434c88f10d14be6302867b0af94bde168806b24954bd637892d0a5e71f3c39d52f180da25b2977c7090b3d4bb64a0859e8aa7154c06452eba31212ba974c55d09614a7e94f84b0a5cf45f496c52e1a31212ca63fc6410c9e31fa96cc6d90e514b5638984e2a56b15748f5529b82e625ca947c67b0b354a0e0738022a4c3048c4678294a4970d148d9c715055d44c601b84b2a0f712148a2497383c6079c23e914492e31c6c271496d8e1a138a4b5c11d10c9259e0f9928e92b3015c4ac4961889e44c24a7c25d23651cf639e907a928f128c970494580e24b624a0c70925691abe03086ae927f1b9c941493589464982499c065253524a6243924a8107094c041466d8cda470a116c21b045908fe10e823e848b0874122426b84a609aa137c25304dd08be10d822e8463086c1184229843608a2115c21b045512b624d84ac895f126c25744b5893612d2121c21d0485090610e82408533095414c429384aa0a4a268c49d09a10a5612a829489a7127426948ff8a024b5245ec8ff117922ce47f88b2915323fc454489b91fe226a479c941127d21be479886e910723cc441486d926a21b2489c9351225224649a8890911324d4444492192c2248248dc9611235225e4b08896923325ac48c467992e219e2435c97110d5247e4b8891e8e8325cc3a048e992e623a2478c9671251218e4b688628e83253c3a046b5928e1ad2477c9450d6919e64998678885723c421548ed91de10aa435c8ed08550016435800490d321a4002486390c60012436c86d000921be4378004a5cb019426751fd80be47f2971c6530d4549ce032927287e712941f942b384ba0aca91bc25b246d09b636f826ca42701949094f83806a3e0a127c221049d479616291e49f7f11d47df51b780ee46da0bfc22302fd0bee12f82fa855f097415742ad84ba0ab211ac21f04690a2612d8288850f096c143428384b60a0a142c25b05090aae12e82aa89c7129427143a584c20e92140c25b050109261108248848f088412344c5894613128d8c07523614ade38b92b6a39701c48e551db88fe476a8c9c079232546ee25191baa5c315d426252df887610dc1f652dd8bce18ca96dc1c500454b661688157016504960928022865701ac12e82d106860aba192c32508620caa96bc5f725614af628092bca5ab00dc95e52d38a4e129431283f2a50f1bc4943515788f6455a458c8b10856250447848d591e62352968c54f0afd480e9018728a59f1c443a186d2a36309741f491b0a4cf499c39452cd8cf618ea965c32d02454b262a78598a58f095419882948967126c259429784aa0a5a962c1430125489603a825d07d24892961c6fd099d4b0601481fd01294afe09b8022a57b126c36c84b2929b220c4a68728a5771e6c7d852b99206025292cc07724b117d62fa8680a56f129403b863109c5234603088d0a56b0b74959c7b90e6d4ac62a78680911725b444552af8a9e188a956c20b007a02d2955c0bb024523ae4b988eb085549fe386927ea55311e442c8494a54f1b0439a52a5a52a47f2951d29d01214a8637387430f5e1dd294fc6ab099d4a7644188f3122a133624e84cca5370f549395299841600f4058526f80ca49bc939518784ba461a94bc205016949be93788d4a52b048c4478910a5271c2c39a529188e60fac217848ea51f00dc0b884b303862404451c96d11451abe35786ab07aa0a5a946c67b0c654a1e2518047250d49c602c927101294a2e2a7859c8133095404c52898fd6110292cc70d094a149492c51cb8686472a943c57909894a162b88680a4ff1bac93f51cf894a1c2c29291cea3fb1c042674955a3fa2552941c2d30f8a1cd21f3c3e307ce1102940c51b0e6d0ac612e82b0a43749c4048470584aa015c04cc7052435025e3a187748003025c0008098a4ff146c399527d8e0e47fa93bc49b24ed49ee44c88b692df0be4220490392de)) (q (ReplayFast.packedGroup 6 0x3ab415d8ec2a9e30c5ca1a54ef92064b02462c6e3076e2312a76c6ed0fa20b6439b54eb887e10cc10f8225021204340228322899f13b426754e98086041aa73c15d007602caa72d24b0b390d2e33f8225044204fc1a58598a9bf0d0c038924b29bd538e15c8092a56b1c0c3d184fd05764ad2a70c06d00823a7c28e86bf09894986198870324c11e363c6835aa9bf19fc9ba8598a9bb11243429246a6eb01e49ba54db8a161b6c163894ca9b3236c47c54d78dce1cda268c1f70c221342a65c6f1008214bca6554bfa97e3ad2a6ac4a50b3146fe3e087349d3f088c11284a30082008a74dc223044a3a6c8df8027005a3a7aa69ceb509da3ae28f4d1e901c93a6e01580271d350f0e02483c2a9a321f404740978de215cc04b520b8e86482aa67c6f12995533613d8320a99715cc26254c780b20b0ca6354c9857a531e1008094a98b024c975887ca7674ecc13654c3808200f430254c1a29a09b2a5fceb909d63b0a9d9c8c711024ecaa5ec4b11206024aa5dc68b290952e638782aea96f18941f74edd894a1682750cea10abe156c74f4ea19d42158476e54b5836a09028f0c45d23c152ce071822ea9630a6c17354af8de21bbc30147498e921a02a56c25f04ba0d52a55c68527b552a68bd804328a1529e0ec81dd0045136e2e787690bce195425b84db0c061a748eb54a58bce195430243c3878651aaa51c2f706b552863b2875d0da5527e3fc87fd0da552760438150a93711f40ef824aa93311f40e68246a92f073c125549588fa076c12354938d0a51f2a48c4630ed216fc2a7883d291f47342bd548d8d0a51f48c18696a9171a14a3e91830d31522645a869aa90f1a6c44dc14d0e57226c4a144db8e56136c29f4101820208eaa42c245061722d434b43078616108418354838cae5162a40c1130b414b3696685a0a8ff16fc945547d889e0364117547b8a9e16023d8d0d91ed213b487540978f62025aa3cc12d09be167aa3bc2a107e151d61b5816aa8e7118c41c5471888e509284acf3f21420b0484a546f81f65182a36c5c123cd51ae37b8288a8d30a7416f546785420b7aa32c29d06bb1e6c1acc35d086e0d62a31c0cb28c3067c11a543788b650daa2fc7690af5517614d83f0a8b71e2ca2b543f902250fa710c40d08023882a2cc19f0c094b7e14d92df06ad515e241884ca8ab03ec8bd545390a61a9aa28c4632255513e38c82ac82ff17bc0bf544d88ea0e328bcc47522f1512e2de86a2a893115c41d544788aa08daa22c4510925510e03882aaa8834adc4b883eca87f07541f7543d88f250ee42a8492a873155c0645437833a08eaa1ac6f30509509e23a9426a867218441d543190b61a9a141c6f3050550be2e9923ca85b209c401884e846323748998230a8570a0c37b86f3107950a607d9180a84f0dbc89d542585da0c22a11c463107550862a7857aa83f13842cf541d90ba4942a06c5572819506e15392308ecf21b4477475f8ece1d7c369541984e20e741e253ff88c2214c23f883b109621343b193fea82f11fca0ac78910994fee23093faa81f03d4a07541385e20d94099879b09060d6aa08c2710789503e0748022a81b04a4064540b86ee09c416f540987360f22a03c2a107d5501642986a4a8070ab48c987950b3d1c5638a82aca803214c41d53ff8e22125a9fec78d06ad4fee42e93dea7f31c943d6449588f2114c42a849527ef45ec18d883aa7eb09c49f893f3905a0c8a9f8c271078d4f46229836327a14fbe2f38634a7db03e48bd53eb89ba1b4a9f4c6610d454f9e32d86a2a7cb06941e453e380e2008a9f0c5cb0d4d4f7e3b5883aa79f12049e753dd8c821a6a9edc18904594f6621b8322a7af19c42b453d5835644aa9e9c36f27a311d424a53c7a78e15929e7c12f22894f3633086a4a7970e0405c53c98ca61a929e3c921115d4f162558562a78711cc89d53c185360d529dfc4730925477e06e811b048a477c9dec8971175134602b84f70e0e025448684d0a45f081491753bb8dda4ee601f8284a5e34a0429481d501694a0629492f091831bac940400183f64dac4608000a28f01bc8a353b78e0e0a529dad3a508810d4e0388352a7670254040800091c7238c19c52b98f6e1cda932c02d04024ae493253ad8dda1cd295ec0292582240c95e5379805a4de28d9c071236525ae01493ac9147011414246b391ea12220e0c87b1146232c43e825526d20f540b886b3052625ac0e053b1876209aa9d7c6e526814eb628184b2a7571f9c1d253a9850e0abc8ab82b0a74f012437b83c3050d4e963a582faa74700b404a538986864e22962c02700a64b124a6c0270df605243d1894d01254e862c2939f8c3e1a02462c8c504dd4cfe198933ea73b17c42c48680a4cf1bec93349478dd614b44a3539b809a4d3a4a3c047128d4d3e167934ea6ef1bac9bb53998b261a029c9c3b327254e5e3748732a72b1b9425853938dc609ba974c6e525d14e463e8852d0e6d4e3e3e8873aa71b15443a6538b87360fba9c4c15907194e1e272873aa70b1c0c14a5383a63a21ea9c0c6eb0a621ce29bcd37901294dfe29b873aa6fb1c342928738a6f702f41988122a6f34b8443e53778a3613129bac71b055d4dce013814326e3014c8fe890d01214dbe03580b4910b2214072536d841247ba8bec4b122fa1ca29b5c037076209ba92ec53d007e) (q (ReplayFast.packedGroup 6 0x573e25b94a4ab9b01d415755cb832a069c01155c98042078aae3c419080231baae2c4011b25570e21d8356ab8322b424455bf839a54a2aded13f091148b622d922cab773ac48aa55b9a27e0912adbc417083230f2adac46908d634d2ad9c1a5079556c620c8c5a929f253c0389144ab5f0bac22055ad8802353aad5c43b086210fc99a55a9887610c41e34edd894e3b72ad3c24b22ba079a3f6c39f0fd956961e383c900920a12ad1c87511f156865598ab50da52d6e5ad8b5d0da5567e241956d05e204f4a9491ab23620d7a18fc459035608ec18f83caab3b15543a6559b873a008aaccc45922aa45b41cf86d287b70ccc1ed823eab170694ab75567901e559a3f4c3572b160d6a315cfb10d021c5c3f4862b1025565e17b835eab2b120c407880b2669564e8319015057640a2ac8cfb51f660aec7e05335a2da4cd4220558f88d6119c6a7558d808a4d62ac2c4692b09562e03882b0ab1308e489580432451561e7c49039028a3eda8f1d1e32456457aac2c4671c05560e0a48f88a33f120c8cf4951873e110235dc6bb0d6e204a461c9511185535625394d4ab0336a4a828cb6aaff00640f3557da0d615dc11c557b80ce0922abcc2390aee40e2abbcf2b204601ac1555575871e411aab9c4b70af555c606382faaadf12dc331860aaadb1214427556b835608eaab4c7970da5463633184b72319559e40586d2aacb17a4301556385ea4e32a2cc66328b155863468244aabf1e24427555d88d60912aadc5bb23b955662dd92d0aaaf117c0828326aaab044c8a255538f224e32aa8c47d0881553e2e7954d896e50829eac45b27a9552e0df868d048555263bb8334aa8f13642cf5545864a0ca41788390aa87098c18347878f061e1c369554185e20c8a0e0c0dd2939018603081c0a3bf11c48ef494d8a162532492c4e712495326a9f95408e6f14ec39b526789e2499a930c05d24c1524610f9490a98f015ca6454b589ee531a9d9c03127654af628092bca54b017c95252f58a9e4bd21dbc6e3076d133e02c84cea87f11fca1f5467813e519aa41c5e729054fde34694b4a7e311849fb53db889a4f6a9d8c45927e14e4601a93b0a67f1bac9c852e980ae4cfa8bfc03125d131fe01c917e9057192c63f474190561d02a9ec3612a79535e22794b2a72b00e49ca543d85a6535a9dbc065276d49e622b943c91831c34460522f8a0649e28b7c069245d0ef610f916e85131bcc1444175877a05d237cc04d0df150ce22b9432a7770b6c9dd53138a6a4c4a4b8c07912e148de0269236a59f11e48e092cf109555060889517229e1c4440952078ae615b4903883aaa7f11dca4b553d89061e5c14f9176aa771a0c2d58698a9671a1ca5955398d0a11343278697230652aaa9bc2392952042aa9ad12b047203048d25533835208eaa98c45d034a54be3ff83c8aa5b0a6c918552b8a9e16f42ce55058d0e5412a94c481027a091aa93c7170c56138a97ad2f50af954963458641037e186c893866b0615548e34486850d2d4c260ef9308aa4316f43505173a2e6090aa8fc245277a053aa8ec68d036a090aa8dc85f231d54660989144a78311ec9e05517890a212aa8ac1cd08fa0faaa89c7890221544621d842f2a1f09c419153e386ae0d6c06093e2aa1b16bc0a654ffa9fe1672a85c7731075542643c8244aa0f16fc968550581b608baa7fd22b00e61662a72c6830d3110ae23382ed08560f4c19954df80d60b4405953ab807e0b5ca784289808a0c7c144456f8ade1a02159c2b3049505d60ba93aaa99f4a042949313298b153c8de47378e1e0b5497f85d70e6d4e2674b81431d493a9e7588ec7043e089418d8ea6876f0edc137526780ca499a970c03925c1480e9018294a6ff16ec921536b8b160d7a965ceb11d8e010ca8052a79d6a3afc2748eb8a52716c475e525f80721b948f8524b805a5312167c2cf1da9485600b92149de71d0c77951bf8a5a533a788cf0303f6497c46340018dca0002781c6e526d53bce2198ee1107e125a770c439087a19f43f6882d10953b66408863a9daf145ca674e899d123ac276ac04529fd3a8e37391be9d133b1c7518e889d4f011c2bc810e9d471f1437382b508724a4c3d7884e9d170124a784e899d8e53ec7448ed72a0a3a3a744d4fb1d163a2415a94f1062e01140038025009a492c76c87cb27123a1ca7d8e8b056a3a9c76a805305923c0c7518ee10a06080405e814301224dc443d8ef311164b2c9ba4ed99d160ad4003924b2a0d3a26a7d82b50cfe4dfc74486f329e20c5c022804d0afa4a9c74594df1e213a2e76c8e8f057e3a2a788c67f26fe3a2415a94f1000e539276ac2c91e213a9e1648ea69d134dfca7d82b50cfe3a24a6f95092a0a3b547475509a6fe0ad4a7d8e8929be19fc76b8ed5a9ae14942cd4e899daa3a2415b8e8aaa03087c1129500a9f30e2c0998164a54f1f1495394f8aa0f19fca6f859ca6ff53ec74387cb056a4dfc1648ec29dab0b0c15e8ed49daf0b2476b4ed985920af476c5505858a0b247444ed79d1e0b0c76b54d78f8a1c3ca6b5503840a02baa80c31b020d53fe379831f050924fe387893ea9f753fca7d8ead0e1e24fc75854fb856a0adca7d54ff856a3b0c16294fb9d5653ec75854fd82ae3ac2a7dc03f29e153e63e286e70ee953de3ff83cca9e753cc75554f588661dd43778838a9e7) (ReplayFast.packedGroup 6 0xd8419093b1079e10d41cf921f02125a7c8d55585ab3211243ff91672d5e0abc9d8839b2b0a122447b88992ba654141ff8c86ab33582c3b1876b0ee21d3c3ff91672d3a5abc157827108b22cbc63c8e6d1cea1a1c06d85af2d62382c1b08eb122ae3934b59969303020f3421a953d2b315ace45588af227a24842b48671049a47646ac56b1ad3a1ffc8b38e6d01b61a1c15782712d625a4c0c083caad63582c3b5969d1cea1ffc8b38e6d0b5e22bc44b814d0226046c83d8d58acbf11fc1cd87fd293e559cb2f56af855e5ab613887ff2b655aae2ef906aa2e71a348b956a985e20d8419156978f1e5a5ab53d22b000e487ab05c4592c1549d6392927520795a568c385a0ac3b135431a42afad3a0abcb5152758e6a1c2c95d4415a2f60c6c41e42af882a0abcb4e93f51b3a49d4afcc4051c9949d61b38e751b3a11641cd847b22ae3a243a7883d10761ff43928ec324ea5a5439a4415ad3a0504157961d07210abe15795f92d4e5a7420a8d9d18f2100c72656a7855e57e49fa96a68f331e641588354ad4f5a74b50ce4d2b6f10146ce541b83a2506a157d6a1055e4fd4adb56a5aa2e0444388961ead435a74b5096a3ab6e367420d8c78ad4310d4a98569f86aa007490553d990be1dac9ec8490ad3b21548f0565988b209ecb2c569b88ee124ab4cc84d10961e3cab356978f2a527ab3cc4590ffa1dc441b5275acf249d2b4ac70b07d95a4e06d822aad23135c2cf475f8ebe5674369568f8f360d7a3f4c79b25761c643f4568d89d63d72b45c5970c715a261cd83eaaaf701a4abd41f383e63c82b43d4151b5d5a160438e86ad07092c0379144ad0311640d380ff047559fe8118fb706624102b3ed233048d59e622c9678ac97153c2d0564980d20782af5c9690e6a55de385884ea6bb13542cc51e388760c82157d1e308b2123c7058b2f028236747589577073611049ae83ef0e320abc03894951f6e046c6ac535daaee0e6c03a82af0e1e40f416282c920223cac13d935d2c9555de14582ad2aee1c3c164903ca3c711642478e0b16562cbcaf5827105be0b848f18e4d07360fb41f593b1078a1c2cb2480690fc61ba401e80230da60894afb51e388b2123c8f19664ac9b00ec05851e388b2123c70595eb04e20b7c0a080a1013e59346ac91e3229559365958b2f2c7957ae22c848f165e05046ce91511d62408c72682bd07360fac79580692c96071caf54f47ac9a3d1ab3dc11b1f6959e613e86e9078d59de004813eaceb1c8c3d55673ace60b0c15e900eace73ca415b8f26ace359c415f82bd1e6959c681582c91e5159be17a959cac971164034964b015d59b60c08212ac7b092cb1e9144ac9709ecb25566b88b209ec0d383c4acd31ddc4265667ac9201a40f35665880e31e2b31c479092557ae22c84412bd6068490e566180d60ac299ec06b2679597e15183eca80f076ca03563f890658fab2ec74f0f59596e1ca83ccacb303fc190565783be0fbab2ac1b10495594e23f88112abd594603a92ccac9f4a3c31a564d9e820aec7ba564b807a0f1220ad64b082a0ffc6c9564b98de0ff461e494f890a253ab24c39d02e60f12b23cc1707fe33b2b22c811109d590e1af82cb06b559062248447198957d621a95f4aba733b422495d2ac7f1e5c3c89598ac7b071491953f5a2a64fd2a0fc79900464afca0f563b8de60f324adc71f0efe09bc438895aac73122420084471b9d58de17c959cac6b15543c7874c854b1e54152884f0e160b92b19c111090a45142c7906aa8e35364a38563189aa1502b17d13d02360f6e1ed867304894fd6b0b93f4ac575704a8256238d1a4502b0fd15b092d550e06c8f88a7eb5844aa193f523c2588cae8961f2c5654c2b16c2770789587e224961f089222bc44c88db11ee122421284671cb2373c3ab80db061158ae1ce843d04c25714aef882d0f36153c8ad862b0b42069495f962784ee0f2ab10d2bf06bd577e22e960aa7eb550c8ca82f108b20504b1095c52a7a457c9fa951104c20e7c3b98763105a1dc436995df003a0422b10c45906c21ffc0d295df079653c441e5543ac425744ac28449091223dc44c88d92a865614224848911ee226447a821b0802373ca3e82ed0cde589aaa1c45d1b72036411481810ffe20f41e5874f2a85589eb1388eaac531ffcab75627872a54c2b12c0db225d5556aaa814cac4710047305621aba25614224848911ee2264b0d961f8802574aafac39d2be95876428845927bd586e3ff9166ac330a6ca8a5617873654c2b0ac8512329584e3b4883aac2321448f0560f88925412b06c45d0ed2582e3ff883cac1346541c84d839b06046c68b560785ee1102b02c4d50b3d580e2cf918706bd580633d8580abcf06941ce95e6abff098c1e555fd84c2566aafdc78b0221567e3cd959eabf33ac48ab55f785ea11021edc21d227a23841ed88eaa5b7072c96d55f5a4664512af9c105047557c6651811b19a557be03e820cabdb1214aaa55eb88b211041e2827b243957a647b8488a2c3458445d55e7838a4d42919c1392465579689f8242a4a7195c2f39252abc711c412252bf82764afaaf0c223073a4552aefc27b03420f2a080c1a70201577608d84712ac1500ea219402abb751c4aecc8db115d575e0d283c4abab044c12455c5882e5712ae9cced2a0a396270accd32a0a3852ae8c40119d9)))) (q (q (ReplayFast.packedGroup 6 0x23ac46d83a888530a2c19a43a988520ea4181562d830a062c437562188d61222b03c1d51022498ab01c3a108810a1e37682868677032c8ee43378676109419b55c990ea4592ad7d13d2bba53147205595adf619ec8ee554b88e25b6aa8dc2652da148560ea926293d711bcaa548eda98a397233ec1c507490f0e44c822c867f0c9c191804526cd0ac600d800d02110abe157845d067e23b4158847b0736087c22082f712de45b48a996032a5a0a6cb0383ed078619f41e3827913d519f623d839b05360fb433e952c878751440ca94a922a61174a3983c3242a49d6ac28b2ea42b125c011870b00d20b9219fc8ed056211ec1cd845d2b5e580ca96829b07da588419f867d078e09e416c89eb1d962084761467d873611743fc87fd105a2044407883f13d6088433e82230cfe078c892921493d7456caca433f91da0ac4b0196072b5e0504157845d073611eca8d962d107620e43b0833f1d2e49d4ac2841913d6597a19fc45d2c5a20e441d87612c4223b41589603073654b4ad7847b22da110419f965f20f6476c00b95c8ac5b23b41588141055e11741cd847b2a365b9ab10c2af11da0ac4b01960708f60e6c14d83ed2b5e050422e951b1d623e2493a962d078e09e4b1057058952128c301562d873611743fe9621ab0a5652b03c3692785580ead792792d45574e3ff9710ab5f585c158551baa02041cb1682252c0d5406022804307894fd60868f9c856323b412682b0a55f1ffc0d2970f2bbd49d66ec80d919ed0ac6b4e82b12cc9228e22e8838903321548ca46f988ea0dc4a8d42b188ba23b4157915305621be49fa8dd9165e2cac67b80d91d2e228c24187ff1f32589c41088191f263e6c7ce883f1f1256bc169843b073a5882451c2af1bb2036447681411f1258541c946f988ba23b4157847522f244ec3ff86f9107a5c4421e839d034a53141e594f1007e001c0f5820c8df3577c3ff82af22a6341422e88ed08ea45e4b82970905623a5cad7839d227606941e586f929e200fc30580072ba50ac68a9845d11da0abc0a0810d0562228c2a787ff107a589c2bb923524ea540475852758f361a04315928e91474fd48a98141055e043422e88ed1b3a1ffcb6b883d072639d43b792748563454c22e88ed055e05048bc82b1044a10f445142b191da11d422e91790282454c157810d2c0e0e74b0182b1000e068401d8217041a4abc0f5560382820abc476845d22a611d48bc9607073e45b4086970b2c0620f43b78792ac070abc0a0970b11da1ff43c942b18282454c1578107002248d4476845d08ea45e4b03839f087645b4086835f05621adc3ff883d0aee580ab03d60711455c6e2238304ae33168426a85deae2f111c18450078366401ab8ac0d91f415c4e0338542ae231174ad2883ca9d30f2402483c6914753a4451570f9daa0f2ab86c011000e042ab85c01d001e041ab16d62d020e089422057099b9e10146ba54df8076537ab01d235020e580c00e8792ae0b32dc2028cecaccb5994b824285850a00fc1e2570781123ccab32d5c72cc95c16ae38e4cad2b5a541af570386be461cb255701827a54a42a7879b25765bfe2ce964b0b764adab7ec2f701de154ab27c6ed0dd20f2a364c4d52c9d1b0636486c110255bee25b8604adf31c64409434f907e0d3ab7bc2f728715bd612f825d06ad55a62aa91bc850b0f14b578284869f0d3c1f647938f2655a20edc5e70caa12dc30141d783b6075c01156f3827a54a43ccc7992de301d41aa56ef88760d6ab0cc39b2c315bb60218045079558b621d82f7020e010cb1647998f320d6ab75c81520795ba62a7955a9e533cd479482bb1e4d5b9e6828f9ca74b1da4a834d059a0a331406d8de6818f031c9d25471a8e25b72b72c21f28465a943a18110adc720ec3b096a49a0b036468256e1aaf602c2080c45b02015b7e2f386090c0e195494345ef8bde1a02b6ec44709115b6e89e88e1047e0ccc0d8828b07d548b63ff922cadb316ec4b8554985165522b65c0dd2a194fae2ce859f0aaa4faab63cb4d169e008a451d6af11460f12b57c3c50dee0f22affc47d07d9501e23e9406aaa30e6caa848eda7aa23b2ad8c18128a156961e386f32b494cb69968440a77b4ef40a548ed91da5a7467b93f50832305a476c45d0ffe086cb4e95b12d8e113c06c82ed2bfe5abc1ca883d0e9e0c2446e88db226651f433796cb08d223b2b63d69d2d8d56c6b4e95b0adaf1da441e55afab5e5abab6ad5d90611589e0d096268ecf0a441478766ada701bc0f055ff889e22ac46b82292bfe0c0ab57c44f078e0f2413181812d5d06660cc83c8ac1711e4b0556d181b20bb418156cfa98a37a2b57d6af045157fe0c095fead9b4b442bd804724695b2e1ca839b11d611b472656c9909a1e3c3ca95a0ad8f0abc6ec93f508323132ad8ce0b27ea56c2b62d22b000e48d2b61c7890a9e16fcab692b70b31595e1cd9656ad83156c9ca56bf8b6a0542b5ec7230f595aee408938aad731d3c41d566988e22384b348338ad6f0f4c47556b5873650fa433c86701295ace75894c4ad630a2c16f56afabb20c0ab4fd5710881591e37786e90fa9582e42c9414aba7083432b81ea855f4f541575599a7e2411aac2c41913dd55de3849576855f5a74ac28cf70ffe5abc15793b10736591aac2d60b0ee21ffc8b382af0282561422c82f104e2) (ReplayFast.packedGroup 6 0x39d46ac8e6d0236036c3f957419b0615aca85840d2e795cfe00d8015027d5cf65978b2b22ce1dcc3fd87f72e475c8cb97c47f2e421e3c42757259b060abcb9797248ef71dec38f87aaae5f15ac6c182af2e5e5bec1578e2f089237dc2348485044245b424488f7113254146378e3cae5f1034b97573b8d0217dc2c057398ec61dc4ab356a5890a08848b696a510755cde23495c0ae6b198cabb9396ae5f5cbcb99cd832e630abcb7d572f9b0615ac1bc95ef22f15c8e41f95632acd57be24282212bdd5a1e45381c2aa1b1ddcb3a4d839032360a6d4c4792445360e23c856b08a60abc42a950b2e46488c65b8d8b1b52360c226868701b608bc45788972a1a5a1a911c45324455c8e2b5845308f208848b6885528925a963b196a48ae31a042b8860891db353caee88ecae431b4cab38795109d5c762308773067e459ab7dd71d2df638bab8ec40d11b95c261d183ecadcf0d8414d847b22ed5b2e29180b0ad4f338406d8e3cacd310f490b565f88921222b1cc76b10be5122247c473091d57c6b538f88abdf45b46375555889258aa94fc5e70cae4e6431a517988fa0abc67b8e2f1cea39b422680db2a0a16bc45788972aa9389612d825d05c131be110854f0d02456c8b387730bd617dc2c0810301e2075cb3e487788ee123a359c3a107dd15ae157856b0d6635d46e196e708ae45e2359c2af2cbe5c94af8965f0ad60abc0a0844f10ee362c6ce86b31a2e11ac24488f511ee44f444c972128fa0bac33482450226120c428879b07260d6a43bd65f0ad621dc35990892b1e58e447a88f7227a100406c844f113208a40c0947d0cd2563c24182af1c4a353cb9081890f36450412182eb18de044c0d8835b06be0b441065089855e38bc46ec3fb1c99235e44b972290ef57c442886b30ad611ec14d844f055e21dc46b8d4308d6122447a88f70f3644f444c947d0cd20914121811303625c241af48d78ad657c414d86b310ee11ec22788d708d6122447a88f7227a2264b90947d05d619a41228243022606c41af883f28b9235eb2f966890ef597c359856b1ab239d4b8e8b2b165e0abc717847b0536113c95d879b101e2044738868d2d965414736854f10ee044c1af964b0b3a10ec2dd92b72a5921de06c844f04520ec40c09089084a0c0c46b88dd227a21dc120814b036257ba844c0d9089e08a41d883b5048a4a7c45b88bb05d6236444b8307029a1d3c3d0955323ae4222b65c68d16562cbc23d829b01b2113c45788db2d96044c1af82eb08620be4184874f23ae20f2b65c8af11b6225c455913d01b2113cb658245029609040a68e6d084a01f40d885a30b6a153c18482150b32399c3a785190af55c7615796c91c5d5b6640892baada30734aea495989ee1c1c4ac56cf8a9e0d14b2596d90b395b2620696b9882631e2b34c40d1ab1597e42a95f0ac8b06247eb562f8fde20f2af8d1950ad534163a794488d6709342b5c2af0ad635d46e186b310a23414a0a847f2da1509642896131d3b10b4a0a4d0588ae0e0c95446b38ad6331474e8d291b72046c1578dc3089a05046f68d050d6621546ec838f1d62450434696ce8d6715ac6dc8e9d1a52046c6f68d0502821accaba4d05855e370c662844d1a0a379c3f9d5050b5e44ba359c47908ae20ec41c876f0fee5b222b5c56b0d66382c157840d1bed1ace2b582af2e4a3a742b587f305da0abc2278851284a11c4af88e2f0d6611c408d82af2c5e59a423f8e24abe311c408d80d904360bb4b9088b7048a19a4339965f28f950961578d59282e5c723f9c2ed02820abc1c787f319463384af88cf708e2112c8a084890d1a23d468488e12c5e0ce4676877711c711fcb2247f382823acc75782ed055e03647c496c51f6e046c6a18d592b6a597c94f449188e612422b5c4570fe628c4516885508f215aa3f9c0d9089e115c74e82af0fe6350c6fb811b05da215423c96692d72235ca1247f391c6115c42a847915b62b642b5c84d10961e542b547f18fe21fcc35a48e39d3a115c42a8479109a212c3bb87950f1e5cc447184712e5d5cc608d972f94de29cc24b572d881a370a74ece9d28760abcb738dc2ae571da42a796ccae5338bc20c8c669d3b3a74b93c8512a25238e176972111c53a76a1d82af1d3a5c9667096b1881a33da74ed43b02820e3c1578e9d1b1639141578df71c5e106463396b12df7100471256b188d2113c10d81cd0492044cb58947d0cde122447a88f711c25bea74ed43b1d3a1034705572181b22264b90866f28f93a7617680d9089e50ec0a0838f1d3a11a42368d9d1cea39342098c79039a092408996b1045206041d8830311ba21dc0a6814b0b6a01f4733866304255ac617680d9089e22ac45788e1112e236c0a6814b06060c243d0807d04c65ac419b4e9d85da0364227821b090a050494f889911ee12246ce8e9d22894a7e06c844f043651f4114866f253d3a7617688ab2cbe238474e8113246a0ccc022803b2d614a7e1d883ab253e0c0ab2fc44b2cbd5c8eaf6814ca9675094aec94b2a87711dc22b943aae43113c10d889911b221ac114971f875a0c0a1a7c29b27820d6421d834eab8709040d8945d2a5a20fcae1571d9a860fdc6a7570f88d65b72b84c43b2a595bee1768469066621ac14583952a295b9e2068dd8ada3373c1fb8dd886a30e84a9640c786a2031ab2fc8ab115e)) (q (ReplayFast.packedGroup 6 0x5f3628c8666af8701dc27157858022001c08356ed8c9633f285dd7850d3142de8d886329e9f42dc27690ba8ebf1b4c17a875e9e973d54be18f6c9e933d3c7a484eb1e9557d622e883c8647096c191521fadda487a90cc4512431066622c8199078e0f2c13081ad2be9066622c8139026a096c13d92332bfa0662ab5c45b2ad54c662f5931897131a143418b88af97141486b555184425542be4c0cb2f8f112411757c1af82437427690f08647097c19157c5af823d54be1c4eb1ebd5f0627c8505219d5efe22d95cb047533ee3258cfaaf7b1ba437683c6af7744fcb6e57b988ba527c41e4f4da132429415c8f4caf6f116cafe83c9078e096cae557b583620c2abaac4852eaa092abd9c25b04ba0b92bd8c43507994d7e2f5935ea44b5ec45c942b38e324894159579384b65e4abd8cb7929ae2e6abcbc0db19255d56242956d292e453cbcb9754af5f540408757ad8c963992bd5cd552f533484a6b8c9aaf4f03dc01157a587365e8e23f83eaa6330e7498c57a188e235ea9dcc6f327714d7e1ce935eaf3f0104262480190020f1abcec009000e04fabcdc5ad1cc55e66ab68485256e092abcbc6d10d8e204abcac903298d5e4e12e82deaf232264a6b578fa1d243fc27c8f669d433a847635761807a0f32688d761082e1004688578d88fe202cb84578b88d222b2bc1d7832f123e3c0a18f30af1305140a38f16af0f01b401f80b2af0b22d412157839f7a3dfc0a48f1886171a2c1858242af03037406c8c9eaeff559c427532787364c9abbecdc717b65234672577b8342064491957798c9e192c61b55838a4e1cf2853d0392b063caa7a1d779214e0b247a15779857a0afc7a756ebadd6410abbbc19103424afabbac1cf0cba18d2bb9c2b720215dc606e976f81b632fabb6c45b043e566e8b6959b0881431e19890c6aed703ec11c57698d160912bb3c68b08d65422bb2c8b504895d8e23894baaec3344c2028d469a3f100468f48d18e062342bafc64117595d763208d56a90b1a2c2359484aeb719ec2d057598d12471ababc6410c96368230bc6890c2d55fe008957eaeab073cb1e86cf0d8a204aba9c377014e058c2c7816caea304c4a4c574f8b4e5af2ba6c59d0d0217a43c948ada9ae22b4b6e56e3890a5b8aa3ac0a728e95c9624c88351076475c216879510991f963b0876f0a9e490c2ce87130da63bcc3f291792e495d1e23e9518ae8b04c483d54b381c61d5ca59560988ae11e4ba391c10f1e1e544259609151e2a34ba25609ae965822b69c2212da6091aba5cd051d115d268eb8838ae8f4f2c8e087950f1e15ac4d989b12e8b11e44258457092d5d0e23b9518ae830e5c70a43e38196160219ec3e306795b9610f961ea7e3067c11d456ba08e5b942b5814127e246541c7572988f2212a788c02d1e215b962b5966388aa598ab3bc0672cee02c2b69d7190881004e00996d2a44f11e400991c11096031c91353b580320e849da419b890a087c231916d2dc903fe07f819b04755c661f29718ad935b24b94456b8ad6411ab9ecf891e56050c7db562b8cba5872b04d16d2c3d004e00c8013027d47e68ad91f88ad715ac15a81412c565822b99c58b238153eea7d8328ac5758ac2299662ae630b8416f80ad0e655c964259723885a20e2b71c22122da5b8ab8cc1792c6d5a9e13b80a105bd58de3f583a4ac5746542b582b502820e3482355f382760d621a8c1c706a157c622f95f29acb117c6b2553388be03fca9955af88ee092aa8fc11b2a3d5136a268492ab03032c8bd556384ca4042a85c1131b254cb618d838ea2f31c5c8fc4e7f8b52054270ac2ed089621aa6d5c5550ee9364eb8c859c9b070da41ba932c9acb067caf947f391b221ac1d783048ad735946c18e151b3a39fc68b846b196e11245478a8d0fe6120c2b5848911ea23dc89e88992b024aec3cd877322ce5434b1b87fb0fee36acb9089eb1b254226230950a9cff1fccacf856a9c2b1fcc6c1856b055e5bec701c79b2dcd35968ca87f291db118422047f39b061fcc6ce82af081a362a3f9c56b08c2360c3f98cf7055e103467047f38fe60abc84484492ac656d44768d431bee3ac46b284892b5e23d26b2c2af1bee350c08d8fb702825a9caf848eda112558cada84490fe615ac4768d3522f23ac424488f511ee44f444c8e150a9e58ac8de8e0313d63862476d0892ac656d46c184490fe615ac7589179091223d447b913d1132541447697451aca599408d95dd1f6e08fc73f81b1253d23b6224848911ea44f4758962b07ee23b2b15ceb10a9e459c3f2915b0ee611fc8b687fb2e45558e8448449055e558c2068df71c7a11a4b1556b18f1255b28bcc7f3208d42266c182af1c1638bc22696b11cda5414455913d21123564ba195dd1ce2594cb7d50899b065ac4844972722f15ac66c1856b2e625cf4a8555ef831206bc7eb55639b0615acaf797308fe71fcc1578ce11b065ac23f9c7f32e6554368b38773107e2034ab191d68fe75c942b583791b060abcba08d431bee38bc722846902361124a8696a70fe638f2a86c44908fe0abc3b98489228223dc47c86690d1a226443a822f1c82032c408854f0afe556442785a32a1a38daba0cd832e4a15ac1bc844d2e821034ba15745889a23d447b913d1132541470a8d650236577411f82451cfe06c4334881124c64f6c64357439c16) (q (ReplayFast.packedGroup 6 0x60f48274f9f89463d5425290489eab0264274850109f612949a6905a9e97026425284a320be13a482a44d3894a128c26990d10a0e4332269c4f509de436204ccf4b0946435cbe080991eaa0b748744099a1ae3d2cbe282d505ba5f0415a90a500ca3e7c45f88cb23ee49cc04c83d12192429438380650d8a1b3c26988129f3f128c86b8f4b2f8a0b7485a82db21325fdc86282b509ca005c007925f1e0609b417e8fe51f3e0574058819f2e155f16be2906cafef5f14bfb87c30f8e4432bfbd7c5307241b2be2d7c109d6128c826434f88fe0d3abe0c4a520b1435e25290d720b143a685e84e72169435e27286c50d7a1ce4251906d09d641327aacf5521ae13ac87f4f5589e2139c86e4f4b894612947a58f5509ca1b1435e8733094612947a590e91eaa1f34bfb4f55af8213dc286850321a13d2e8748f55303e1f34be28f4ab03f128c25297f6af8b1294251984309d213d47ab50e9b03e43a27a5c4a509463d2a7aac6bd0d8a13947aa84a3094a5f143998f6c9eab1af436284e5094a3d5427498409eab128c25284e50d8a1af47a88f5509ea1ccc7ab5845894a12a431958439ea214047b058418a021ccc7b050e9894a128c8748f551ebe139c7b350e9894a128c87484f309fe433a874c4a50946435c27690e8b07f16c42db8a1f305e2602c16c68b08de42ea953c4a5094660b48ad92a71d72139cc1a534d89ca1b1435e84a5269a415cc1e905ea69b60fc276984120d63cf435e86c5269a411ac20c4e50d8a1af439987cd0f9e40e2c1fc4e50d8a1af42519055209660f63e68732b073139436286bd0e65607ec0f84a5094660e2b46c5052d1960ee533976315a160e6c1c8f5109de3d4ac1cc4fb09d23d72c0fc503303d60de12b825910d560d6c118ebd22b560ce25384a30ba215f2c18c0a90a8160be2e3982aa78f036c9e3582d89463ad48ad582b894a129c098859ab05326cc1578af6b04f1a2cba28a60b04b1e242cc58238d3e6086768915ab03f1294251850909ee4332c0ec53b271d606e0a1808eb033014c0a3850b01253d3e02a802b03ea0b0c04a4f499e9e3d225c4c7ff1711601622a953480671b740194ff7b00a3fdc309905cb00b184430790029cfb14d437589409b5f168c2cf4da39cfa36bc3918da29cfb1c943938e7c926b1c5c49a550380d2540a291c52302c25e1a492c05f028a2492019c0333009605e02c802903f60252c0ac161016d1c1615e8704a5731c2495c475b8e7e1e7c3ad429991aa0a62a5bd187296e25c2c09c05503ea4e8ac08c02d23d5603e43e980da312602e36c850524ed4dee02b814326f560267108e4707f638a28bcc4a522f1601e0138149012560162b084b0a74714149d142cd80d600fc16680b2b0071e8439f83010eb5480e37f9202b0033ca416382c1201d5ffe4b897fd8b0a46f2bfdc4690912108419c57f988d61a2c8ea577f88f65dfa94bc069007a4a5abfbd7f71eca435428190f4afef5fdc7b884ed21c15fde27484f71eb55fd65418a8507ee2a02bf9c0670161563616c958ca9c700aca71558d862a56329a6c53b269948463839210afe30b6c76a534d85ba4d32bf7d5c122512ff6bf78bf70b4a2ff2bf7c5b30b5a39e2bf6c5b10b6e2fc2bf5c64f0d354f960d9846f0615450e3299142a59f49ec12152cb8b861a8a5c4c39b27c9258e3d4878390ea24f22b8c685259e2e142b895df2d9915c634292cf170a2e243c185bf171e16ec5c38723259615c43a787730f5a2df44b197e791fa5b72b71c54f04425c9408895170ede1d843ca91f8a59f1a144be89811712115cb7b8855289220e43fb92cea44f0884a6247e588ae217cb0947838d0a2e243c18b850fca2df4780c85521111f963428b890f062e1422b96f70ae225f44c082fd2fce3c0442a84792d324784b7187e5232a489a780c8551e015fa62f8856eafcf1a143c18b852fcb115c42a883a8f071a145c492cb0f062df48b387ff2d9b10345c052cb88d211ac5bf970116f11e0e342857117125b7447d88f327ba2e2c75e94c48ae35f9496585a30d0a25f44c08b890a9e490c2cc87830f361e3c5c791d70b62459c5c396cd23ba1dbc91a96c50da6010c11085e90ae11e0e2a787830b315f9696585a31712153caa9c7950b314b2e2d186851712554c965870d09ae2e1c2d88b8f0ed221443ea52cbaaa61a142d1897d13022e249658b870b622e3c3b4942109825f948b387f70ebd5f962a796cd0b394b2e2a7897d13024b2aaa9cb890d0a153c2d1897d13021c4c3c18b8f0b622e1c965c4b723ba50843a7876f0ec21b4c8eb85e92aa64b2c34047838a9e1da43c1942123ae1304b6b8787085e10cc8fc9216afc72144b09538d8ec24e32b7bc76f0ff620f2b7ac85523b55a4e34486410d2d58a6226822ca16701c4a5c4f4f9e9e141427c90b2aaa718243038519250d10562308414aa4b1a1cb4954df834a58a2a5ac02b296952b60ad94dea9570be4aa943b7806a0eda999c44d295504de09b96f691cf52b4999442b91ce10aa9f1d6f527c504960378124a67701bc99d49678936259a779c8072a491b0e3618ef2a88301dca2057e1897a4c6401157df8f82577abeec6272f855f6e7aa84fd1ed95f6621c94c4a18f431c85257d7889e08babead4d71b8d4d7e0c8935eafa71a143418cb2afa3046cbb157cf88d65472af1c11b2bc5) (ReplayFast.packedGroup 6 0x1b1435e84a5094e0ddc1bd83650e6a166c0898157306256c434d8ac11631262ea5982311302268c36286bd131605841bb837b0b1e1cd483d98310b825d9485d8b4093173ac45a089a29303268cc1a879b16aa268c31e8777046226044c5869b128623f4503899d132229fe22494d2940f08c431e869b128623f449c88990d0a129c2518a0708925414117848912c6032c234874f0b022b42503c2310c7a1a6c49c8899126e23843428ac912c61d3c5038a3d08420ce4089811b16b928f625384a32a0a08bc1f18b20940f11c47aa8a5a93171ddc4d18b55046218f4503869b127a21d451e9165131528f642a8da8940f1ddc4d18b550f362604007801d140e3c0442a810915a2036c7d285df0a6e3eb43928fa106ea29fa503c4790eee268c5aa879b130218f442a8a0704422d02503c2310d0a488c503869b2b9224f2503d7d114792606503898110aa08c431e8d0512c5260611889810c7a286434d89371286238447e97fb0226046c83d89f696ab5af44dcc9b91eaa47ea4dcc79b146e26e4007801d0b1e52fc2dd810916aa036c83d8f4b1efd52fe36286bd094a128c5a38733297e456ab5ed4b30462268c31e879b15c25af42e386c50d7a1ccc5a389a32fdb129425194bf16815af651b8685094a129c2cd982b02265af453c54b3b06a268a4b1c9630d3549d6054816a85330a6448a51ed8302032c11550c98bfe20f285dc4a5094649d25a0c4a7094612a42fa85f30c112b5e36286bd094a128c39994be959b113ca5949c3894a128c4e14ac1928623f449b88e12ff62b324d4d1610489268e36286bd13461ccc560915a934726a42dd89a295833b444e7c83f23d9268e4d489a3139e41824d1c6c50d7a129425185a31346150429f8735015627a67aa98249347168ca028231094a129c25189a3135f166c2be915b02aa3ac24d4d405046202644d790c90b46501411886c50d7a129425185410a7e1cd4055982513525fb24d7d839135e163c4e7d4050462026425284a30c8241ac41f984513d22d044e1d8330a8126bec1c940504620264252800f094e128c254801d20f6166c4d78a6714c2190432785c714da270c4c3863328b220fc08489f701b63e724d7c79b280a08c4c14983920f6273c25384a50b360264345847115821a6449b913d048a046c32089ae95831e6c83d89cf08e25014118868b094a12a431a81b12175273ea028231094a12a452386410c9e2b5c4e78ed90c6a2b040d8982cb0733afc8ad49af9682171c4d74f4b9e9626e2c19c6c50d7a1294251853f015a1cd2c18c4a50946171c2a1582f88d6597a4d4c5ab135160a67cf8b2eb04b168c8fd56c78d0a5b1abf6cb550b5a60bc4dc5765965e2d1c5308a1f167a2c642d596c788925fe2b5ec68b08e25d9434a51fb894a005c253801d23f616624d1c9a3137216cc5a349a38b6e16c44d15613b07e28da5fecbfd0b565fb2ad8c4a5094656c43d884eb2c1313e47a955b1894a128c866968d21d55616490893c8f1b120c3c6554190a25052a8fd7911271546e0718f9ca82f2144a0b54d388d21222a2dc85114e53b6625284a903aa3b629efc851094a005c253801d28b61e242d08b452a2604fa93ad4d31d0d2d162e68b44a14b129400b84a7003a1e242d097272c2a04fa84cc68512c12d7683d8a5a969f1da4a114b45894a129cc124b2f8d0a1a0c5124b0fa3b22bde45a97ea956b11c4a8f49e98c9e19044f44a31aed64fb4c1c428d88c6508cb098af684633e7c5188231165e0a34ac24a7388c24f7a146d12d146208c4597828d14e51b3e4289088851b1b3c14685d721310a3636788511d3a1b3c5878a31051a003c010801d002e5b1c428883b10721dac2ff8ab5021e038c7c04b0f813242945a24af78ed654da56dc0fb0af91b3e3678f9f14612a3e07d956a8d9f2d741188b2f24ea1b3c539c40d30511b3e1188b2f08920a3436586c50d7a008400b800f0d9e007453988f7169e2264ad0822d2f8a1a1cb634a73880212245878417081a11a42358a8f15ee2b6cb0c8a72969f08c45978449051a129c25188f711f2226443a822929ae032c5a785810afa60cc3a785a32a3549d61189274aa375af45a249b390aa58221b8c76b289108c642a960908ea0dc456d969d15ee11341468383070e0df43f28a8f13662ad45a7951b01b21a1c118447590aa02e21b8c85508ea463c1b783710ad626ca4f7c76b2a810a3614689ef030256c4c18583d81f608eac1cc775284560c6518818916b62bdac0fc45128114f4e2429496a79711741e44b5b894612a43ff8608851b0a34597840d08022bdcb0b8b0e851b0a3422b885f277e2d6c954c38725512d6e58783fb30510a3614689b310aa15aa146c6cf0d7a1b143658b5b002e115cc0f88552fca4efc9e593d30eea2c3c8d78a8f0e6a2b6c1bd828cb03f060425384a309521824b04882d2fef17042bd57c5894e128c3b980fd0b015f0625184a90c095446a8893b0a8bf0e6c23983eaa69b09c41e550e9a9ae435e8c1869aa1932cf42d58b46935316dc4d450c59e7a0ae48195071a0e20ecc80b50b58b5a4752852c4a50946176cc185099894e128ca2f4f55894e12a47aa4fe590a61a827cfc21f22b53d5611086809e9729e408d8ae089a73fdc7fd409981323e7c2778f551e964d342694f4b81323e7c27a8f551e96139436286bd0946))))) (q (q (q (ReplayFast.packedGroup 6 0x261e178847b21891b2e21d843107891b1605e92a48d7b099418344a7801e03acbd340f3801e03cc94144a5894630d42068c308947104c20c8d868463003c379920a8133002c9044021801e5e343c9401d8b8e152200bccc50eae3432007c4a3094e1b2c7aa89e904624f7c2528a79004224e449e889910ea267420e8f9f13ee1a1411780cb0132261c0078a370b0215f43a785a30ba21eb439189b8801f12947aa8099130e27a41188f9f13ee1a14010899d083a24e444c822f01961b2c2338a5308d2291c232801d0d8a1af400b800f05e25b9c230836506ae0c8475893a8813327a41188f55094a3e7c4fb86850042267420e8939113208bc06584a70946036ca3e8a6723222902010c0211eaa1294536809913d208c49ef869b2a46168cc128a61152627da4cecf55094a26747cf89f693870e6c4dfc19d282126762528f550d9627a4118802114da1a2404c84a98d0a11248e344a5813227a41188f550d9611ac34584a5304a1a6c49b913d09520912252c4a50d9627a411880990d0a12a4a4244a59f3e129404c89e904621b2cb878a0109525214be28b2e8953044c76e44a593d208c434586cb08d6026400e84a511ea23ec89e88f3048a270c34d40218042195c25484a3133a18124d7c46b061526760108f550d9606944d7840d149902664f4823100423d5436580990c8229b476c840114a5026631e8021013226fc4ce819f2f8126fe4f482310d161b2c235801d094a1a144df8181225222ac44c913d1272091434c89c3822636ba4dfc63d2f8126764f482310c8228aa04cc9e904621a2c31e93df00421b2c25284a91db218d40d89127227a24dc4d780991386168c34c94df1339026631e80990d96100458249af80423b6425189bf290626ba4dfc9e904621b2c25484a50c6a06c4893913d126e008476c868b01324f7c34286990b46270c71049af8d9628341fb8a12933b27a41188021094612a4a2c8b2e92f7185482c46cb8d9600844bd80a9094a128c2e38ad6930304bca4c497b95b62c6404c80210cae2b6c5948f9f15b62c64365802112f608c45a28b370e4616c47aa8a5b013218f400e84a309522864a918685126e24e449e893b227a226443a887313d62c0c23f898108c22e245759629030218243f7942c93032b6c552965d130125ee56d897a8d973e7c365497ba54e2c62365cadb143226744f48231214a1a1459b85b70d963d5452d868b0d3224e4b8297c111321ffc0c0962915d51b2e31e8adb133a27a41188a19214a2cdc2db869b12722264a498aa500421a1400e84a5094e2b8452d897b0ee61b2c51e497b95b600844ce89e904622b8452d8a19214a2cdc2db869b12722264342801d094a129c59095050d971074a4094ba804326bc0108adb0d963e7c50c46cb80423e7c20c89be8043089c01086cb12f5008631e8021001e5f04b8287ff035d1b2e3658adb0d0a24e444c947d13aa2a944f0933315d62d6caef81810ee6549459049d58d0a24e444c8449045a06045ad89d492f7007425284a715d91b2e56d86cb133a10644bd4aeda31e1a6a555c5b70d35287e991893893c70bc41b2835a8d971b2c4d7c9e904611b2e36289af0d7a2d1439986cb2fda0262365cadb168a26bc58c982713c6193c3658a1f0d0a54e434b8f4b15d91b2e36586bd22f6118ca2893ed01f62aac3ba90c920dd3d2e49c88991e9644a24eac9d515b610642098aea93ab2b6c4f0840d13a93c461618f10a3f711fc426518f8b4616628adc6432911435e327898aa18b3ac422050bb88f2213a76ec01d1db942c6818908b06623f1a7d6c0f906413e960d9982c9ea31cac34a4f4b83022d6a6d4c89912725faa682cf4705720b1c8584b5da18a40825aacf97203a0c048404b4781b23e725a0d44d01712b6e42a8ada967b1904a464ae1803a003cbaa4adb803a47024d7c5c7135d2b5e331854095a321548e04ac98c9e1a5a555caab167a1d5c5a34a6194ce16ac53c4a3794ce27dca6b8a40944b13c42858f5093d35014c1189af803a53524d1c47d049500763c4801c9317435c999401d944a08c400e85a3134618f425284a7146e1a144f489af0b365d140898a6108f2262c560c855231d298653085ab14f2521459b4a6194ce5214590498b90aa0dec4c549af803a26bc4f44a37944a08c400e8a37304a3e7cb094a3794c228da549c4a709462b6a530c01d135f168c25284a7094626ba51bca25046200742d189a30c7a1294253879b0b365d14c148113146e16acc1d4a3794f25d8c5704a25803a26462d19452803b007451b915b086620ea4c0c4a709462864512844f0d0a0f8c117401d946e26444c0801d1345289650c8aa529ae2c8200ec63d1eaa456c10f8ec7003a214c118869b128623f45128b37154a1d5c5904a25944a298453c87571481298623596c72dba2802512ca252d8e299a00ec21f1eaa129c251801d0af61a7c1188ad714c128de4c889a30c7a1ddc3a78f553042214c7cf823112c628dc59b96c714f129864dc8b18940f16f4a2949b9943e5b1c530499190aa3e7c4c089a30c7a1ddc5a094492e961d3c75889910462281c1c089631371281e4b18a929323268c5a094490d9653d49f084a32e16469a00ec00f094e128c00e857b0b021744083498b8d961af43ba944893033e7c4c0898b207126064c594b3046226044d1863d0eee) (ReplayFast.packedGroup 6 0x35612e946301aa5e9406c825d04c254544f9825b03620754513868d12b2575a7edc47308f65cfc1c787c51f853f567438f3722da1f142398f3988f60e3a4acc0d908a2285423597bb048503562c194632b92036412d8a0901aa02b450d8207040a07541048a270c8a405c1d88fda840f097413097a281ab097413097a301aa160ca3195c901b22824103825b04ba0b94bc982612a2a27cc0d881d5144e1a344ac83011faa3ce479b882d1e793f5638e89f30286052412088bb10ea3f543e287d10f9e44227eac7ad1465256606c89f30282005412d801b1e4e050c7d98241027e44f41b488f52e1e2852103c25b04ba0984a8a81ed0282005400d83b3076a403c7938fd5028605247d99015027e1634196952d2026081c4ac90168f5f10b41f545838196050412e800d002a096c15a96730f5e160aa30c47308aa45b23d7d461015d160eafe89fd01b62ab4b0982b50282003400a825b04ba59cc05980cb0f5e0ad40a0800d002a096c12e96730166032c15b82c50b0640aaafec0dd01b2584cafe8a20ac27097412d9773204557f615a8141001a005412d825d2ce602cc06595fd0f5f403c15f90190b074d149a1853b0f5e160aafec2b5001a005412d825d2ce602cc15b82c5060240ac81693450a761ebe3d792c8ab9711ec1af55c994f603644fc55af937603644e455ab8eba2134216883aa3a72d148e9559b901a211aaabc78b109d4d863ff9360aa6b0a6c8e24b2986b62ca41aa550d829e1cac34c54f5a7ba32d25d7c2af175d4e36008800702114dfe26a937e892711dc22b8861092548863b99556a2bb11acade95e29dbb0be49c64e618b824b42073c0e722f50c7e3ff831f2bbd396e0da864306152c46240812f048d039e0738d511622121483d824b018251426cac48520f63d2c2a7915c81cf032ca868e6129ea1a2ca9a80e717ca046caf188bb112e23940a68d950b5a3b746e840e7a9ea393ca868e6101f2374407d8e5b2a6a5144341844708c6039c23580cb2ff2491ca3885a30b4a18f43a7855b1caa20f4ad592210a82056c81a553588c63814a9a959b17ca03ec72d80e729ea393c6e8912b08d656bcad8d7e7128556bea868e610d061a2c34c85a30b4a39543cd81330b3e56ae58884d915d953962d694e4ab373744a7a8e4f088e5434730868b08d6087cacd8e5b091223d489e824502261e6c2a7862b2c95566e6e894f51c9e111ca868e612acf16b434197f8aa6b44ac70294f51c9e5434730821f27da44e41788be51cb616b4341848308825d9c0ba8113082a5202a86d40529ea393c330841918e153d642a9662a9df190c34b54e3892e212aa6ac5bd0d4d52ce22a8239296644aaa5fc80d10121b4aa5ec6432a4548a63cd89e925753656176847106721ddc199823d05fa05041968e4f071e3654122868b1cc23edc7c4979d2452153c2de94fe9b2b111c14588b71176236444b83030296098c15b807d05be3652a59d5af01824ca2a53c68b2bc5528606c96d529253b7689c8e5a8bef5bdc11092b10bd2153c2ce92431dba4f8c2fb883c877b118c1de4edd8a9e167492193e30af5278e2a785bb23ba12dc95885e90bd61b4c0118edd09ae53fc9bf87092e2508c617889e306ca0d548b582310641527e2a796fea913163c088548390b65ca2a40c79b233d51663a795dea89b44f4893542d8bce4952451c8531145507e4258497109950463ca878f0da50c7627f8a3686270c4c18e84408f5f0b743d7540fa51e49529ffc02d09fe015ca5e40c18182010c00753eb8ffe5b7caef534188c6293689582392952451412580c1001d125e388883b0e86125a481c6e5149a240c9a053e38e861c4c36953df80a6009cc0d53a9a0d23f1c0a38f3aa6df071c0e884a6a69f15543c7859ca28f4c9c409400f801e451a9a3c00f2efd4cee00796e2a66b003cbf05323801e5eda3afc00f0ebd4c5e00797b8a5c3003cafe4199801e066296dc00f2f7d4afe007977aa54f003cbbb52a5801e566a941c00f2ed948ce0079748a43b003cae5520b801e5d32904c00f2e49480e0079738a3ff003ca8641d7801e075a8ebc00f25b546960079720a347003cb974793801e1e4a8c8c00f2d2d463e00793ea8f0f003c3c350c9801e59f2852c00f2c793e7e00796989eab003c95f4f4b801e48ca76ec00f283d3b66007963e9b5f003c99a4b5b801e56aa5a2c00f2acd2cde0079534965f003c9f14b29801e482a361c00f0d852c8600794a69633003c8d14b05801e528226dc00f09b52c0e007949e95db003c8d24aeb801e503a570c00f27fd239e00788e6824b003c0924adb801e4cea56bc00f24392a9600791d68cdb003c3364497801e125a369c00f0da5008e0078022852f1bfc02b82c300562a9414b8ad7080e025256bc6db268e21f2552c0570db60b0c01588cd11a646e4440826f08260252549c7330e721f4416f4a798a9e46ea536c04100da147427194c50989299e0a391fe94c301249a7452385ae148a4b5d4ef12d5296e007980494a701ac16892ac949b00ac02a8094948f1b5c5094a418db6284a51ec06b05aa4ab251bd17f1206601a515c2d126dd286602b94e294270cc402e9202941b4c5c3944a01a5b24b844a5415d82ba59324fbc71b2fb927a612486310b3d278623584490d0a570411749d58bce194c30149b98bf2479a4cec5b723a9)) (q (ReplayFast.packedGroup 6 0x115c1c78f88840f076c23f80b9029201f454c824d0297097413083eb03620fb412f8a490296291c9de82410d1a2044577414b9492098455e895905da11c40a596db1125076e1e087ef01720504006825b00361c1450d810b03b6050412d80b90782286c0a4801b001a041ca28801b001a041c10f8233040e45bc23e916c94370ecc7c247058282005412e82610292003405895150782081c9b6820503aa1c1412e847b02920f043f7845b04be1e6c1ab82dd0e79272634695e48e0b096c3f7907102821afc006973f0e0a286c08d8a5d14d218fc4e48a6e94371afc0068acb15a618fc56c89c98c16512c262470587663eca0a4c25d04c25e8c12d845b04ba0b941e082b5017200541e881491f0a3e1c78b86e3076600ac13788bf118e232c44092730e0a3e347cd91cf256e3e4427294c68293050422d825b04ba0b9416f800d0036041c08589c90e62087c23181491e7245b24e4c25b04ba0b9416f81410d8e1afc130873315260db43dc89c907da11f4b9f928a93934adc96443c188fe272422d82b50172050412e800d04c2096c00d83d107da0fac50981071f0a3e1c1e085ff0bf63e047c58f830dca3c0c45f88c71196242493984b31f1a139495b43c181720504006801b1392284c0838e9704be116c130825d07d611047c3825b1f0a3e441e08f81076207fc50d8217104a3e4c16e8f8894371ffc4e843c1878218049208f8b040a00e43728f170a065e5493b4a13843e097c1308463088127268218141001a006c05c8f99020e05240858ecb08c645b4b6b8f3892b3292408d8abc8b0711fc8b6445b8172097c130858308b63a5c4ac8a8508e6115c22049598172116c74b858302821b1c35f86d104c2121c7c4838908f636bc22e89588f7f215c546445b8282003400d8107043e160c36386bf04be0054368826104b60524542845b2022272450987bf08f636bc941823315020ec47eb4a13801a097c00a801b08fa073494189c508162a023dfca7d02821efa4e4c14104ba09841f5923108fa29f43dfd73f229628e222dc00d0036041c0a48a850712087c3df845b12b3103454047bf88f645b22c1c0b90282003400d8189020e087cb09946104ba09841c49231001a006c083825d04b659cca8194508313097412d8f85056e3e1a0a4c21f28c103563468447228102e62c186c70d7e1b44130825b01aa29ec05c814908f60624551840d153211746d783c7105a3b420c4c3691581052606a825d04c2052451f8221293611f4a8a83ed1392106455187bf0d8e097c3688451228d052606a8a95028208f408d973f12b227240a489c91d4a003400f847322da115422889fd035e2a640c48fae92b3035454a811b028208f4b9f8ea50172160c53d80cb12b2284c50d8aa308e6115c8b64a1b84b63ecc12e8fb50282121c7db838f0f961ecc3e28fbd2f063f147e080ad07e61b6c9338fba92b3097413089588173097413080b912b311fc1f640b981aa097413089592a2a28fc0f6858314f6032c12d8a13155e1a3405c84e5015a0b7c23f83eb0362286c1b48aa308d610341218a99227a50dc47a982f13f9286e51f814104b62a54b9f811b1f863ecc9d98f188173035412e826112b2545451f8a13155e1a342c18141143602e454a973f2cf502e612e8ead04c2545451f8a7b0d8e1afc368847b2a5a36bc05c81b1088611ac520d5bd0485286e00a86c701aa256450984e304ba0984a8a858304be0f4450d847b1482291e089968e948309842c180d514f60f4412e89592a2a00543638a1309c6286ca9681b1154e28fc557868d1006090445c913d125e23d452092730c8a1872520c47b119a46e405c8a41006209b492f9391272641447ee8601210502e653d86bf04ba097c55183691c4a02e498183569483096c755847b22da110cb104a1b947e050412d8a952e7e046c7e18fbb1f6653049394a1384c250fa4acc0d51392104caef8a988f7f104c54c414988322a8a06ac0d50f7e052412d829701b23c9a3e1d03f06970c0480842979d560c0476341498b0603543df8a1304ba09841f580d90282003400a801f052e168c0a480b1148225648b682211d4a078c26a834a8293160c06a87bf04c20a5c0a480d904be291a14bc0cb04ba096c7dc8fd514361f0c8539029202a1f14bd9829720c51f0e12e825b0f961f0c16f9023202240f414bc9c501120a5a50dc0d901961b3435f877522f62904ad7916d01123af42dd8a1a9fab036412f8261148f3a1c5234fb981b2050436686bf001a005405880af1f721dd4520916d0b763af27dcc7311c4a1f2c3e4906a9427037406c81450286284c793c25f04c2291e2208a4188ba118c22b8a092b5e102c50a4a138282003400a821f1d0e3af451085bb01612566758916c8f7f160c065814104ba003400a825b085a11cc23e847b2e7e25640a2814314821efc1c782df1c4a561c29d80b08f7f0974006801504b61e745099011201e3c9c80a82dd01621f2c3df901909ca406c523901c94270c045094a41819608e4ae44a1384ba003400a825b142602c4bc98fd505c9284e3ce825d09ca1cc47128a41205a41dc83286db14261efc8404a418f3a1f2c3d9902920c62904833495988fa11ecb9f847304ba003400a825b1f663ed41808fc31f6e0e3c1c48fdb0f961eccbd98fc11f7a3f1405886db256a499c7dc851d1f75) (q (ReplayFast.packedGroup 6 0x5243428449056e27841178a75113216dc47b893909121a6457786892db229a215bc28f0562097c12d80cb01b6036423682b714c511b6224846b0d165b1c24481452b710a3e15892790292097c12d8a1514ae2ccc34585b729162a8c230828f0196036c7ea8328851f49e4158868b02922ccc2db8a1529162a8c23086850d3224e444c826104b608bc115844d030253dc5734251856249e40a48251051e2b1450a8a57166610ae34282918d16529c2db8878851f09441588149051e11a41588251138a49e40a48141051e0a444f9868504be096caaa8a6f226a298c06582b7947e11847ed429182825cfc12f82610d16046c8ae8ea51f6e3f24221844109160e3a147ca0315ba3f04521425184a2275c93c8a150292280c23481410886118422e8489071e02e44fe8a0911ee3abc75997411e510946158814124f2052412e800d04a2006c34289d720f6110c230845d02260e3c08380b920463e2454e80d9019a2a5455b897515462a642368291051e16dc8ea97ef2c5a466c34493488563271493c82af15e610345954149a4f20504006825f04c2096c00d82b10292041c215845b1d2e3e241b682b708ba22c6241844088570ac412d81490282003400d810727490f4e12e825f1f190ade0a0800d0036041c05c81892fe90526230814885630504006801b056e0f4c08383c105621dac52391670fa6088496b942087a70adcaf68f9301720adc93c89c5274a116c1e988b108562b145018abf08ce22b2458d079169910ae7c48e991d2a10ac51685ad1f1e1f4ca89442b8d0e113ca6b8961226616b4595842b16150f4e22d8ab313fa2ab455185ad225e583a15bc141056e173c7c983d3274a116a1e9c141056e173c7c980b92e7e49e44e2825d1f0e3dfc74a8e99274a3e041e9811b15b22b145018abf0d16583c57783d5259d0f4e52b8a4313e6293cb078aef08920cbc1e988b08b9f003400d810705620de452342b782825cfc006801b056e041c1e082b1148e1ef4a3f42b782825cfc93c800d002a0adc7c9838908b6561cb9e85cf01653e4e12f825b08c21dac19442b782825cfc12e825b1f0e3dfc7c282b704b63e14b9f8f7f04ba3e1c5218a3906620aec7c48f970f723e4a15bc11b056e29f28e7c25d04b63e147c38f7f1f263e5c19882bb14f90dc642f87e508ae0dc4a9b517da2f6050436686bf22125664abe87749d933ab475283311d91458622497eea213508c1e050c5888e457254eca0f01b22a72841c899127254ea83ccaad163a288456790718d0a44da815c44d2a093e0e26a940e8cb31964965445b9f06116a541c401150540762d796252c1d274620c840d13a1271642989c4a02f2bfc2368ac4938b1a9433086c7283a1afc35385c30e660504006801501625ecc12d825d0282003400a80b10d8e1afc39989ef15222a1c4e2872301123cd2809c25d04be572a7f4c48514253f6e3b9832889170c6c421848b027d3f062db96c687af1114ab3413f885a005400d8483108211fc09f8fd707ae2cac2008b0a87af3f04345825f04b63ed41eb8ac51666529c7de913d019624dc194953b1fab1dcc58e4fb58b464a2c5a843d7ad8e0f5c501917b01963f521ebd6c704ba42c408d8fbd1f6a032c1eb917b141d3f5e52b8401149d3f067e0899896a316b42db8b509fab3f047e2cfbd08022afa7e0c40113293ef6a53811b22c129be224848911ea23dc89e8899045e19a43428a6f15b2578c4d8431b8d8e122c21686bf04ba097c12d837706360ca407c815b02be03f4a2984851f5e1cd44f74faf950a2a4451c89f9151a3ee45444ea3a102419c3d290788e7b097412d902f203a0aec83c431b890a0ddc245831b0b46172c0b093ed1d462a1451c89f92d8e2a3218dc31b1f5e0ddc421882d0d8e1afc2cf8165001a005439a873d2b0602d239ec6c70d7e1cd400a80a909c6195c39e4fbb88921a1c1164fb98b565b1a7d9c2490d8e005400f81650b3e3ecc0f380a909c53ece0068015039e135405a4faf86ee122c216815702aa097c12d832927da044c0988faf1d4627e27d7cfaf0d0a3a8c5428a9114721dccbb385ab15113a8e363825d04b63a8a7d7c6c704ba096c4298a8d1d473a8c4f74f99a34e5fa4a254f8d89064ff2592d69316493e2e89e97688c7f18fca914f8381b2036c5564f81959e298c08d89a49e73097412d89ee9e53003400d8107141e2654aa18a9c86971f0c7ca834b1f113c9e233846915de297455f4f198d1647624ebc22113ad3c5e7b8900d03de3fa2577c46b08ce293a571d4c51649297612e825f09022972569c85328e5275e242916c83b7076c5718aff0816275a557c479155d2b2e2f892849583197c1034aaf84be098422b90c4954f0ad4549c6c70d7e1cd252ec12f06a9292627e917c948f1dcc23083229437097400a801f04c2078caff81e693df6004794902b057240624c3d62113e5256605397928e0b119c2348abe88b727f406e8a208783003400d810721120ac2119c38f04ba59fc4c742078b861a820edc1db07f20fdc4ee41db93a20ffc573414b86c2261a0a4c36713dd02e60a0800d002a006c05c845b07821fbc0a4814b2646041c7c482dd10423e4a0a5c25d04c211fc0ed814900fa116c05c8141001a005454c814b0442545405889d1040e08cc3988e25070610645734233801a006c509916d020e) (ReplayFast.packedGroup 6 0x1a1434189e309b6267c3ce85b7094632bc65a915b2f9d128e231913922f651441c990392af240fc2ba883d206a4e9c36e9011007212d4485887104de0e9c251499f916a278c4cf93d50945267e4e28685133e32e226dc9c50d0a27f44da84db197127f64e288b50d0a16dc4da81ed298a3af475885bb302a32c40448e8693c7115c4e287e5116a052434286692dee278c65c85b72fd624dc89e91d9294e32b44dd8ca893c727141de821f08ae5bdc0a48141047a53144fe84b70b76479ca1080ef0ec2278a4fec457138a5bdc3f288b503da19a434797790cce283c34d8937227a4764a5389fd1411283e2d985b71b49282639d814103da02dc6c28d7d0e4602247b649fd83da5de43478667028202dc0a49707137636424e2c6830d0a32cc23188b5029227f46cc8479138927f69ea840b1b1127762f386552c3922d63428683116a27746598da71872494ca2387ff1b3210346c449dd93ba27f426dc14909b61a14a6285bf292232c42d98ebc93fb277445a8685292232d24eec8b502921a1433489dd187632d46d69447043e118c6b285b71b365bdc6b9846b2dba111c8ae88fb2282360447981130a9e1a6cbab85bb241527764fe91670ffe422423081490282531421c843f13ba5c741c891ff257527f60a094c5087210cc4ee83931d6127760a489c590aa538c56849b5843e53124d8c46322ce1dcc08295f1274e551245ac683116a30e434186851966511c6cc819f046a10349578d88916b052434288b5180e118cb7b97e3187e16dc9ee8937227a529c4f58c2f137630ca45ac8b5133f1da40a48851241122d60a48685116a115ca2396f7197216dc9ee8937227a529c4f58ca9195a215441c883b0fee1d843c991d2916b1a1445a91670ffe3594655840d195d22d60a08685072626c423196f7133e168c34885b30b6e22d46d284b70cc6508441690ca933f267c0a493dd126e44f4a5389eb136a363c6bd89bba5761e6c76e8b44936b11acb8784891ade11145c48d6c936332e44bb85b7133f23ec47993dc930f30d4b878c2c92ef329cb878cae916b16cc2db8cb9187e46346d240f78b6e5faa075c5a30d0a5f4c4fc84330b6e16c42b8854f19621a048ee84b70cc602a42a085eb01ee03ac26c8022908b11acbd0483390a6507a191c3231d6220ca191c461064520ce12f8261065e23b23f9c25f04c2177623c84408bb3117c7d643c18d8e1afc2ee83c082b30974819825b20420cc48238fc906fe0e140ab815502b23cf47ce906b0572015ca6d8a7b20fe0c043e29086891713e4285905f0b1641aa018c03109150bfe12d8b55156e29ec16e8ea2817f0bfc05f848ba3d247c222dc25d2066210c81741e1802a007c26a935d0cf618ec92a865d03c1110e223844913f90f76271859e87831764399432f890a0cba1a3c6e527fd0cbe8238251065e214c1a34349942a2b9c006801f2bde27721a3c25d2046119421c8843090611fc4209041158a2bfc8228331100e2b8c1a3432f865e04fc23f828f15050d1e5998a5716562c743458245116a54ea197c25b04ba0ad454991f4851f1b1c35f8e252f2602ac3994233827e1b3435f8a30827f05241198251133226d409f828f13ae11742068992851f05244be84490436097c130825b130611ac24488f7051e0f048108f9d1da63b44220846108ba26344c982ff0602421c3f9883321210a3e0a4897d0892260c235848911f623cc47b889910a626c43458571238e5fbcb63953b045e18f432581810b4626940659595133d04fe0a4823312fa09444cc8449043609742328483090a11fc4c7973f132a122447a828f10a604fa147c46520663b4c7e4832f066223ac84683dd108a424a128c45708f22154768916c8467284c23c8149051e3fa450984832e7e094409fc843027e08ca147c1491fd2260c8bd84631426005400f8853090611fc8848237265a26540f0900712ed05260a48a1308fe49e41478349068e2b9a1a4d3d502910d1e147927907f62bfa147c1491426271414782af15e60fdc23f8b0a86471dac19142b1a2c640c2147c28f0292118c0a0801b056254dc15bc8512b310ac60a49491051f052450989c502820a3c158959909160adc241825d2e7e290c421967e856f0524509847f0292284c2418149056244e45a8917b01963f12158c28f029245ec0658a13056228fc55b85b71f7a120c54a42b18292284c231927902820ac4823917d04a20d1c1a48fb48563052450984652dba23d489e848301720a3c0a48a1324f2050412e973f071e210c42090232cfe41147eb8abf07be449a147cfe9029109468239599071d0526128824d051e09441588149056e28cc4f985b70d16110c22d89bb130e450447a88fb022644f447991270d3606c431e8a090c82289a504c25d04be53149f7843926d63af24bac25f04b63f6a22dc0cb05621a2c0a48a330b6e094412f825b08b6288423086832a760ca41909767127a1d3c1b0811310ea1ea44fc877707fa404c5074443856e0a3c0a089c50292003412f8261003625d4221844713fa26ec0848e971f123e74245844093770a3c22389fd088609444e281490d8e1afc12e825b21121dcc523848b2d5245b439a94f313f125d615b814914660a3c4f982b10b6e261c47a88f911f644f444b88f3224e054434d81b103ee01f431e821513750ade14782510562)))) (q (q (ReplayFast.packedGroup 6 0x19c2fe90730c02023e411908e80f7155c2fc406780f6019c6b7907c80f7019c653907c80df484c8184067a08a019c3758fdf1d9e01bc298807b011e3ceca6792ec811f3f7c033806f00f641a47e3808f012e4bbc9c040978dd64df2047c1470052014c15a82d905a6407c8188da70762023c43e80612372400c13792590d5641742798a6680f714c47e389471f3600bc5348f3b1b4e01ec15a82d905a6407c1d8809680f7251c7cd87d10dd64cfc95c88c10e1e422c82e9031057a233a037c0671f8e1bac7ef8ecf20e601bc79d94cf008214d416e931312824174845849d00be1c0403d89470e6e05847cd9031016600bc05e825500d2400c7fb8171269501ee76794cf0dd614d4976406fa0e6019c7e38fdf00fa014c01481fd00de083c15a82d905a6085c80f83b1012e41a49d48509012201ec43e905d2372146c1378b6f0dbe32e40b24097a0623f1c02989471f36606c43e887b2372232c135826f04da0bf43559085052a025c858420f9f8e1bac10787d1128e14b495c88c11f36422c82e84f726e5083e7e3807d20d24ea4284807b20ba23043e7909280f7014c048887b23ee484c9b8903124da422a037cfdf20e607f401480671f8e014c03e800700de400c03b807520ba40c427b870700f6083c9d4921a841f1bac4a3852d25723e6c9b9908a80f713dc0148053056a0b649608a67203e21f483491b9128e46fc9c88f9b06024212037cfdf20e607f401480671f8e014c03e81b1041e01bc15a82d3206201849ef808f1f36251c9d4406f80fa41cc037901f09a240c403d82b90e1a146c61b933f0a1241a2268cfc700a601f43878079267e41747fb93a909ee4a8a037c00700fa41cc7e3958d1f36050c037807b0c723fdc3878b73267e0592037d58d29e21c3428d9377267e29e42bf40679fbe1344033807300e23cec82e9031005201bc80f90451afa41cc61f84f7298e24349084d7d85b214c4468d2f321251346268901f11a241cc29891bb0be23b3c95848d19d9e134480f8d7d20ba4e6c8188fdf11a23cec01484f72706531a6bec04d0a3625b4a62937691a3361482244d19fbe134481887c5a3964112268c4d120ba16343e2906889a341146c28f3b006a3b3c3e2906903f6134427b939d20e5134615c927080df41146c28f3b057200ac03780732006417426890730bfa17ec7ef908f03de23160b888c48f8b41146be907d1b0a3cec15c87c509ca13cc284905d20e625b42cb85fd0c4e18348458fdf11a2400a3e2cd7d20fa41146c28f3b1b4e0ae40158057012a21f48dc9393211e1f143008fde8f8b35f483e90451b0a3cec01580570572369c04a887b10fa46e41d8826f0dbe42143e2927f1c4b4c7482e4da7840207ec83985fd1fbd3616033815705ba4d0a6bec82520e635be2fd8d6d9042423a6b2ccb3211533be2cb8fc699734a1c8424cb38b1641a2524c58b211524269d790528eb7231c48493ae877f1bec3d182b509fa4b644a591890db229249ca802d203e3cec1ddc2d720890b161648f3a850b4bdc84582d1058a407c01f93ab210a329c299853920a641a42ad8821211e4e9c9b383bf07763f7c142803705fa47ac8c2875a994f20948394a37946e3c447cd8c6f81823f7a61fc06f00e63fda61dc5e9256130cea288ad30bfe50125d8c36722d52e8e231883c97131ba437388348adb13142b6920096c7140c9324b5b8016001c0f34b558d3e14dc3334b518e121bb416c92b29187157c36f826d1186600a467c33126f6233c9db4b0ba666460ca5e435583ae54a2118c47b085e0e841d18aeb04610a9e23d82f106aa0a9c2308b0b15d6088cb014b0b88c211ec1788eb10947472411840eb8bce587200ec01d0d065f4c231912b0356067c6c4840b18710076243801d2272121c07587ff094a121c07587ff003a128ca37840d17492bbe32b936095cf0b24c09475b8dae1d6a571c4fd2d1925de1be897695bb1a2c8ef497588c225d255fc8512b552ace01e9502953b194c96e4a9994264d02541c4832aad29d623991c4947b14f451e4a6985ba6072527c43716b5291e0738cee8ecf09543b34a31ad06569a513c03725d5283e11193b4941311f463747e989061fa23c3c46928e11d7e3c3875e93fb0d0cb6749e388fe46924c3c4812de50ea620f83a892ef11849ec400185860002361c4612d4912d623f8f9e81f71b4436140eb803a118c25184b501f65c3c5d180eb28de102c4c340fb894623ec479897701f651bc929819f2ebe55bc34d85b1175503ee10f84a3298a2d8c61d80fb27ba168c2d8931b186d25de47d88f311ea44f410f846b09465474a6297eb0b4616c46d084b7175a03ec8f344b5803a118cb6b84a3176251bc20c8c3e81d72e8c6b681ab3079007623586850cd212d44bb88f511f644f44798243048a278c0898cb5036a301c34284a30ae253d42d18851197216c4075928b19625bdc4b484b70152198c00e497792ee459c3ff840d1955278e25185710d0a27e42358669048a044c4e2c5c1298a4cbc112822309be129c01184c323e5267e7d88edd297d136e2a785c10b3912d634289f923c2422465584db10765bdc3b0897711ea44f425a97d9116b52fc42544b5996a12d44f5847f1959136e216868523c232ac26d87fb0969136e342842d23c232ac41a876f096b27e41fb8f9f1959128e4e288b50282) (q (ReplayFast.packedGroup 6 0x1848478063905a424a030c001104241f2024c09720a64d544874037812e414c01c800120fa0aec36c8037121e24548dc88d504de0fec9394037800241f403292c2800300048188063203e012401b8f3b012e414c9d7890123ee0184294821080c3411403088d080c700dc79d806320e64974801853d27760124030800120620fc41ea8d91208a1cec1be84171c8d018e03780631fbd01be01b8f3b00de02ec834406f806e3cec030936320ba01240009031012e414c909890f231212bc2ad855d210a5fc47cd406380c24e9c04740498092018601b820e809313941564037800240c402b809720a600b415e8049006e234c4408913298e025483981f520064964108404980c6407c04b905309ca13b427f905d20d21c342684037800240c415e8057012e414c01680371202242c44194c7012a41cc0fa900324b2389201bc03720ba018c80f800120620af402b809720a600b403e80491f8e05142c590692752024c03790030d5e018425890451fbe156c16c8e8b210901be000903100ae0af404b9053009200dc82e814500c6407c92c9073245e423c0378fdf12d612bc36e8559210a411418b92a080df4e9c16c9044809300dc82e8063203e025c829858d20d2411416c958d1f36157401984af210a3a2c7ef403780c6407c12d800120620af402b809720a600b449993b724e6400c19683d100de245444194c7006e025404990731fbe07b40a0804902e601c47a5801280e3018c80f800120620af402b807d2752051429b8b51208901be000806e80c7018c038887d040346241004211a4264172100c09712110516818908b21624e12038c0012062015c04b905300c63c447ef82bd005a531c7a790732006496482e800120624d4c9c985ff211d018e0009031208a0af402b809720a600b427284ed0a0613fc82e907320d21c3492c858d0fa2400c9cb83d5211e4e4c45f88cb0526162c858400180020b4c822403789da605a000c09720a601c47ef80631e76000401b901f208a472c3e88fc700a64e1c7884037a08a00dc0318f3b239656347e381431f3500de000814500c63cec04b905300e23f7c01b870f208a472c3e88fc700a6080443e91b904224eb480f421185863c0a100c7d1270e0242000d04500e23f7c04b905300c63cec83484ff0402000480f8145006e472cac68fc71f36014c2ae8091144e21f2100c7c5275105160318f3b00e207ec7ef4063812e414c0388fdf006e3b3c9ad806b203e52e419680631f361f147e380bd017641a42ae8145208a4bdc845820101ca0c04842943d09ca14a4362905c840315743728889110e254c482980322fe4214272943c817729a48224063812e414c767935b203e1b9403594b90e1e598423d83d100e23f7c01d82010176472c8d9834d02a62cbc9a292ff015e4174272853d038e41cc80180630421080629d94e681773f1c01d806b29721c3cb30847b00e241a405d820120ba14a4a56930511cd0806801805b012e414c767935b203e1b94387966107a201ac0388fdf098e139c10890730a7a080405a42119fee259a100c0711fbe1c3c10882010a7a496c84740bb8076025c8298ecf26b6407c372870f2cc201ac0388fdf25e2417427380bb2261080604b905309ce4c2c05dc90123ee41148fe8075a5ee422a038c70f04ba02ec30680711e7628f40359661007a4a0483994b908f63fdc1028ab322de04948a24071846241a404b90531d9e01f401684ff00ea400c02a8201203e29849d38071211e07d49d486e1012221f48c484b10ab6157484282cf1f35080603a9003046241a404b905309fe07d4161890280eb08c4834870f04ba3b3c0b980752b9a29841968287203e0d1482e925920e6080414a809720a613fc0168053028e0c7404a8f9b10f6010c44592ab00450d16767807514c2407c38795cd050e025c829823120d213fc016807d04ba016451b93a901264d5443e423181761c3c04b9053068a3cec15685370a4241cc82e8ff700b257341438b63211e1ba41188734868b02ec3068a3d0a764a0483992971fed08c63e6909281771c3c04b905301763cec11887c51f8e0ee483493a909fe14b41438bab02d60dcca1e83451b4a42143d0908a8a5b025c82984ff00a600b49ba95cd20ba400c0fa92a2877308c41dc44d1a9da41121dcd38f20890ab64689044846302ec79d8ecf09ca08c482e852500f24dd48398a61050e407c3e2809720a61b9479d82011f8e09ae02993788463139404b905301763cec016870f098e016411890b3297257341568fc7200652540fa826b27524a8a135c537042a18e462c8c270236171c5b942318f8a02ec79d828709ca09ac11842879d9e0b0c80f904500924d64143834107724552135c0bb1e760164272809720a614dc83984cd121e24548c48883245e52d484793a7203d08c679d8059012e414c01693a9253a024a05dc25d00d600f4a5c832d04624a5c0b98ab309ca14a40118141024e417405d8fc700be4a54266423180d652e4387966108f63b3c9ad901f20064d941f7823109ca14ec294906920ba018c13542958f8a3f1a135c09720a6133448791892d82421449f9044846300f412e806b0e1e59841d0802329723b3c9ad901f147a41cc04b905325fe02d4093823104d6417490a928084d7131c27486391b4238d41328dde841f3cec16e9044812f) (ReplayFast.packedGroup 6 0x5fc41f838b014e06261f681da811f0944031818902b6023c1058284811f01c4047818900c6055c15a8211046102d62cf86c7001a00543518527016a4f9c271428580c606240ab82b500e208c60bf838a8423018c18d825f04c223b2105c25f04b610cca7d4201802a007c0f081ea831301c412e825b154e27ba0acc063049a546418d838a811f0ad4038825d04b62a4c810907f057640ca038c06304ba096c100808f00e2056c5ae4071a2f605649d2820100c6056c03841598036018c1bf800d021e082c1b9818902b2280a105c08f1f390626031837f06e6056454a80e3159d0566047820100c6097412d90332042056415d908d0f7241fa047c20b0402062403185cd070e0dfc1c2837304ba096c3de87c90f9e08440ad8e61239e1cf4ac9959104620a141438293052a023c198855f201e0c045564295952a22b4567429388d211ac521428780c60dcc5108a030abe023a142caa3142a038c58e4231847210b450942118f9e3ce4100420f8d9a1b1c35f86d1165656845a68ad92f1628b2105c0632e8e546410081890b9a0e1412d807102b63ecc3bb87bd0f72116c81082bb20fd08064288063070a0dcc3c4820a8313018c1bf838506e6096c0aa8201031229ec10590211f3a1ecc1809086841729f40ac908c84030804031813102260e1c1bf838506e6062453d8a39108a5b7447a913d048a1a2c3df420180c60e1c1c28189150907d66828f47212e0b04851418980c6055c038c25d04b601c20bfc25d04be120cb474145843e117c8b641378f1251fa060c68b22b902ee22c93268167170c91f40af8b86167204bcec70fe5023e12e825b203640b47e182bb066241dc3dc908080c7097400d814900c604fc1b6838306f2263c4cc898d08d2111c176808f13060874428828d12fa173ca0a93a508fe26944ca94d701c622ac74c96b71f0d023eb93813e80eb179c329863680c701d40a4898904ba003400a825b00c602bcb394075827e05244c4800d04b6006c4bb87e506e2263408389a512fa038c0c4407193de1f3c5ae406f890223b2031c149133205244c4814904c254c4204899280c32c648d640539b3a344cc168d8e80930a74af94037a30e42da019c17100b6218a016c05b017a21a2000c09720a6000483e802d09ca13ac27e85050a0241748348f3b20e600cc82280610a460ac2019c00120fa025c829802d0a0a3cec27e906909d64174019901f0a464112019c02d09ca025c829800120fa13f483484eb20ba01bc28090730a0a3cec01982090416400c7ef91e5117e232c9b4903100c24112019c02d09ca025c829800120fa13f483484eb20ba01bc2828f3b00da1404839904500c20584818929901623f7c00591e5117e232c9b490030c4e16344b9402d812e414c000907d00923cec0299069005a21f48c49811210a424c4168d6c805b000404b80490066014c2a19069208a414c79d802d006e41f436c981915ce3f1c801807100ae40c412e871b0686573403182cb2116407c37d83bf0f4615743948f9b129603048dc91e51fbd01c60008033012e012402985430a923cec829907d15ce400c313802d006e41a4c0c8fc7012a601c0f681fb1f36286c637405380923cec04b9053000241f4c0780491e7600dc019800120fa025c82980710a3e163426a84d920e63f1c02992bd27463f7c0f681f72536400a038c09720a6012479d800120fa417402c92c3301a243a031c05319dd01268228037012e414c000907d0db20124842806320d21e942ad8a0d000241f437f86fb00ea40c2031c033000201c483e4049a756407c047908b25ee40c4024800120fa00cc031908f103e41cc2938210811f025c82993ab203e00dc000907d0db21bec500800120fa00cc3d1906900e314e46534037a08a000483e8037057e40c201bc033000241f414282c4806700cc79d809720a6000483e980d006d01be000907d0df6292201bc0331e76000483e82c9000241f4653887d012e414c0198f3b005a424c01b81ed012a015c02a80592062400c4fb905c806f252c43e809720a6000483e86d9006e1ca437e86fb20ba01bc845403790fa000483e8ecf0e3e00dc82e806f21161e8c834869f2742199a037c09720a600cc79d802d000241f42cb8fc7303232ca01bc90f012e414c01984cf1e7500ce822800120fa329c0199031006e4174038901f05a201ac956806f1fbd01c6166803f000241f404b905325ee52b44a2816121163e6c7e390690f46249201bd045006640c44b8806b04ba025c829800120fa0b44a56918726ea04dc030907300e23f7c47f890b10e2023c01f8036811f01ac12e8a2b004607541d0817e80e300f494b802302ee18da030d4ad05a24dd409b8341230e0f4438d832b1f8e25c4306806b04ba000483e8a530c4e3f7c801817100b652dc0f883a10386008c452803f237200de8f2901e8067000483e82bf006e407c019908527564112019c037203e000483e86ff012e414c36c80610e52252c8c480331f3601c482e83bb2f0e056c8224071812e414c000907d0dfe1b644a48061806e407c01f800120fa025c82987a5208a41a416b852302c2605482e80b300c246240198f9b062a5e148a9828080c3019448792c2806f000483e86ff012e414c15d803720ba08044a592d900c242143d2879f1ac901be000907d012e414c3ad91e480c3))) (q (ReplayFast.packedGroup 6 0x468a107c00d1411082e0068792840300348c841e1801a463a0edc00d219106be00690a48313003425a417f801a3d520b0c00d1e95056e0068b4482b30034b0f4157801a2cda0a4c00d1d3d05160068b20827f003458c4125801a2c12083c00d160502fe0068aec817300345754097801a2b82049c00d0249023e0068ada806b00345524023801a19b200fc00d0da500760068022802b4ebc3729356801b0054b09800c803700d4462400d801a023c4288015065e284a006c015155e006c00e800d002a3ac482389d108ba007c197916c803f005412e825b2fbe0b8200dc00d012e0054758832f22da11741a4400d803a007c006801b027e2174047401b802a097412d80a705c60f040b6400d802a0c8c006801b021e041c2ea9452803f007400f801512b205244cc401f8126007c00e80150d8e1afc12e825b05c22564b9880b92022411c3da87cd0f820f4c8209039207e230c53740b9829225f204bc851011d024e0498096816b112434286412eb1025eba2813e81271b1c36893d3229e204cb58401f803a024c00a801f012e119c7938f28812f005455780b515fe11bc04b8a56816b1c1480b401f802a2abc05c801f133202d41e98ac508e25d1452b40b5802a2abc05c828f1331007e00a80b908d6007c149898307a60a3a00fc469002a003400f89d7229e025c50189cd08ba06bcb228abc812f00549e783d3027d024e00a8322803b00740a48988803b00740498fe913f1024e1288a85003a005452e8a7d08d2024c10d832314f60bb4b6e90471d6623d447b88eb1132025c34288531519025e12d8015064640448238a7b04c208bc11687c303020eb4418882d079a2a0200ec015003a2abc542401d947211ac0a489890126122447d88f311ea44f4047885310a22a34548868b003a491cbfc85ab048a5a4c3258a8902262a2c9bf8a868127005412f825b088e112453d85d913f1023e00a904680e3193c8e34063a12a018c85782b91ee5018e16382bb1e89015e341982c806310e4426402781c6576ca6b4015802a00c42a780630b82023c12e825b1da240cc810802700e2015c2bd91cd106901c6013801500c600c476885c102b6056202bd06b0ab205040b28f3d0af20d1c82a4027802a018c01885c100e241aca6a854f011e05040ab81551f3a479c12e90331e7a015c013825b2042025c41c909108ba4e4c1d988c715e62be444085b10125025e76891cc80630054128808f00e2018c04b93e12e8a00c403180b506ee3eba05ac6cd0d7e1dd441d4097802a01c4018825b2042094404780630d9a1afc006801b085a1184a8c8775021e421c7ce821106020dac55681610abe083c2e5906a8063118c119401584a2025c2a780630b8202d40aa80151086167200ac09700c602d40aa85c10062023c03881410d8e005405f916d10625534a6284e3248502fe2ac86c704ba096c219932f25163ab47558ebd1d0e02fc1a38eb50af220f49cb85fb139d02fe272825d04b63ab47558ebd1d0e286443e887f231223c49ca85b91d6a3a9c28d87a51d8502d604b80630b8201c473091e7106202d405f916d096e2ccc58a885325262caa05fc0b500c6025c73088310b8210e42328843017e044c098917b1f32295c50a8b2b0d160914342913d0b062104a5d8937164a192c0f08b14817f210c26d8062816b1b1c05a88430872018c04b85c10a9e00548ee94c509c6166205ac063028a0dac04b8e61105a20c405a85590062023c509916d088608847438293002a3a6c10c80630282096c2448e971d963aac74288f50dc602fc47583af0fc2483c137414580c6025c05a85c1006201c4a7c40b581fa25d204bc08f00e2018c0a280b507020dec2468211012d02d6047807100c602d4429817f0312044c0aa813122f6083c0b08a63163a2ab4345970f052656e20c4c06302fe214c038808f016a00c4006801b0312043cba281650b46083c0b08a63163a5b1c51041618d060584221829303b616acbfc8a3f115a27ca0edca33115a2ada0b0cb3302c228520c4ca1310821b1c4218463043e160c031974500e2023c0a28ba3016a05fc1c5803104ba096c8bd815f05ca167c9cb852504020854aef81da82ff04cc0bf416195462b3456240b580c6097c13080b4828b018c36686bf04be09843ba837b016b0c6c1bb88ed028a08844298fae8063023c03880630d9a1afc0b08251016a00c43ba93ed06360ddca8c94531f5d00c605a825100c6056c0ab8161011e01c40a0825b0ab2082c8f9928b1d563a9474b8e7d017a3b0c36d803105fa20b4219843900c6055c12e826104b605fc41f838b014e0f1c0c4420b80c6056c0ab816102b3490c8f386c70d7e29b205ac06302b60584968806302b6055c0b0825f04b602d4219932f29c20ca47508e97052e2ab205ac06300e2097c13080b5063623b205ac25100c6056c0ab81610d8e1afc8bd820b22da210c998859f14da02d4aef8230816b0944031815702c2023c0388159016a3eba118c06302b645ec363825d001a007c05580a7035e181496997dd07e2076a105c06302b645ec128815702c2023c03886bf04ba0034130842d08ba20bc10582110156029c2628231107e0622118c00d003e06bc998860884232a44544875714f5082e031808f04a2056c0ab816100e2050412e8f95205a3f0c05e926105fe018c0ab825d04c2) (q (ReplayFast.packedGroup 6 0x27d40db8a1108fa5952039c0f7036e06d43688073083206c452c89a31601051e1d992b081df126c250849f1dd63ba4493407388aa44ac0da86890936127c0d480ef285201cc53286832302032c323814680e706c4039930c81df06c40da8455090e06dc3448073261a261452893d5032e460452580cb05722994077801d0a46125c34d45238942127449b892b0c2e103c401947714750ae624d849f0d0616b40a3c6972b0a1592039c2b900e6126c24e90490bfa416207bc6d101ee051c20c849d09421a2430c892f12761a6c34b86830af2125e5328a5928521f944c285b714ed0ece2f5816081ef051c07b8419142d03de24e84a10d121864497893b0d2e121c3418a230fca28d407b85b8828f127425086890c3224bc49d8931115222f410e8523048627ac21383b30d06051c101d279142d051e12184710482051c93c8496828f051c5808ac7163e118cb7b832e828f4c3c0c08203028e1a6a368c0b3145e15e4538852324f22cb2366c0bf04691b1690281608d53118c23e82c28c8f02cc53885ab2c1629da11cd74512fd02ce11c86c50166277c22dc661280902ce11c86c50d522c9c0598b1709361274323845b14b249ac33697451336022482c90491e5e01049b6445b8d5208e43628b270d1a02cc58b864708b624c445e951d08e22b1c363c85323291b1642d86a70d4a470cb998587093612748248eb924011afe2c285f48d5f4c3c10f91c310b650c435285870be91aa632994048bff248c45994d68b7325fc50b974313e90ece250849d076514b624d849d0a5915d69ea89d2847330cc2ba8239144616e4c17840114ca2c1c20c914f13c916e62ba82390d5e269c2ff85b916a616d4391849b093a23e448d850f0c7a50122dcc5750472215ca8985c914ca16e435446af8aea08e4357974514c91abe2ba85b9280915d62ba863d28951aaeabb87328cdb41ec2cb97988aeb17fc2ba872309361274a2988530b46143c48c895d0f561eb43bb874f247620ea32dc85323c115d6a178575146a4f542068afa8bab5d144db4575a85e126ca2988532112175455c89b701b23e742ba90548bff02cc11c8a07167517de22e848c8bb3153c8de85e7044a088c2ec81d309be4fba2ecc13f003a130c30245cf898600722dcc63d0472198432989e50a462d2a2c1c1bf13d6409c30c4239a80a507411c43f988d211ac5224239a8a6168c2c18239146a1a1c24d849f07f22c4c04b8ab901c6159449188b32f8d0fe611c885307f219844f843f987f2478457d4583a83a1984329863d047227c45ac852314ee15e62428a988abf1bbc3ae855b859e493a29ac6f510691446020806d016108e66198239280a14d42ad89910a21156e31e80b30a46194c59f45358472501431e85a70a22148c429840b0ca6478457845238d1a116c81397ce8a2314442918239280a14d4346849d0ab625e44f3843910a6172c8778625273e1644423455b8cb626b429ec85327c114d6429851104721124343846b043a128424f8ed30cf257a2288d4050a2219844de4511847202cc50e85a7280a02cc50e863d09361274429851108d6245c89e951d1452476c1ff8a10847308e4245c53520f508e624589f508c61e7424380b30936214c268942304724f84943932d217114d6429948928a5146e0e7929e8a231c8c287448b8a46122c05985a714be5d144d0448b88921a1c24d849f091610b423288531076146c244448ba80a18f434380b30936127424f8853058a14d4426846108ba14f448e89230aca038c55485110916143a29ec8b329ae2a7c1fb8a9a8a6b11fca0282c508ba14d429dc40d149514d623f8853109a212c388849d28a6092c8db905e8a5b3adc75d927f1d89146e47b874f0a3510e621c84330589134624182c483bf077c26845238b5e148a294c49b093a13542ab93ef219e12f40a243b3876624b430c452788c60b12291c49b093e583c34393c68a4312dcab980350ede559417f42a786ca0a9a28dc91f0ac51386408925489a320448e844cf8152059225ac0a9042512c624d849d145212bc2f38eef219e18cc34084bb0aaa0b3a257c4d51451129e42d86a4892f2c7c4cd9455142d123623f82c488b7128424e81b50c31110e41f835e87ab0c4408543d38d361caca4e43c1925212921dfc54f08c65bdc1de821f0d0230ec1058edd0bd6007c0bf96fd2c96138400e43bb87364f2a1dcd18320550ece24f84a10cf10ebe23d92de870f100420383fb18c10e16039896c8707063c079437d86c24f021b8c1d70495005601c801486ab118cac4434d8f1217341bf876b0fb10d262de9242868f10d48b843458b7a4b2214cc0650532484a030c5b7291500360068060854f00341534343801a22d21a0c00d133d0cbe00689ba865700341aa4323801a271218ec00d0bed0c6e00691d2860300349b742ff801a4f8a16cc00d28210b3e00694be859300346ca42c7801a125a162c00d10650b0e0068a4c857f0034a5940f3801a03ca15ec00d094d008600680208577003449a400f801a003a15cc00d14b50ac60069346855b003499d429d801a4cd214bc00d0ebd0a5600693168527003496d428f801a47e2143c00d257d0a1600692a684c30034919425f801a487212ec00d2dc9096e006920884a300348bc4233801a480a0ebc00d03ad08c600691d6843300344f14211801a) (ReplayFast.packedGroup 6 0x8e428740b3884e471a033c00d0dc61a1407584b11d8202cc075800d0dc61a142588ed310a2108c3458697127222641168181093612742968eb71d7617ec3128ecd102a019a075c0b30bce18f40758679295e0d0c41c87f7058e211cacd8158858f0b1c17f86328cf3179c41a883b0ff60d0e216843306861d2442640eb81d618f4371868b001a1a1410d84a1093e2144327875b116e19e4412852c8eb71b8c059912703624744408840d08022b9457789d881d702cc31e86e30936193c325927910a22c5c4ef8b3501d616dc2d5899b04062c7a075c0b324f2581c58086e3001a1a14c1681b101d50ece23f96ba81670034371868507661cf425880b3093612747608eb72f9a3aea39ec6e30c9e19044f343b3a4f20ecc593873788021034584961715e10ece93c86e30d1600343428641076612c421384230e6e471c5804737a4f21b8c3458641001a1a14258842708465a4c49c8899045a060424e84a1126e24ac30b8803061606c449e891b227a585c39b840d0e7a266caee92bb158d1cf640186e3093a0fc425a8b1712e21cf42d88efd10a22cd225ac66309691cf624d849d162e207428747378846109c00686e30d0a471c5744729806a20d238dc0cb0e9e3982383c0cb27491c1626b8520863720e441a842f0ede1d840ad831b242e082a37ac45710aa20e2371c0b324f22cb43718af508021064586961713d91b96428972328291b8e0599279081a2cb236fc47f1016213a36ec5ed0fd905664268031085a0564340874510751b6e3c08abe8db315543b191248da7195c2ec464790222a0a31ac4c109860b640a381db09c3527cab644af88d25552039c4d50a9e16ec2cc400d816600345178073095e2d5c3248646895f02cc0068a2f225a003405985e700e618f44f6865116861384059800d13da101c586435181420d4404f801c87f30514123407b8b7655ca006c3f9001a1a0c51180730da6192c50e94df141649e42068a16801b0fe40068a3500f616dc36980730c7a192c3208a1d145213542f393ef2eea06c40ea89f5305a284203dc3f912fe1b4c1fc80730c7a192c03d8a1d025a04a4054813f042d01ee36983f900e618f43258641143a28a405485c709aa3e0c40496310b3e12ec16c400d87f21b4c039863d0c96190450e8a29095e17142f386350392074c006807b0aae529425e801c80f717143c4935c801b179c31a81d303aa5dd4102800d2c62089403d46d387f201cc32789bc8da320fc16345cf8dd21b9c5d143f980e644b432793d524f2173c4ef40bf89be02fa07bc21f237a51e42ab80be80e701cc05980f707f22d5a323d12d13d90fe6059927907f22cb22dcc2352dbe2e8a0d5c1ab27d608d21fcc0b30802103420c8b0d15ea5ad44f640f781ee0fe434192790b722c7c20c912d13c9157e42894230abe51ca2dcc5b9136a03da2e7c40d0832274a2bac5e7090a0514ab682470b2e18ea1fcd2790b7203dc1fc821f0942127c2bc8a59043a1a2c4938427061606c489689df27ca2c0440888e30bce1a042c8863a892f179c3ff81ab0caa181a1fcc5b9092e100420b84190b9e271c4ec881108fe15d4a9a938b13820fe4bda45cfa2a603da294c5292379125e250849f0802103420c8ae513a6453c525821d0d16125c49345b980e603dc93c8b27081a1064578915313cd160eba289ac8a5319542944575890a2044b2b44b18942127c10e868b124d125e211924684731a6c48c893a84075314191822504463ad409685ce81ef080c0398a2901ee28d40cbc851282a1e242168abf2b36098207bc19713ea11ac0598a2f0d1608e434d8937128644f447e82452e1e044c4ff80f712fe578c50284830f3646ac20b89fa81ef065c4fa80b3145e11ac34580731452122421180f70d060c8c511423980e628a40598a2f0b62287432a84b0832f01cc0598a2f032e168cb938a350b6e16ac2d8897f1446287409884af2485065e0cb8a1700e628a40598a2f0d3624dc4a188e111fa41ec089813d140a5fec3bb88e3080228420cbc073145208f424e932924d6065c42c8a35090e01cc51480b3145e12742dc85b7233a42ec314863120b1065ea8b86290c6243d2039c1970406065c0598a2f0d12125c1d98a1100e611fc23584a1093a0c2c34b81b1126e24ac30b88030471125e0cb89f5032e01cc0598a2f090a1a24250849d0d2e24dc49586170c32200c0d883d9142208e69c5849680e702cc0cb8a2f0d12128424e807324f2285c2ba81b10c3224c445e9127047227d22bac1970aea49ac4fa4575832e49e42ba8a1680e7065c03982028a4724bc49d869a80e702cc0cb8a2f093a12842c1892b0c2e1a2430c807307b2148a2c1c0b3032e28bc3418a23126e2aac51a87692bbe125a2bac197016628bc34480730766148e5089617092f1034505445588ee06ba1d9c4a1093a160a0cbd12d00e701cc4de8575032e215420689de832f02cc4f681970d06279423196f709361274a11947323c21d843fb89d3003e0ecc40389d906361c4c87a85fb21a90ece24e83fb13b2203c18d871321f9065e05989ed093a12840cb88030765065e05989ed093a12840cb83b38c2e24bc49d86890d2d065e0cb880713b221544ef840d13a60ae61cd922c832f02cc4f68689094212740cd89c1109611fc2c189d881ef128424f821d124d01ce07b81b500e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60447b88fb1132247c47997c7019608e45fc85ab0d3618f41ca840d17a90e5633486710ffe577c305874f278908e68b3854f0ee65cea075c00d173a49e45f597271802126c5c580eb17f2081e456875701c6535c21295d92e2d03ae0068b9d24f22fac0ef8bff2e4e300424d8b8b0892121433a86730cd208842a797010d022f24103846905da23d447b88fb22c223ac44c88d911e606041ca97c7019608e45b982ad01d62f541d68397060a2f842f5874f039a580426181da81d7577c22e874f105a03aa24dc00d173a121424d8b73295206ba24dd27908322faa213c147063908e6bf585a30b6208e20efc00d173a077c2458bfe83bf00345ce81df0936127c5dd8beb2b3e109c5e4894308d223f4244844508322f548a98b72893f126c5f5820711f623cc21342078802081c5f04427801a2e740ef849f1802118c110953b17f20ef4b7b8147084d127e0ef800d173a1276428819a893700345ce82bf03bd0cee23491d4840f00345ce96dd08d2105c20c840d17922eb45b9961917a9077e5c5820710aa2fac2248851180215c40068b9d06762eecacf8bc908d2077c8ea433b9716081c42a8beb089221446008571001a2e740338bf90a9e5c045e484692dba475447b85a30b6222645f9833b2f8d0b1e3b5822122ce153c2df948e840f00345ce86c3171600345ce8bbb24f22fac1038bf92f16019c5e495fb1801081e00682ad173900360068bff093621545f582c7040e0adc600846122722fe434185ab2ff211145ea8417080210645d68be113862dca006c207001a0b1a24dc2c7040e508c3b8818924f2126a103c2c708c2081c3458bff0046123424dcbeb08022f82103cb8b09362fac103885310a22ffc60082c703be5b1a103cb8b09362fac224846b058e11848448bf9093a4fec246883b18022f843a783ff09122dcc47c88752e9e2fcc3328206893b2ffc163908917f2126c5f58b8b093a3ee4600449d94e60b1a24dc2c708f221540119223175a2ffc7808bf92c723004a9d85ab127a21d48e0877722c9108e13e83c6858f2eec163927917d6118c211868b0935108e163846324f22fac5dd842309372ffc42984d128462f2418dc74f0635108e163846324f22fac235821f1776108c60096dd11ea23ec89e88f3048a54ec0898bf92dee109e61d92b105b24cc42d185bb0d36192c5f94423858e2eec93c8beb10a2508c3a7919517920c6eac08786858f2eec5c5927917d60b1c3458bff10a646545e4978b29aa2fe2163d27917d611ac5c58bbb13560b1c60096dd115a23d447c8bf9227a21d4122824308462f242138bff10a6515c3bb87910f2e00d4394831b0e9e2f843d483ff0b464fa45b94427800611acb6e88f7113215c48b097d702e2037c0164423a4f22fac5dd82c718020cb41c7842317fe214c823442388d65b7447b8899171622b45fc844f0ae25b1c92391612fae168c2d8863d08450b1e4288e9d10a22e2c5dd97e3058d108e0c080cb2b2a2fca1a1cad728710b1e5fc810d2a35093e17889b106c2488211cd1dd17e5077e2d185ab0b622fe45f980ef8ee65532075c3cd04c65c6a033d51f2a75003642995988007019c83d81df0dc6000c32080ef0c962cfc39e9279164e18f40338221001a04e409e813515aa03ac09f84af169616ec0a381032b29077e0338485292e019c001863d03be1b8c327927913be10044ec40b3859e15d2001c003049e019c00686e30d0a5c9c059823916a65c048b38adf157244dc2ea423980ce5c9c05986e3000608e43448b59058e1004589423980ce003437186850d2e24e444c960f0ba902ce00186e304720d0c2118b4b0d1202ca211c0030472093c03386e32e02459c059868901d50d0e00686e30d0a126c24f85ab0d3624e444c891f29ae158c3a78003049e577c41e8461081a2a6a11cc2390832000a11cc003080208e416389d881df160c03340eb80ce0034371868515aa2ac4ba291371359000e03392790dc6000c34484b08007019c93c800d0dc61a1410d84a1093e249c1a180032e4e2cd2001c00d0dc61a14250849f0436249c2118697127222641178937125649e424e80eb162e000c0778f0f0a323bf2001d27901d62c5c24d80030d5a12742138ef11db614c4299852b1dea3a3477688150e4a253477d883f1ded109e93c80eb162e1e7424d84271dbe145c93f8eff1e0a1e8c40a8f07107e3c2a213d2790dc6126c250849d0a32149477188150c2e3b9c3128b268687093c93c849b093a3c2478a8ef91dca214428c8b3501d62c5a127c00d0dc61a14250824f0d2e127c10d89270846250c47e84270912019cb93800d0dc61a14250824f0d2e24dc4959279093a2cd43fd87f701d60b6458b956d0686200c30b8b26849f019c93c86e30d12093c258cb272e4e2cd40758b170687019c1108528849f1b8c344834300ce12141108737039e4a7c12743438dc61a24200834313ce1ffc2058af086870b1c03382210dc600344ec83432e4e531486b8b130b562c1a1a1c7ff15c90b1ea4d806684734f4c03340b3801a112437186850436128424f80b3124d019e03386e3058e08e43208a6a858f019c163823914d50b1e006806724f2296437184a1093a1a24a9189371256186430b81b110060f64528847f271614ea11cc06724f229642008a512c0e10644e040eb8dc6126c24e87230b62) (ReplayFast.packedGroup 6 0x5e4006449b82365d9a0bcd13908c6093c0bc8e13084f518c7de4179843e1a0cab39767088a046c6fa819d0802105c70081791b01093e2bc824f081a3502127c57908c6087c0ce8401082e353468a8179a64e09c4365403981de15e473981ed001a093c6eb8179065a00346ab8039077e39aa04ad64b0b76549a01cc68b0d0603743ab953b127224f446c891f112e21d418385690ace05340a887a90f5a5d3c9fc80390a9a045c38f809512aa1dfa127c0ef0af2355c3458e7308c6087c006817905e2120c12784411cd654ec49b913d077a11bc72583a107a7120c10f846305e2110495d879b0ece0d7ca99817e877b120c220824502264aec3cd876706bd05e6a31886281df03bc0bc42c988c6087c1de96f71876051c16c84e1049103be164800d07a603bc4388868882b349c2368cc281df0f4c164800d01de41ec08984270832305484c8c4a87a70b2400680ef0af245ec06583d3082a109e2db8822882b10646138fbd077e31621e9c00d104a10646258c85075b111c2db868301ba1d5c1e9953b0ce215a449188fd11be0eb21e9c4471272250c46c88fd075b0a6421296dc8633118c10f84268593003473985b701de375c63b82c9063233d46d494928633120c00685b71bae31dc23183191aae45ec34580cb0c9e5faca4383d3126e24f40898d9b227a225c8ec85750f36392c732829b06be0bdc8cb95368633118c2db8c770c9e5fac49c88d906320eb4716844b090616dc06e8299290e0bac08996d325750c662db97eb127a106c43a8939123e236419683a706320eb6b808e6a863316dc34180dd0eae1c842b48567060e1eb43d4854d0072256a164c00d1ce616dc0778dd7059233d4186c0d9213257b443142c9a7aa31dc159c4131c590a6606e8757061103be006831905320c34077800d083230542368c2681df0a646ab868b061a33d4342800d1ce616dc63b80ef0d3224dc49c913d113247649998e4b1c5a455c3278eb11d7a3afc1b086670a725a146cd4299849a03ba107c6850d06340a077c179061a03bc436417986320032077c00d02f2168c2db85b3093e03bc73d417982f20eb4186800d24d6083c5ad82c882f30eb4186800d02f2121483d90392d06044c2ef858f23361394820956d0e020acc20a902308d2119c14c43ad861a31dc67a907b02260eb43b990d72bbe38b21d6c30d10860032186c00d06320034186824f10ee0eb43f98845088a1064613956719090eb67358d570d0631dc8bd80cb103a0bc432783ad0836521c725849b1b3521deacf830c8fe70e9c3f947c18ee21d8c00f430d801a0c3418ccc8b1ce20abc2058e40861b0c3400685790c4a44e49ea87c110890c36006881d0af20034ac08862858709c41cd83192aa105e60068179061a0b0c436c00d085621b4438c5b710df342c2368d6890db0034434842b9ce6382467a842b1aad21a620c8c152d8e309a20ac419182a5554642430d843e45ec89c841501960c3443480bb0586207443188450c4a1f06222848911ea44f43e095670816309a434d17b0196514489c821f02ea23b42329665103a218c3f98445091223d489e87c107ee559c6a648639c123ef46ab417982f20b0e64584191ce105e60bc8221001a0b0c83d820f10c5219e0818238841f106462c8c1508d255541078c8490cb11841cd93b12bee1ff43fc821890c7044c0068c771ce6193c2db9487108621760658238908b106463242c3890a118416143198d96501cb3582f3032a00720bcc179191639c41ff8e5c82f31214110800d0af2092c83d96830226079c0bc83190472127c421841918b232142578c14908731dc7358cf50c9e20ce06d9486904b39cc411c41919191d4e35d86c104a11c8639087530f5920863bc87510f51207689c849e8fe7106418f8c648fe30bc4241878b088245dcaaf876787ce1facb7c414f833a4d32040c14f0f5a4fe404087230ecd1fb6226822e8fcb460cb0747e1a94e44f449b868b29c91f3e08687b31f39114e229837510ed1f3620b8d148e5b122401984172dce34521a8c72d06da0d44a5847c9881a337a3e2d5590f87192c6af452988d214a207fc485035e117c07f47c19ac6529c70947bf850e5aba3dec60b0c6b4ac42f58c3b090a18d239bc00d021a1ecc7d046e38dc61cda3dcd5e30f6b49eca4947a3ace61e8cb3847b38f66037406d8cc28f67379406c8d028f4b1a2c43c94a68f471bb4af547938226091a3c0c7570f0d12e625c94208937044c1be403388d6126a001c003006500b6001802c8ecf000c433475f80061fc23aec0032c591d6e0018766800b000c0024749800621ba39ec00310c51cde00188ee8d6b000c35a46e3800621b2356c00310c9189623584691a65185e06d852c8bab17c49584583811239fa2bac0892d7d158e987821f0a9e17d4a25453b88fe215ca0a4533a0aa1a7c8264531871e40e2296c11b029a224c44a913d123e4f5caf1452988ce3802292c7310fb5146606584ab0ac9145eaf0915703cd12c623496dc894325448a3449f8b6e16b4740449b88ce3532236c46d13c1122e14d834f0226570a1d6c1b327ca60b42db932a83bf529c2db8af681d7193c9f240c7890a088422b8ad110aa532406392892a2d00360068b9d091600345ce927917d6077c334822117fe126c5c584492e4e30040758bbb2b3e2f2423491610912)) (q (ReplayFast.packedGroup 6 0x2060408a070065020601986c7010102be2d787230ca25d3c04485750ac21452040c0af006600340408e811c3611a461995551a15020600680af0066083c5a48e1308d20304681844910a605e4244846111ea23dc47c883b227a226444b88750e9e1b0c6b1811b22ba123411f86691cae06e4be383ff019a034c64280810b4616d47f286651ced083e01980c110a6083c0578625001a00cc0bc9555012e09762008cea841f1b0c0bcc38f0e6d0306019846310a620ec8bd932d208d02be060800d1ce639ac2d7803302f2375c06e8757041e33d434394d712c222bc089892110ea15a42a587a92e9e1ddc057420f8066030423184d082f3118426840af815e3992060c00d1ce639ac2d780331c1203046ab8c3319ea1a1c56686171bae1d3c2309400818339cc70480331cd6214c0cd86c319ea2b346eb403382f200cc060820f04ba1da42df95072842011c91a813684bb030401987690b7e508401980c10ed22e8c3009450841f00cc36780c184ba083c019912d2c2a0034b9380c084d3111c8e3417da0d61f2c82340c182fa16b46818d631c261124060426781b6278212ec033001a099c42887cf04ce00cc23188510f12493c55f825d0e2e45ecac49537018a1682133c0330ed61184107800d04ce0d9c5d894eb0fe1099e15b972710a2505423f81e5200a099c6428d630366395a133c5ad02f9093e01a8ba2841f00cc006885128b6375c1078cf501b23e74a0a810d085a5f8a107c00d0066516c6eb885108c61274a118b4f1aae39acac4953722f616b456e80c320d638243e5878c833f2364222846905da5c7c70a4033806605e600682af1c82103473841038eaa09a418340ef84ce09a4371403982fe5d6a019c03901de003408180331ce6342c342886f2b3e37ac89a8467027a526472f4033820600e4077800d0b6e05e4019819f08da083c20a83ad292642646b1889902261e6c94589390b761f0c555420f833e5c0434284490b6e1eccbe388af1132225c47b814d0912044c2338249039a37341d68e56833f330c18684472e023284345970f228223ec08988f315561e6c94585bb2dd900ce0068179020600e40cf846d2b3e00cc6b1877308da00cc6b1868508921e6c127872c80670bc4aaa901d0066044c1be87cc833f16dc18a820f0ee6067a18ac4832b3e1e6c6509767022646ac20b8cb482f300342db8103007233d434281791bae0364a49948b115e19c434589211aae5c0473587570ad105e601c8103001a16dc0bc4311829a08c4aea417985e2118467a8685001a567c6ab868b0d3224dc49c893d227a226444b81791cd61dcc8b38311083a11bc1178e4b01960cbc37b832886231e6c24183bd048a3ac408989fd06bd05e6acf8d5705e2036ca82902b2a4a05340a8841d1c5a060408983bd290210f49c483150789040e01c800d020616dc24f8e731a16386c224868508da11a489b8d6909120c446f54103801a00e40bc81031a16386c22486852d8e11a489b84af1ad212246f58e810623088447b823911325f22081c179007203bc081838f001a0c4420a862502fa40e4b6e85bb11ee23ec44c88f329265bb455543118622109c342842b1b6e42641e9913488571a14224854f08d244dc24488f711f6226447997c71556032c325955b1bbd109e6618cd108d25b7447d88f31556192c8cc8cfc8623083c18684271bca44dc709430d99860eb4681410382f2003401c80ef020618940be8773033e112434296c70912093e47b88fb113223ccbe38aab01961f120cfd5df0f9105f6312820f02fa5b1caaa8d6282fb334424d8ca0820711841108485033e153c11c8681019603c4081823103b609240bb817d022623b40a68311112a22641e287c90d0a5f1a0cfc24f1a06384c2248469091223ec4798aab0c7a192c73b819f081a38ea127c461049e2aac325830d19a2109eaaa901d07a75b44294430d8c7a12bc67e819f0f91093e24289391132583c3e4840119d60734aa8938b29320e6c17a87bf02b505e6006803919ea05e41868dd682f300e467a8e091ce60034077842b044205e4735823901e2040c1188147049105e6006868503da036c0bc869b2a7618f432586711cca067c716902b115e225c4908875029a05442b28721023210449bc419f834a579caef87ff0ee21d8c3058607097a17a40b082d9003e5d6c38b956c82f3003406d88d7127900e60068579007216dc24f881d1ce60efc1e94039849e00340bc80390af2067c6f58d69088e559c1df8e80833f093c0bc803901de0efc0cf4095812a4a2a0cfc00d084e1a2c23584e11bca5c3c47a88f911f644f444b88f304862aac0cf81b10c7a08d4065815100fa084a270c68b08d6559c1d6953b088a24dc6e0913d048606c420084171b9a35cc14d97a4884f15e469383ad077e358a127c179007203bc0068579049e0f4e6f58d691c36111c060424f8af2118c10f800d049e1a2c1e984e10a9e109c223970f22ba23ec479819f2dee30ec555823505b2192ca7f85bb1c1d109e2138db689c337948628e1287a71a0c1d69767023636da127c5790c4a118c10f800d1a4e0eb4b6e8d6311f6153c4798aab0c96067cb7b8c3b1abe08d416c85bb29fd05e60bc8483043e118c1788441007203bc2bc800d25761e6c1e9876722f60e841af80cb0066044c0a6824f1f16224a0bcc03901de) (q (ReplayFast.packedGroup 6 0x392205fc63b0d161a6449b913d017e393c8ec8c7a817f18ec238868b0d3224dc89e8243127a21d449c8899093e02fc0d391d904de126c1c3426f8f2a1e3c67293db052e387a0d3c777022631ac137878f034e20fc2ee8478834f1ddc0d880010bda0f7c29840bf8c7611c43458699126e44f412181b1127a246c49c8899093e044c23083d923b2193c0d380f9017e08ea0d3cce527b6387c2f792cd098e13548c98e472cfe1c8c1bb8513011a363a05fc1a7109e4b3421b940d017d069e40688090f82132ca114195846a12540d3819509be0d0c14943d998d60f642f784cb08f10f661ec80008c77308c31cc4071a8d17b62c59268852f08042ee86dd052d177641f9679059d154e64d93db1a7514c60b59067267a40a2297c0e3176d1336a6b93db1b75004e26697272e8a526c83d853100265222294d7d519c91336242951903a508161c482048933154c6094497880214a460741b986ee06e21c4c45d0ffa20da173c27907990aae3ab87a884df0ddc3d58725186909b60d58c1e82fb13542e385ec82e724e449e891f10ea15a43d4974f0a961ddc6a985c726b9058692788090f65017e20c8c48804b009400988230f12493cacd8809070e0e9c83585c50f1242343ce904702fa0e243e88499210e0ad483f801f0e7e1bec36b82790efa40844ab91b904da09bc7ce802b2e1a593479e402590460e3c823801385ce0094009802505ce210c4118161021a125c02f85390a5e18e4b2481732949017e2d184d509ca1834b9e8571206e3edc7c48f2b00be133405e8911122a223c4418121258a177415a81b10555125e411838705ce1354421863b0b3e17b431487950402000442f96ea82c30e1c24b82e6804b214483d8221070e0b9c4218823090a253c431810d103a0584012926b09aa139443695770f46029401e964f0e691e8e8538869056a1e8a436c22109aa14fc314956d0b2a188a434d023206e49f4795486390460d5242fc78f25420a52173c85105cd2116231953685cf2ff434785df108640e2170c2e105ce00fc0584843904621441c748258e1a18ca411d27903a520762c491bc83930724b15401380262772155c2ab0c7214e429b8f428fe7179c30240c9848e07641fc855701911fc62a385410dd625a23ebc4d50c751f36260947a8d971b2c8af47cb91c62044b4547c98bce530c058806900da4fba31cc4d50c72587441f975a851309c4144463b8b3e4a3c41f863a8bdb167c2cd883f2519092e17385ed05bd058612581d902c107a60f48f1d03fe3cca3e2c22311911f0e13895a922bd1c569c6964c8557464ca2187150556513cb284321864e1bcc19047bf8b6e16b470b47b38db60b3c00f8785108d1ec628685011ea51e3624d94732846566c3b181068eff3334a538c9a8ce319c483f47378222545c40482d88e5b3834a538d5a8e57032ca43471f87b2209a380c7772a1514fe29f80410a8d1bde22c91588bdf202440682978f82577a0f0c46708d22f0a0e9c1d303c211643c488512a82566c423843510120a5c13e880083c3074cb0d81d303c21ffcaef87630ee20b3c7d886dd041507860e9868f0bde1ffcaef87630ee22bbc16786dd0f82179c33282d909ba18cc31d86550026177c0f046ed8e1a18e2371c5b70b5a341a36cc20b06811b5640883f08ce313ac82f45ed8dda1cca037c2f100dd1766342868319f5074ea2d81d28a37088428d43538c962f9a102c85108f1074e30685e703a611e432b85d909ca135492a961d03aa417c1a9890f23120814404880d059e1f0424c420589ca1b5425d905524ee44c479e82051fc1176623c86570bb21a3c2f641d38bce1a3c26586710cae498c31985d903a61374367925517fa177c75e91bc8d9f15542ab8035027e181a338c4cb070e199623088e30f1e1e5430bc0350c0320f499b87c0899711842f38809101a20fc3e086d9099517be23085e7044241ec34085550b2a55b4404880d0f82132e01a883c86a7133490984cb00be40cc3808fc906a6423226bc68f09ad17b65fe96aa8bbb1a2c34c982d126e51345ed436782c20d9a2e7c2230bdd16e62a7859925ea0b622a9c6850a53112419d436786ce03c400e451585e222c2082c1052be11026185846b08e22f12186c409061a2e92204c40907fa2f32270c0350b710de639883790fba20fc3eb44d78bbe2ff483044d188be44aa24fc68b2a11041610f81050a9e26e224dc45f04021e545d187c10da21b7224ad2cd0b42202440685550f820a5223cd1db070f10ac1c38419081a317a20ad1b3082910ae1c38c6b0826387a213c5b70b5a39ba20ac39b07e90d9e1b3801c828b1ec45719609219903260ee814515ae03221e9c5cf003d0ef62f6863686fb1a6c395815086cf2b5c2a943158b665e6a04fc2f106c2457c04f96590629027e1b08271013e51a20e4c1d303910c56076801c861f01b4b6541c983920072186c3f7174d0c1e22f89be856f49e4019428d861e577a144c6cb27e60f2a0dcc27122be0c9441695a882eb00cc22b81b910be4efc01981b928a2217ca399181051a030c10f845702ea17720dcc03308ae06e41078b410066083ca2494732302514410f8457277e05d422b847508f2360a107c855006506e624a803282f326a4334852c81a7236435e40cda8d60a245d140818c9e258a019c033283a0202060c4d72aa5) (ReplayFast.packedGroup 6 0x5b641ef407180be208c3418013094616ac23a807110461a0c32380eb05cd11d62d5868b10461a0c37c84751591128e34586830d3224dc89e91d900be208c00992792db20b9a038c68b177e01c45f742e78d162f6c23582e688eb5bd41ef43f981ba1d5c2b4814d0f52152c380432188f64832038c46b00e10b9e5da807117b503e622f82f101f20c8212fc1270256007202fc05f0bba11d40d5838680930d6ca518809101a012421d82f9149e097c08382e683ff11ec10f845f05e203e425141f983fe22ac0fc944c83ff07fc894405f8bde11d4009851d0bba017c1fc86651ab610046a843f992722264319405f8d061a2c02f86970d320fe40d3c79b034d017e3458683126e24e44a1913d113223f432791d90a5226bcb87805f197919962d597ea8cab5c3c65d464d9272226449b913d0d06133402f91268c771a0c564463588f60d9417888e30f2e1184153812b1d6214548e483a107b118ce20c97a88bdf585400945ed894a103e20792448bbb5b64009458390ea4fe229fc5ab0a631d5c9fc41a78266069a1efc937127244f444c91d907bd11d6009836f86de11d228ed4130025144609982a689c3115c95444df8c9a3d442c1449b9be64f6c66744998c9e5faca43893912c6044c48f87770ad2152c6c9449781ba5e5a24ac5c70d9111e63ca95cc87f316942d5864f19050f7e52394d71ba10f6605c87c1064e0c9417a8ad704fe007a1e0c74f2e9d004e93c801287670dec23a43978b5616b45bb42c383e2287a0b0c45f058503364288160808b01140664371844218d21b1c45928310d3624383c0868711f41b8429790a20d32149c823056d09be28e851084db11eca9a420586c648620dcc44f2941065e4f4956c82e71a1434a4013840a004c0cb8173037205f663e85b1191105ce0dc819702e6004c1368c25040a315c23485a3191216dc5b8817d1826118c2f38655004a1b4492a417d889212240be88f484db5c9c0cb8013191216dcba28b7083a711a42358d36832f065c0dcc41902e505f689e817d224d065e00985a302e616942d58683032e081462e8c2b190611a40dc840118e106e640891db03a618f4a164197ae4e004c2d585ad2e8a2dda038c44700e1055e6ad80eb01cd0096231947902ae00920cac749122905f60d889dc82e7004c0cb81731c0e16ac706417382e6004c0ca817d23b606540dc84071c9d06e60dc819482fb168c0be8d5b1cde11c432785a50d06074c734417d884e168c2d885ab1aaa398c5f484710c9e13540e9868519e6179c4ee8655043e118c0d586332e3205f4ab484cb10825a7a0e9c30b297606c408987d6832b31d42d58c7a82e75c9c00984850b46109c0ca951702e639bc5f785a51cd204c426a82470e6e166c3148b890aae14fc1fc4173a3b605cc0dcc5ab0367101c7244195884e06cc7378bef0b4a065473441b3884e16c42d58e6317d20656098865502f905ce63a85ab2e4e31ea07bc6850d06333a02fc1f12251009610f95690b3e03dc26e84e0802705cc0098c5708320092009c025002605cc20c846b0d1612640ca840d082e318c61c81b30962017a0d9c1d301f206e43c641958d1623d447d913d11e6090c34d81b10c96277463e4173804a10640b98025002611ac34586830d3224dc89e8243128623f4bb3970f1882074c0a089cb03621a0c34c89391132044c2068c51032a302c89497c701c205c4016419581f206520b9c02500261a2c3418699128623f4258846b126e44f412181b102e610346218401076631120b9c6832ece11ac3458699126e44f412181b1022605cc0e9849701f20e1c0cac49b0329004e01280130366106461241b3804a004c0d98419183906ce0128013036609b4102c7890db62144423959b10120b3c092820484db09b447187770832306c61584b12b460aaa136c41908d21a0c6108c1b088e0bb4258978b067623dc60286730cea21ac1cb826c836700940098173083202fe2008c20810331d48ec8e4880af228400240258026015c41180251a622f146da868b2916333410f846322f654dc06291bc804b004c02b8823004a238cb298777071e020405f8be92296163c81c40bf8d161a0c34c87a5127a2edc5f78875055502066118d551ab634843ab808080af004c02b8e0718aa34c4341868b0d3224dc89e91d91bf6476c47188510eee193c70680bf1b6a1d5c4b140bf8d161a0c34c8937227a47640b98dfa80af004c02b88e31022594c05f84710d1606cc1378e6f1bb631ec341864f0d320c2c49c81b11132535c67c9269043e16448de426f8366004c02b80bf0d1611c447187771022476c13782932fd624dc49e913d10ea090c12287ab0362044c39185ed0fae398a149c68b08e21ddc341953b093e24dc49e8113227a21d412182ab036217b43eb96751ba506ce02b81739022199205fc8e30eee594c4088c231aaa356cbf5893d10ea0aac3328d2080af065c00980bf02e606cc7378e4f00ae31ea0d9c68b04de0a4c3bb97eb126e24f489e887523b2371c1558e4880af06cc02b42938d1611c4bf58937127a44f443a824523b2044c6e38e49034e1d5cba78e4684df1a2c2388c75188e1a0ca9d8757093e24f4089887505561eb43bb81a70e4631ca0d3c5c72c0905ce6118d551ab634845668c9b0eae1a0cbf5958102e502fe00980bf0cd21a0c63a8d55161e)))) (q (q (ReplayFast.packedGroup 6 0x16842ab9537081e0e1c1b984a487bf1a0c0d542b3a4f2004c159437382661242179c4631aae1a0c428947310761bbc0c4864f27ca392a040c013010249e41794081ae8a0202075c75727ad02060388683002649e407583730d12190c1ef8697126e24e489e889911b2154c2668e5b27ee4f9466c8cbf19f2109408985290eae0204248c36b05360d721b9ccf51aae39cc345864d2a7503ae347868310a203ac32183df20ea1e2c1b986670bda176c29240eb99ea355c345864d0c7503a61c0849080e303a428c969d08b21a0c009807100662f6c32193e51732121483d926b2d0655fc5ad92e1001e54ba038c07106ee14da038c0eb090a0884009853905e204bc03882488a73004c0758459129e14dc138853924d514de20385368a73599c16f40eb8026504c07545318c8614dc9f285308a6f106c6c740eb8d0603ac0be8407093105f6341817d0b5639ca075c1e50d0603ac24c81b710a24012298c4031a2503ae3418e4b01d6355a28cc0e924f20e1a24ccdfb004a351a179c033170a2c2c5e740e985e603a220ac39b08fe1462179c7ff0932577a13ed5df062e577c758831283af09c422c955105e611fc1cd82212bee09f413d815b03ae55b420a82488a3f33340128c9a8a334ec4083880f0546471223ad38b075308ccaef40e9875203a434180130a3e11d434486430d2e24e444c85190d06190c34486971272226449b913d054e044c09793f70aa5147e7df80e888eb504c00640e981d20ea693c93ed0687104c5e741ab8826147a074c3a924f21a0c1ef840f094a104c5e7837708ea06ac07a80e9068511d63618771105a11d20d5c46108fe20f40d583270ff60bd40ad43df8d12190c34b89391132154c28f8025266633321d4c01307be0ea228fcd3b004a37c228ec499174514665c293db179d128e99b821089331dc423ac763086308cc215d33704310f7e006974319ea38b4327898b0b560a5c73943a9801a0ea431d868b1aae582c3328d6887531a0c49c8899076633d49ed8e2c86ab0bdc190423b847614643044325a9ae226449c863a858710ec21883c884e7335c66496e71955091e1d48e1483ff2edca6b8b84810f41d483586670a3e14ac29c853709ca417c82a8f3d20fe1bf404392e730150776a2c93f883671ffc1dd41ab864e0c9421d82f304e6075c1f741a7801a083c14987ce832f160c49e417d9aae3e9472540f98d5a223204ec2710f8647b41e54081997e112c0cb8cae80e35bc428b405f825e1e645884049825a02740b34037825a01c2012c4711cb5004e0249279004a31d402f804924f2009463a8037104631242238b7100261a3c2f78c890b6e5fe40d34037809249e40128c75006e017e3428c13035610346314037804a17bc0be804924f231d400980371826087c9e78c250d1611acbb386990226250c47e96dd18920d9407c81ff233e31b476c83f718c500de01285ef02fa012493c8c7500261124bfc8c25025e4c242008c6c804b106493c80490c9e017c009868f036600945f48247084e1a6c49b841b1b3200dc231913d24f201240098d5506aa54dc345808105ee11ec14d968e804b004c9e79279009206cc02f80131aaa1a2c2ee81dd2fd6168c3cd8024848f157c02f41b3a4f201240d9860d052618d4009405f883249e402f88230092004c5f48dd519e61a14a3e8899127209341238d5483f31a14345846b03f21a5c161830a872f4f6c71540c98b62398a02fc013009249e42f78397025e032420c822119e6193c34285e70d02017c44c89390d36168c914405f9baa113c9ed822d1c5606043ff95df00be1822064c01301920e5e009804924f25b6428e8397083235521cbd27900921a2c0ee82470d0a33cc1ff8ce883bb24dc4a1913d11fa0204b8781dc848f1a2c56441a7806e30920bec0490026069c0be41dd9a4a47646e541d9993e4f6c69f419784ca0c12064c481025e091c0ee81d926120bc41b280b9019211848d08986814b52bc33c4037aa525b6495d879b027a065c6c981d903ba18c4314862f0bbe15542ab801d059e029401b835d26520e4a052c4bf014a1cbc2a240c5888e11145d9404980260934024405f8de236aa024c05f009249e461180132db202fa038c09d02d5012602f85ef00920e5c41180130d161a0c347869907be01c4a54917b06aa042c062879b1b250f7e40c80128093017c2f7927909321a2c34180130d3224f44a1887511fa147421596d900920dac1ef846b2dba105c61643df98f6311c2988c3480930f7c34184752ece044c3cd84831f620d6c024880d08760be4083971088eb0f7c341868b0d3224f443a8c7b18d6311c237875727f2127c61a81130f360126231848300923ec2215c49924f21a0c3458699128623f423a85dd085511d6b87840d18850f7e341868b0d32250c47e8939113211d41ef80672d8e311a1efc3df1811126600985a50b56069c6414475989e535c60c43f9888e559a038c94311fa24e444c807129ae0f7eb878c1080e32d94604846d188d017e02f801300e20f7c93c96150b5a208c341868f07f2037423a8757093111d620c8d5a87f3106469043df80e2017c93c8419173101c602f88230d06004c34580710b5a1a6449b913d23b249e42f783df08ea1a0c34585ad0d3224f443a88971272247c34783f888eb5b6420c8dc687bf1a0c34585ad0d32) (q (ReplayFast.packedGroup 6 0x5f40ca8053030e49ac5ad957f090a5a0c0f3907b001e00cc321868907fe2fa4a4684031baa0d8c6cc41a782fa12140ca8053030e5a0c93580130066190c344822102ae021c7248ce917be1124a5e948d1286372c47e851729a637fa0c3d74502f9060e18b83ca82fb06540438053002605f43218183034e06a40c38c9e8353190c34293e5080235520d3ce4919d207e46a5417d82fa340a0cad69d02ad061e084866b27c9060e0db81b51a95021e04393d502ad05be23f884f2a920fd20abc05324f2104c20c8e2a81d71fdc3fd8218810f014c0098157010e03ac0c1816f297a106449c88990d0a061c075845d2aa20e6c0ca8dd5089e08b40c095df0ffe1d1cb1d8774832b03ac110847f10ca106c6cc418790a21b6c08895170f0a0496405815b024a0e220b7c16f01d71174aa8885515a2545c3a5880f02b6041c1c486f32b51021e029801324f2021c66e840b19e5021e342816f010e24e444c841901d505be20c8e6a82af014c0ab927902de060e20c8cf282df11fc029801302fa1064a5e893911b22264342839b08ba355472d8425083a08b40c095df0ffe1d3c1e6826304fa0c146ea415780a6055c66e840b24f233ca0abc05300261a140b7817d010e24dc49c913d11324f6c0ab417d9cd607e46b1416f8d0a014c009885502de021c49c889903b200948ca849a82df358c34595391c75055e71597cf03b104f6aef87ff0e8e0f1c18991b4821311bc403917281d70e5c67940d7a32a37e2067cdd329ae33c2057c1b7036a351a047c2651f09021e34494ee810b111c2d597f880ff118c42887890dca173441d924f0fc6049438587170fb6167c0aa917a80cb16ac075806680a7106403280af00a616b40a08683002649e4019864f0d121a6c49b89391256247c043849d033601fc09e879b2a524aec0d888030c3a186c26386770bc216842ab8555010a03742b4874f0eae2e8c3ff8156810b118c042882d0eea08ec35d81a906550216aef84131b7501fe02980af00ca49e404381410c9e12742d6869b127a225c49c88d9126e23841c7807f0eee1e543c7824f0e9e4a843ba89630de6376c70680dd03820bb41be8d9f061201f420e842905c501fe0098053015e019493c8087028200cc327849d0b5a1a6c49c891f126e24ac34486832ada200c04780dd09be521c1be8113010a01fc12481b10c3619dc2f285690aca1d5c3ac84b31662383448081150e79023e057805300ca49e4043841327aa36ea043c64f0b5a41ec0899771290d01960578579015e567c047894f0d1e004c02985ad02820a4c321808720f658cc0c184e50836019441f858f233a0004814880724dd0196009808f015e1a3c029814124d61214b4181e702de41ec09a8b5b02120a4c32185ad010e060c27281b12b3e253c34186890d2a24dc495956d10061874518858920523e3c12a921300ca033c06b8194811f02bc341805302820a4c32185ad0d121a5449b892b2b3e1a3c00981410526190c04384610d12088483d926b2c6604d40478183030e106c0be418788c21e5441f858f0b2a41842f9860082fb49ac0d883d105fa1214110956d0dbe200c1f283e90c3a57dc10c827f02f9060e009868f0cce135a0bec4e5097e49bc8128c7f201d055e2098e308233075c99c40af80a616b40a0868301021a2432186951272226493c80af02325ea410f917b2952118c08580c3080e351c99383de823302bc029814124f21a0c04086430b5a1a2434a893911b2226449b892b227a577472d81b527ee1094232841d0226541408c96150f364aec401861d098e16842ab8845197e0a6467c41199b6a0a64aa0872c815f014c0a092790d06020432185ad0d121a5449c889908c205f405782f109061e6c95d811928a245eca54841b0f8a2cbc1b08d128233154caef82330c7102be02992790d06050404080af063e06aa057c05324f2004c34185ad028202040ab817d1ab634c432186890d2a24f443a87211236225c0578a551272247c44c851f0aa6036ca9295df290e061c0c1874f023204543a48567121612ca0bec68300a616b40a0808124f2118432186890d2a24e444c8937227a396c0da93f708ca1074089950502fa0bc43cd92bb06be46ac8d885311d520f9a0bec77f27aa06aa0abc68f0c86021e3ce8851010d02060098175034d01c620e950480a701c400980810566014c20785790d061a243218697127222640ab84070a51055e8f088512bbe1ffc22e839b2aa21d1c3ba86f3078d014e159808100e21a0c22e81ff043e193c0be86890d2e24dc89e8053173254dc0da89eb22f6102417380c30641014e159808103fe05f4038961105e618e434181570026193c3448697126e44f41a787570b56079449e88750d1e06d49fb89eb022612649fc805306d655ac98c946501e50d3e690832593d6371a179c081057207fa0bec013056602040ff82f3057205f20ffc2b3010201c43418013064a1a243218697126e24e449e913d113221d4bd481ff1cb600949fb89eb083a044c29491e110a21244a6b8ccd19f216ac3ab93f9195e0dac1a74491997e08b40c081b2864b33d46ab8dd70d160c92159d69d010302042bc82b2881f5d1400642b3a4f20acc1efc4131a750ace3418071010249e415986890c861a5c49b892b227a4fdc08983df036a118c321868925761e6c401861d098e) (ReplayFast.packedGroup 6 0xa5213fc79b09b5098617684b129b25c6a0ecd6910529068624385590832005a0c8c43508760e7c594416382c6005a052c6db10a202920acc8510b9a493c998859f0e2e0562052c0a50ab5033642885cd0f120334b238765106d058eb0894172df5049636d8851249a203c0924017802e058c72c84011cd9058e00b8e6d00921034b0b8e3c80bf0d94178805e825f3a2435e82b30611043e09985c724e9010e15082a306ee1184138839b27620f143fc819107b100de23082f122d6120caf08b2f0f2e1e4414a4017802e012402180d3021e5a8405383772826237471782712a221ff401b410f802e012402180d31c9a56dc3b8941301a60ddc05396fb04e200de174803705bd02e61cd8461101e056c0838422813703ac023c2f52c69010e05c812f225a4aec0218d9d082238bc0238aef1ce1011e30686c10d761dd4aef40438f3604cc241836b28ea026c758835d29460d6c2e3810f0086011c14f82f9006a5ffcbad8608825f120c73a8dd90eae1e6c95d83732db21b7c4078d9d1d121c9489682f3082238bc22e839b228e25bc6d782f7020e5ef4bd795a51f5502e66ec8e0b225a0a7467b405f96222604240812f038a072c02f80b90135005e00b941302c500de3878037235d058eba28049034210340b1958f2b8a112424488f711323eec0c081d901960d3cb7d424b88fe0ddc758886482c7058cb0b8df682c711a4125844908c2122447b88991f76060420b8d8b02c65024119880f040259bc083424b88fe11241bb80a7091223dc44c81d91f76032c0c0975302da083442785c707d2203c12541a1a7da034cae8418f8cba1354b1885470fe21bac19040378e66171c01b40d388fe1184069884d0f2a1e3c130416388fe47149c58479109d034e06987950f1e20fc230861681a711fc230884f046620f4b3780ea802f012400b8ded2e8a35ac235912d115a343204dc0a706d6058a00bc017049a005c024809b040e100420b8dcf06e635d204dc09b225a331204dd2bb0f36120c04d970f194610348a98d4281371d5c09988f711f2236443a818f2e9e33fc2e3809b28ea032c06995d0831f087c8bd945122a6118c065818f2e2e0bac1ad844106be0cf4b1b4017ae8a005c0d08d29159a34d20d0c017009206841038db8834311ac2248227159a122447a88f9227a21d42068dc30342378410ad4592e9d068614c80cb0152026c089827f047e19740d88214802f01240d0801719450686024917b0196005c69487811a69057e35694d0808b06440d0801c802f01148968cd3198a0bb42238ced002e11acb87878711ea23e4065887501aa044c04d974f19fd035689e83da808b011414c8017198a032cb8788f910ea5d3c67f809b022603540ea865d0f95026e2e384ce808b45eca2883830136454c022812d02be05aca3385c71b461cec81e415f825a026c8a9804508fe0e2c0af82a1269e0a94bc683d305c90e260d8966c814b195c2f380a4869f0ddc1a743638f1e080416c82cf0db90d3e13886ca8657118433c876304c10c869ae9123059e4a3218dc2a107460f6218bc65d092907fe0ff818885df15343bc875105de1d02179cdd901c633da173c4011b9d0706abb81c10e690b8e73a8d9d0e4a399c39d864521850b1620b8d8a84b3095c12c88ea856738bc175845d0641034e67b8ca3002e331465b970f2c2e23dc0698ce085330a6434382b31bb236e422497372f8d0ace14e8e0b040e387214ecacd2f1639d214cccf7002e33143c38cd284ff03540718dd91a5237a4224962281ab33dc6518d0901aa331213ec68d2b725c3a13dcc05037e303a127c27b003908ee39187a683cf11741624183870a16720bcc70b0d761ce2024c179283a01220bcc0492c160124a0b9664809349e40bc804916ea0abc0f340f3a6f2159a024d74502f2321c0248c29191e31e40798183189907fe35b86b904c1060e0ff904681e711ac45680f3182d01260bc8c79185201243a7818283ff0ddcb51418382f21034aef8c66809305e463c8c8f190e11ac0798c170d0e112424488f711325f1c47c8875115a3134ba78c810b8e01242ae903927f20ddc61e404982f2321c6478c7908d603cc60b88ad189a112424488f711323eec34397c7019623e443a974f1902079c0c088f5227a577c41681830b8e01240b49035022604a411f81b10539079e63c819b881a319a079c46328a245ec9f680cb189a1d5cb6e878711ee23e462d88d910ea120cb8b974f05d632043e280f302561e6c2e3954682f3008c0bc41958bea1a920bcc19502f231ec4298c4f19121b1c62e81e71832009c3a7840d1076117463441798d8e07fc63a8c55188e2b343ab8c1108c6214c0cd82c5184611949f08b6d0b5e03740bc41ff8d8e07fc624823b1826214c29e8b71071e0434b8a423b8d8e07fc62b8c4910a60c6ca1141ff8d8e07fc620823b181212bc29e8b64847707fc231848d080231120ffc6c70eae079c429820718161e1c9f0818683cf087c231848d10a62b4ca1186ef0eea1d0c3a288470d021b04310940483b31a1cbe341d7882e301a0e0c4610ee21ba441e41aba1b243fc2818f6883531c8c61b41a78a921c342a04195812e196c1c34187830e037406d8c08830f2d7c0718b6482f3046c0bc417d843e117c28a408782ae4f540ca8053034e021c1ff8cf2810f069c0ab80870026))) (q (ReplayFast.packedGroup 6 0x12c465e42e784d211a4243960d071e153c8a9845d090e0884b0b8aef0ffe0694aef94df2dee30ec01984850ec20b6400f86890c820dc44a7907b2ada55dc2548147079609441e7803f1e863d246584269a7aa09a2171c4470d0642d2080c1012bbe55ac2bb831884d311a424382df0026021c01986890c8212a46098c090d0609a216fc54f08ba0884aef91bd2dee30ec3b08485043228c2167c64109510b16a6280328583153c34491bd00650ae630a905e85531a3c415866720e90a8ea628012853b112434284690c82471a146d22700250a0e34284af089244dc6df94d31b8a23dc44c87072f8d06e617681b884db1a14224899c8423492414141eb838e1aca060c1a10181070621793148017002c00381ea834306843d881aa834313ec28385091ead064e8378f3703fa3f72090cf692f1e13d47ae40c1afb63d9a05dc04b098901e67b7910b058242aa00bc12123c2215400b81ed2cca064c090807901760bd43ff95df0ee210c205dc07908c202ec0ad950f0181064e03c837708fe04841cd80c1051a23b2060c12508fe01e433f81c11d86368c2e3815b008e030414a415b8ec61dc41198ee10431048603c83b302b503e602e80f9024105963b887fb1745056e00b81ed2d91056621b92fc802f05640ad80790766005a0b1c0031109056ea2d807882b301e4097c0fd0ee6398206ac78902b101e606a961100f1035603c84e101aa01e409781558bae1da442886db2fc61ca4216878510921c2c3ea412f83da058a095c42f0f5d049e1d0819326a1035603c84e101aa0e1a088c76910a21b6ca8b81110e221ca206ad41700f3035403c89b31ce903a62a797f6818f031c83d40d5ae8a035403c821081ab0354074812f284e01e40938d9d03da005c0ad95f8824f07b4a13801706d6117424187ff034a0f3ca9882f9087610f4093812b254904be06a80e924f207b403c80171c1617040978d9d0716585c726940322a104be0f680170b8211743ff83cf036654c4094812d25c1035603c80d51ab2115c6a1812f0822345a097c381091e0fec6a740d581d203541b781ed04fe005a06ac0e9136601e471783fb1c9a01e470581ed002e1704717847f2c0e39c406a812f1b3a055421992b102ca153cab994210be20b8a0aad6f7285657ac84d412f88fe1704053812f08664ac42f5815502cb05dc418884a82ab1704a108e61246e519c15e412f88fe11c417681b32dee044cab088bb11ca48e4199877705161b7c42782df043205dc91b869c81ab581c1c580d502aa0592074c079034203a4b4e8dd881d30684b4e9665034211741cd812f10aa03a4ae9413184da05dc09895f4825f04bc15181a0825f01e4736875700f20a7467b82f3089e535c56688af1c16236c1b9812f1b390a7615c81a180f2068403c89b32d7108464d98dd8834326cc717407980f206846f3827f00f20b9c03c81a11bce0a741088c4d0816370c151c45d2bbe1ffcb7b8177094508466dc84692c82453c69496071bd25cb4346845d091223d489e95610486044c0d8821082d317040d94079883201e20b2c5c108fe398497a81650ec205dc0c482192ae220c477091c882cb1704945924308fe39840b2816925ea05dc17f82d12e110a0e91b82830b01066eb8d871b0605056e1cd81312bea5c440bb826c8263117424187fd02b501e6243801704fe01e40cd81312c2e5d14ad64131890e005c0cd80791852117409885c10639066e162819b00f2453c69a829d2c820aa42438017096223dc10d97510b8234d46a1819f01964b4497a876102ee062441882a285535d14651401d825204b400e82bd098615f20cfc8992fae08a4337819e80f3121c00b827f00f108fe11f87610ede1b6416787f90db908feafa94ab052a1ff43cb834080f301e42438017047e0b14026c45d0a9e170419185cf025204b415e801d25a215f497a804b0ec201341b182cf108e213c41697b0847f01e423596dd11ea238489e88e30eee2044154823f247206c49318c5a8553121c00b81130645056e3fc815b0416471476e82a9020d0ba6217883c81ab1704053816506020ba41084079890e005c14e807904fe035217cc48308ba54c417c96ee81ab11acb2096dd01aa23d217cd6f70f221e5c368820b006a17a490b883d0c1210f42b740d588d6153c2e080d502264a2c0d9843318760b643b7827d898215ea06ad13d2ac2386472e82ed01a906ceb7b928b269e1e5436882d9006a59a461d407980f206cc243801704fe09f20adc6d11dba056a13fc13304fd09f6243801704fa06c4235840d2dba2724720427d88fe11ac2068e411bee09f4176842f05d25b74089954b11e909f62358211022609f2174c54f0b82166c9a782e885d714d4a1042e98a9e10cc217847f07d60fbc4b881770972094203cc0792b8e0694162c4872df501e614e848700f2005a159c40d058905de3b0876f02b501e60c0846b2c82153c15984330d0205dcb6e854f085e170423f88f511ee44f444c82e9048a090c08981b1269e4a2c2cd82eb10960fd44188079057a4b42175c83f02b61dbc12d42b388d65904b6e818111ea23dc89e889905660ba6334868d045a3422159c5c1048a044c9a7928b0da20a8eb7b80eb085508462e0854f08fe4a2c2cd86d1141e0fc41f7807907460af42e092f504210a7620c8463090e5dac00b42998ede) (q (ReplayFast.packedGroup 6 0x28601480a127aa586c029808718ae30745b382671815028607880ff071e4f5422e87ff2bbe028482140ff8c1a073a050c68f071e1834344903b0142199c04384e50ab212dcb7b8761206a1b842568901120e47dc4b287f50d621f7c402801f00021c5c38c903725ca408a078c033071e5acc0094029ae8a00a408080f101fe37c408a84531aee453c2028dee822b040401480f101fe37c4a9f8df5178236c408a8cc90d0a524c44c89392d250456080802901e203fca238df081ff49e45e29153199a045470380db0b5a1a0c07f82930d1219040b98939113208ac0c081191bf61014b568d7a81ff36d407f8156822b49e408a4157ae4e383208ac45d22a65f8c70680ff2c3636d207fcbc50b6e3334342818681e349e401481011be20b7c029cc5500a6381a050cb67181652346204029ae8a02840808157046e00a45e78453174a453c2028bcc805308dc0ab80a1020203fc14986892e4e00a4229914f20f649ac08981c5050e1a1422a80f10b6e1a64a86893d00fa225c0a680cb01b6068c08a8e23080a362208ac4850442153c1b88c3b009e16041d2831281e3389c2028d8c80531a247188cd90b6e1a1434c8937127224f4474892b1132225c43a864101e238ac41080db0e425494a82814d02a200a420e841f0226045412494990362387c403828c81e308844338239019603c4188423782ae02840808237018e2f3a11bc15701420404b938579018e08da15fc64120750a1e66b8405195508de6dd8cd91c6206be34285b7030f57b44b04157814204040c3815716d22f3c780808682af02840808237030e021c780815680f7153c03d4157830e028408081570526021c1108cd9297a41ec49e8113112e106c6c381af1c6216dc42e814c835f49ac242876d2abe16fc1bc96c282af06bc89c8156830f0284080818724f22f3a0c3c0a10202061c11bd27918c1061e0c380a1020249e404382211b763364327948d0d12153c8de8e2c830f04040508187035f0afc630418781420b240ab40a1890a546493c80a10202061cb9381a5023206bc5ed96ad080a2ea20d7c1a50232253c22c823727a600cc34486410ffe577c8b3874f084e5ab41c881af02e624f443a828712c64fe43d687771b321c8c06d8d97290e198c86342879c9e10146cf41af858e339208cc459023102860c38485035e453c89d944520f6253c42c838d08aa0a1c13b80a12c4e0b94b9a8216835f061c08097272c2e4f4c8a9838f0066253c32081af090a0b04aef874f00661a24a4695231bb624f42db896310ea1ddc9fc8d712d4e5d520d7c48519ca06bcb5382c7880a32ba160cbdb17de41ec0d781132d4e10145d482751ae1061eba28186828f08840a3428d8c360f842f285e30eb50a0e0db88070c35061e93c818684eb16dc84c4269a0f649ac1108b5b028d08ce13c8800830f0404b938187104600cc320907b02264f5416f808716da304463a82e71065061eb93838f05be4f5408680871f12061c63a42318c825eb2080d745020102ce26184c1016507869ea8c0a839f193c3208c588333193c3208c1482c311a4254409d86ee027207cc3350672095407c4101833204040e7819902022f040b08db10526190411086850892548c49c88992a0a5f1c42e8df282c306640808161039f15e46644161833204045e08685226a119c20c97271bde31446fc94990b6e044c4b04101833204040b0915316fe121c57780330d121904254914f03c10586080819916ce0b7c043410183320404149822102c2454c24281cf082e100465488651995073e32086852a4624e444c960f2f8e105c20080cb047237fc4328d7e82c304040e79139010e105c2008160839f5c9c83d82df0226021c62b8c5d203a302a080c101039e1004b0b8db2839f454c2439727071e073c200914f1995073e24284870d0a524c89a889908ce105c49c969300664d7c0e796b504610406b938275046609a462e83ad0202315a134d72704ea08cc0808086846709a483d8113046509d620c8c4084d310646054233a13210642db8c5c82c330bc0b08c528463076c4a796a71af106661188199046615e42348487044215c45c08449091223ec47996930066073c94f907a846708c40cc841916d108c60cc8487046208cc07f86a9070d08ce0cc823108c608dc0cc8469090e0a3401986890466055c62182e318c508ce0cc82c9046311a4134828308c20a4c3448641095208c466e86830b5a5a4c8e38937127a108420b840111c2225c6558cd7039a52640898339066605343bb828b019655b436f8159101e08ccace801f04ea0ca2118c221058e08e44338ce3090a032c07885b704621e4ca43428384d2121c1108283197612c447d88f327a600cc3208aab2e4e338a141c469090e1a1489b84af050636fc160826c84d311a413482930d12190425482f388323032134c419181a41c46214199833209a4179882322a611a417c8417090e208c0198689044212a45bd8401090a21945c142f9890e0a8a179d153090e11a417982f50d124f4c01942f3890e0bca17ac5710952471c2238b7c85e72bbc151c641006509a69ea819908d2121c11082a300664c7c34482df0952021c5af4199833209a2173c5b70b5a32220ccc7ff090a06648a2426984d20b9c8a98469090e585c57780330d12190425497270dc61a6c4a1840111fa) (ReplayFast.packedGroup 6 0x180c3158038809f1e6c2a781310ffe11740d9859902fe18ac0d6843d079100fe22e96f7074e004419795df1d621d8422e96f70ffe07841d380110906024c0f2931903c6153c3cd92bb256218ac147975b0b320a7c0bf85730aee02cc0d68277007e013a0f1c3a70022120cae9843b0fd202ca0f0c3a7047e00420ebc6850d06304a084c45d021211020e7c3c312710726043801302ae323408a8c15040e312a0e2c4f321e100fe01f976083733f840fd8f3c827b113c342822c8213117409e40b388760e7c1058356815f179c11086810aa202ca055c36505e21164a664093874e0934008405993d606fc89e893727ba5a4c3358691021100762a7801c804b11449df4011ad3a58440084019984627ac63540118052014c0b9801100324f5401280592c36190423486890952304c341809b06162d7c13d824b03ad01662348689059e3012012c689184631ecb0d95df18ea1d3c3b1953b0b5624dc49e913d10ea27ac9fc8c6b082a30d200cc011002b586c043401180524f5422e81730c1a014c00a8025073611fc00c8011004b18340f28093071e0e2c012864108e21a2402c8243061644f434288f5181212c460840598d1202ba012c2b5028211c4344860d0d1e021c0128643036a54742ac866b1ff622e4333892f09ca12dc05586191fea3c8c02c924a815f06fc13d816118d5024e30681e508e21a240498ff3037e09ec1678c6a812706d47f9401580524f5422e81730c1a014c00a839b08fe004400cc38f0716577c3ff83cf07920f1c16597a507da024c36881771d9204f4993401188fe0e6c22e860d1d62577c993874705f6004400c81e3271605dc09e401580a600a434781730c1a07940dc8141038a021c32180af0ab23fec7f9866707161ffc27284b70ba202ac15a90011fea3fe479186e1002a4ffc7f782cb1fe107163448c23053a30120dcc60d03ca0e3c7f995df0e9e02bc60d8b6103723012057c6890c8606dc05781611931066eb878c448333192c73d4173a4f205ca0c3c5c10a9e080c19194c50b9e12ac09682bd23e505ceb08804c82af021c64241198c9633c2072c64b0202398a04dc5ad0f49020632581011a450136040805327aa026c026811901ca342c0fc8c8d2c2e100472f40e580a602049ea809b009a0464238868b028205cc0ab868503f21124b639161091216ac47a88f7227a226446c8245224e5f1c08e811f02e200bc0c6889d113e1cf4443825704a62d240cd80e482af055c0cc4173823211c434584a9083230540abd61704b9046667a8e730d0a11c434581190c7a193c11887ff2bbe31dca6f85c7034a39ac303860b0b56019c2f484bb093e375c16c81132d221f0208cc45d1ce61a14238868b29761a5c089893d10ea577c3a781691cd604542d5806727f2375cb568d9a822b021c63b41018bce13542e380a90a8212f40e485570252166a064c5ab0191033e0678e6281ff1c8c2d887ac813700a402993d5009a32846b48d570d0a112423491610912060447b88992f8e032c234848911f623cc47b891f013618f4327864b0ffe309c6af958b1ac616ac1ca953a813711a424488fb11e61a6c2d585b11ac65ba46af404d81022bbc0268012810302045778032810300cc411838f2d660202029c09b00a60ecc080405381e237c40148d2d08d6040404d814115764fb466486850892014c3209693290a0c2c49c81bb113208bc07f822c80a703c46f880f100a637d4b0384011bdd0406078811901e200a4696846b0202332434582cf01e204046648db100a637d408a80a51bf1045601480f11a5a1a2c02980670da637ca080d12d00a5026e07880291a5a2f040808db10526026c6f8811519921a14b498937127a44f443a89eb1bde11cc0788bc110aa58e478092231bf21efc6bb87250f561ddc568409b81e22f040808db1005234b42368cc908be0a4c320846b227237cc341830b037e37bc0ff851d105a026a080c0f10202046693c8df0822b511c0294101805203c4696970f08da111c47a88fb1992559c49588f3043e37cca628df50c823bcc5558def282e37e2050c5b7014103de053940a81e349e4029810101e2190407b96170802380207bc6411c1103c6014805302020454029915308ba1a2c08c846b02e603dc34b89af127222640788157037e454c2548186817302e49c54187ac2e332a0abccd102ae44a4200827103024ce47004173ac3603c20abc4171b0103c623591530d16055cb0b80f111ea23ec89e88f313d6548c66541578952334208cc05322a638246669523126e44f44f596171bf5030e1cd845d043e067411a9327078a540406183d4822b34c420096171a5d0406577805281e310040784053a4f2014c62884191be103fe017802c81e303c46fd40a1837e60b2029d69d005202840808053022a004c0438c59183a315c07f846b0d060c2c0df812518a5014e080960d00a5040608a801300a6021c62c8c1d18ba315c34480ff2a761a0c4a189af11fa06fc080841718a6092c6174115825e1ffc547811508323074605868b08d612a402681ce822b34c462a8db5199a1a2c3278685089e1a5c9f289391bf62264116818107750406b878c4081e35c3c6d940a1805202840298087183a2d9c23681e0814300a405080f10eda208c080954f0551040642880a081e358340298087183a2d9c62083f918ad))))) (q (q (q (ReplayFast.packedGroup 6 0xb6407d8c3a81f3002c0f0868b0c7a5c3c47d88f32a7603e432081870c7a192c2e0854f269e33f492187050b39015e04081350016015c13f8249049609366e286411bd6581c1fb8dd0849718f4320840d03af1a14345800b1c7e075c72186990b4a040471c424984fe015c040868b026a18f46638d0703ae1a0c34c81d38b4a3404080819b8c82342a0ccc6410331015e040813503da09fc0e986850336103402b423f82023ee46f240578d16002c6df85ab2a765d9c49b8939128644f444c88fd00ae449a0cdc4490d0a0cb4235868b043a05040f6819b040e5c3cb63916111ea23dc2d8818b030a44f444c88d9224e0914be3805b01a200b4091825704a660dc59c888f2e3602a443f87a101221e6c74841d38016074c0f0c40d1975074e345863d2e1e23ec479953b01f31904681810119f5020609a80c7049602046958ca503a622b48b08d67030219046b495cf0c963582040c0f90016031c0f08445047e18f41248d251a3616ac19d86890101092607c82490016031c0f08445047e327c64a85ab06761a241fb8ca12c0e326207cc24d0892086c0a080c70016170419186411a82349c3128d332dba458417688f511ee062c0c288e1033e034407c87772515093606386410da63282125c27f046d02060408d268493081c31e80c70c82358c080864b1ab905c6005817082c31a143418d06826b058400581350d0a1a0c2068cdc826b04d411b423f8d0a1a0c64f42398cae040211bc00b018e05c620681e082c3058411b840d02e108de20681350d0a002c32a88fb11e61a6c2e0854f269e4a2c92185b10f2a063466d41358d1607b4a4289af0d2e24e44a1889911fa5c3c09a805682c309fc0b04233881a325a0d3c54f269e4a2c92181a70a410586063840d02c10636331852082c3002c64b805302c21a241918d4082e3002ca6e8ce280af016c0058655152e44a4be3802f02e2063405e80568447326c6908d5b1aaa2b3469840659a42356c6aa80e300c907866a28d1d1a7e081c64b41cb993634846aa81ad1ab504d6222924681d7032c3f640c7818e5c9c83d97450a3607840e5974501d62ff4331824d071e0afa075d12d2e8a072c126838f01d641ec110868f0a36078411185890d8a04e409a813f0bbe028c10b40eb83965d14347824d071e00a4110863d20f6198c32b8139026a177c0f0813f0d123f8c1da840d07f64304bbe85f30aaa03aa111c6412179073666d8bd1292636f20e5c221298a088461d92b106e2002c0e5907b0cc608dc09c82330b4655b4a9392c8839749ac11c956d055a088495885eb2e0212140e681cb293e088c09a882f027e1ef211cc22118760dc4119907a846f5d1411092b10bc230ec1b881e10c7a41ec119956d24d6200c34481b10a46186a119c54f0b1e0b643b7857a84471b04b1b969e840b073433e41ff87721a620f0c0c7006506962e0801d032f088c2f592b081ff1d5c2d581970d25008649c8943113223f425897aa8017003c8a980ff0d061a14aef874f00420e9c00581730052003c64f94df2c1a327465285b10e464f743c187ac81ff003c8a983a7001605cc32081a52bbe1d3c1d3800f0042002c0b98689005203c434b8939127a250c44c887511fa5a7425897a91aaa5844a6f8d5b01fe354a0d2c3a7001e585c010800b0052347c0ff4021874e002c0b981a50c8200820d2c3a7001e454cb4e95df0e9e585c3ff845d001603c4238821d034a05cc306866f0d0a078c0f082ed0962111c13088f511d6098cb2d41e180b232f2010c3a7001e454cb4e9617001603c423881730d1218340f694bb0d2e0c2c08e89371272250c0df913d113223f410284b119ca0084beb80df03c1081600791532c2e081465e422b93d644fc2584205874e002c0b980f108e21a24306927909520722101c7b52bb907feb4e8d2083c7339402c8cf483c30914121805b02e2063444e873d15fa06fc59141d788d656c20e4cdc700b2375a005c7ff001e069400583cf2a6256cc1618435073e0e7413c820b02fe590a0d9c217041a18f4bda40a19bb62edc0508dc6835b16ac874419b88da1a14235868b2dba458447a88f7227a226489382452fae016c0b880df01a20634091888b1139056e1928dd68017003c00581a52bbe1ffc9dc83ca826305fcb814109805a52ea05fc4972f023492022c39b283602cc022400b849a003c05f8aef034a577c3ff820d0796002ca1a40bfac2e003a059c22506a9013e6568401195d003e00783a70022504c1d38011001e0bc402791570cfe1e6c95d815b0e9a203c14a404f874e00442419541009d024e0008ff90c2a415a027c015001e0a4c04980b302124f5434481d72d2624dc89e8019017e27ac0278c0f16d609b46384109ac36003a059c00f074e08140084015802a003e00783a72c2a004201cc68904fe00ca010cce5027a371a007c03901660e9c00887ff073611ec22e95d302120eeca74829b2d1208cc112843f0042003c1af4109873611ec08440b3812600e4b4e93d50392190404381d703921a240598697126e250c89e88fd003227ac0cd40b3817e308a027c46b08de31aa01cc039074e09fc008403f8d6e1ae414c403980720e9c8ca801080730e9c0088039047e1904107403981260e9c008868f03c25a74aef87ff007e0e4c09881e52632153c3cd804f0b7615cc3338ebf12be) (ReplayFast.packedGroup 6 0xe3c5e2847105da03442d185b124862f9c26a800d0c82198c81d40d19d66113c342821b0d3224dc49c88eb11320eac09e4051932e1a140f6879b25764a2cb2587170b4616ec263869917ce24e449e889912365f5c09e83530da6034406f81850e46138c208851300a2057a053c09b00ae031c0018d5b1732029c030409b80ae031c347800303da002c5c28cd9197e326c34580d5021a33cc34185ad013603747c78699199a3dfc7ce8939127a045c46c891f112e03843e987c70f7617141ac973d059a0d2a070cb8519e603747c78cf90bbe1d5c08184e502a21af407940d5826e153c063805719361a2c0058003170a33e42db805b0da600cc0f193dd126e44f4af18ccd0f364aec14d949f2601016e65f8cd9072632bc108956280af000c02b805b01aa038423680c7017e0434072c8511f39038602d80c700ae11b40b880d580ae016c09b80c7001601ec06740a78d12029a067c46d018b002c2068d1c80f711b43429135226e119c20680399a8a34e402980612db200e202dc0030016031403d800300b6015c005840d17a65e2cb0a805280f7000c005807b018b10345d9407b80b6000c02b800b081a2f641038bd280b704dc001805b177e015c062846b2d8e45842d185b103024a2c5dc879b00f655bc416957480b707b40018057018a033c235868b08921a1410d96c7248e458424485a30316061447a88f7251644f444c879b224e0914be3838f2aea016c0688eb3107e096400080050c260fdcb4340cf8a9e1124342800b17b25c3c47b96c7248e22642d185b10c7a4d3c921928b0e0a0732062c003018e002c048c40d1729015e06380030016015c0868091018a0354067868b088e4574ab39615199d035637180d5088e5c3cab397f911ea23ec683913d11e6449c55581b10c8217644ee803281ab002c067ccbb07ae3302062cc9f192602fc2d68f9d1f123e3c1d687d319490246001800b2d99015e001800b00ae020423581370122331c65d85b7088a122447d88f327ba029a048c68b088e5c3c8ae88fb11e6024409b869b1556168c66a879b2515029e369803281231b4c1514081818e002c11940578a9e031c001800b0ae203145bc868b08d604dc5c782f52ff218f42d185b1269e490c9458705170d000e06a805701021a2c07d800319f2376c737868529ae226449c86970d3218f40f0400381f60664040868b00ae002c053868501ca2a846ea8dbb1b6a16aca9d844d08e2127c49b8939023e047489e8899048608bc11680e1030a1d74001887b012218f43258641019e04046eb4091954211c46ea85ab093e047408f8005114e1a2ca9d89391132002c6dd8937227a090c49d8873127a21d448d82ef028207b40d683d10386063406780910152198c2e38f66831b5d3c39185610a1e1854264875f104d03963458067031a18f4072418d8d16019c70384711636002c715868503da52ec1858697023e04740d88939127a24ec44c887510e604f4beb8181005e06143ae8005114e0fec0e184b51636032473187230ef6069a053c0570102066407d868b0016336465f8ccd19e6112c17687570b5654ec49c893d11b221d418282ab0f5a09943bb871d195e029cba78cf10cc6171c2a396912662167426c86ce82c704040e940fb81f6015c2e0854f030e4d3c2cd928b0f2a063411840fb8ab2066404080570282066c07d868b0d0a1a5c49c889900162a846dd8db50fda58a4238802f29760c2c08e816281f70204345819b0d0a1a5c49c88992fae032c2e08e6125ea03ec94541a78f561eb43bc87550ebe1ad440288268337020402b8cf90b824d3c94592430f2a06340c3819a831b153c2e0818c8337170494587950eee490c67897c312e216c44b1874f02d2096c0f1883f03810666040868b00ae0664342819b0c7a069c6ed81d71cde535c44c89390d3207862d28e690202190473941d78c820c8c73941a783360664040868b00ae002c13f81d71baa36eca9d8939113219046eb9607034d075e31e868b00ce039632080e51cd5074e3208e6a8337066434280810d16015c34b8939113209fc0cd81cb9bb6535c737419b84fe0664342808100ae002c0cd8dbb035a0dcc2088d70835b002c6dd8dd50d161a5c49c8899034f0fec294419b835a38ac1fd8e4906e610446cc419980ae066431e81190c82040467a41998016015c66c8cbf19f20204345827f19e61a0c07f8caf06e60fec6724135886630ec16c84c10ede03a2040c057018e326c6908685010203e46aa85ff00c903e60c3975c8103031c02b8c9b0d0a356c69081cb0b82061c9458d570eee548c49c893d113221d4beb80cb2dd239846a9874f0b6208ea02bc00b026a03e412681350102015c07c819b0c7a066432081d703a65e2c74081010c96069a0e9ce1b2c0e0fdc70241a79cf25e2c7084199889211ac10e863d001619042e083231c36390c258916111ee06040cf80cb2b2a06620cdc63d198e111c0cd8d070d06074cbfc419b830e066a07cc081026a18f407c81e1034e1904325823f1f7237720d3c63d0c82192c12480a9096e17440d34249830e377a0f0c135010203e4235863d040e5c3cb63916111ea16c40c0913d224e06c40f08641096a168c73b85e727de18dc3f9934f0576181a0f0c6852e1e23dc44c97c7019611ac8b081812d8e168c31e92f90982153c730859d01f7)) (q (ReplayFast.packedGroup 6 0xc23080ab01be1a2c34b893d127621d443994dd000a38c470f85b10e4660b438f812f0fde031471540058086192c04780ab01be5374342868b0d2e24ec439893d10ea246c49c8899126e000c0f681410fda58a4017818501ca16c409780e908e252ec185811f07f60012062c3c11079001605e8185005e2bf4724875d000a0bbc06240e9958637ec2378109305903961fd8e4e81bf02acba280df1a7603861fd8d4681bf10042068d38818b0634b4340ab81a6000a047c2970005013e230876b0db6214441b87d90fba1ba43c28731020e007c19f87e3086e212a021c003052e000c1d980032352013c021974519361a2c67c800308c2504c6668471025e33cc34185ab2a76127c49b893d1276044c89e887510e6090c0d8808f19ea037c18b8cf10e465d3c3a7962f08221c7c4138caf19ca200c1bb847f11c650fc1f881eb0f2a0c6a047c0030c1a034c0f1404f80865d1464d8cf90d16023c679953b126e44f466c80030156014c06281e308e211fc12181b108e9010e206804308d6013c6718003025e341c34180e1014e190402c830b148e06c4071c47f08e9035607e96e8809f000c027840101a6335a027c0430d16038ca9d80d500a61a0c2d5833b084211ac49b913d048606c44708003009e0e6c1d4816e809f105cb56804e81c7000c0978cdd01c2029c02c961719d1010e001805f192e000c20b8c91080203dc0218c9881c3000c055c365090602acaf0803704be1dc40c895ba81bf08e408c40d5a826000a068c6490505033e0098114819b004c0ab40c78c7a0682055c0f501550316306817280df088403740bf80a637da00ac1ed002900461d38010814f0e9c0b940a5874e03c2043c1ed010d028e241848a81431164144409b88761d9a048c52b0ad9023e097800280bf017c0144003a4f2000a03dc68b00c101ce34581cf0d2d019e2d6869b127a21d449c891f11b203743ab853f0ace521c1be81032e9e09aa02dc5df07b9015e344868b1aad01463209246807319045554021a56216ec3cd9330800744b400181130072015c0288021018e029c02d868b014a505c01981c90c82019a010c003022600e402b805b00a2008434585cd014a505c36d88510dca0724927803500ce1c5c385863d046202a42a34021800604cc028805b00ae1a1401c80c71a4234c40109693014a355a028c05b0006014403940678d0a52ec34b846f12725e4472440659c5a016470f405b80ae00e40018113018e016c032813304461a2c0338471048a22dc44c81cb0006031c01c805700b6019409982230d16044c03384710d0a52ec31e849f019216ac0b140679c0e36d40338e0c80b7015c01c8003018e016c6ed8d5b0d161b4c0d28e73167a2fba02dc54f00ae1a1401c8003018e002c369805b1a4236ec6eb868b089a06945db80a10b6e0a4404086991b6a24e40bf889909864aec117817707c5016e369854f00ae1a1401c80030226002c227827500b6065c00e8bcf00660fec320969317b652ec49c847111322f1411792bb02fe032c0bb84c30b0100762e0801c80b7015c001811304ea1b4c01c80c7173203e46ab807b2a46354c49e85b100b501ee2e08129025a007409f84b70cc617ac302405b8e4617042a7891b10ea1eac3d687770e9e166407484c70956143a02bc0390006031c64d805700b62e14039961519e61f8466640738b7e5caa02dc03900ae2e140638c9b0d1632fc001811319f216dc02d8cf301ba226ca9d405b8072031c64d868b00ae2e1467c85b70006044c005854f00b601cc666838f2bc640e489e85bb126e046434d40738a9e4aec3cd88031dba01ec2dd80731d7a16640f1825102ee09f203dc68b19e20464391869b126e24f449d913d10ea21cc12282410f5a209c23781b10e9e1fbc67282e92a59015e06380391936015c4289415085a11fc06681e280af00e402b8cf319f216ac0638c9b0d06000c0898133199a11c424f4057818e00e464d80030b820074369808103c500e601c80570d16000c089846b048a44f447a965e8073031c04780570006044c005803900f6349468e8b9301b640ac2d6912e80f7031c02b808f00721a1411b807b113223dcb0a809080f751f49124039811e015c0638039019e2e4a01cc08f0006031c01c96c500ae002c9d2807a812312c4206805280f7103403d8b94807300e406380c480730cb4b0a808f00ae1a14063800b007244d40484039818e023c02b8467081a002c01c8b94811f015c22480030226023c3459140811f01440018133018e015c206800b1a3a34fcbc580528103071c09340578006044c00580810d1611ac122913d11ea103432a4051834a000e063800b0006015c04d868500a2023c6908bb71baa36ec34585ad03fd023e063800300ae026c0288065021a002c053868b017e0364a458f7f062a16b4bc48e2b015a028c6cc8281011d02fe0868be901c60392053c065021a2e6405f80e480cb002c0328d21176e37546dd8ddb0d16420c815406580ca1a2c05384272915029e5f4806717dd019634280651732248c459947c80a304dc04d868500ae031c001800b00a234845db8dbb1bb61a2c22685b705221a646da8937127244f444c822f01961b4c0ad879b25763b7415881770f99014604d80570006029c3458051291a0184a4585b31cd24dfc15140518d16002c5f78bcf00a2) (q (ReplayFast.packedGroup 6 0x1fc0018c47182206bc63d407fa2ce1fdc23096f7090a08840cb92b110ce051c16c836703b601dcbad407b80ae5c9c032806724f2004c019842727ba24e444c86890c8203a41fd80d319ca40ac7244067a4f22db400180d307f62f6a032c57900ad00762e0819700f6007409a928a80af104c2068057009e001493c80cd24f2015c0028067188e112c02780650c8231ec03f8c110d0a548c49c8899045e032c04780c924f20014623844b0d0a1904a918939113208bc065804f0b823984418906a811f013c03dc197003a05a2033c12f009d015e206927901be004c0198641011e015c0018c47184631d402c806718d6505c63d405780f6037c047805724f2034c0704057a4f2004c019945b084e4f7449b8059227a015caf180c501d7190407240c5a4f20312072c463043e145495d879b0136044c395917a811f49e404740df80f649e406a80b9a272118cb7b9491043e49e40018c2318f645ec2db80cb1f7a315405c927900b20cbc63540d596da44e4001407b881a49e403d80130066190402b80d501d2516c21393dd1272226406980df24f240ac1fd8e4881ab49e403d808f8026033c01940138026208c001407ba4f2023c06a96151046000c6238c2316da304403d8c7a81ab49e4019864100ae023c06a80e501d3000c623948d182103963cd8edd22ce034c01a953d07f610446c740d5a4f22db4001877322ce52ac20880352a7a2ea2047d279011e208c0018c4718462db46088c550d161ee2047d2790066033c06a80d3011e1a1406fc1e3193503560018c47184630441018c54811f5a4c49b913d24f2034c04794a701c1033e93c8b6d1732000c02c80d317b503360c38c76819316c4b748c72817353140ba40b58016000c6218c63183e2b745b440ab9a0e2e3c66a87e1194902a632097d08137026c1a340a5aede375204ec5b70b5a359a047c3fb1bf5021613f804e80ff5154027406582aa013e93c8005010e013c63a80650d1601fc63d823d019e54ec49b913d0032021462a8511188e1a0c32080ff06e630d2042c087000a013c032823d019e31d4345807f18f654ec49b913d003224f443a893911b2003c63085ab0d06276c10e847105de127c121811d023e06ec0698c4708960bb43ab877b060a03bc41483991c2901fe002804f010e003c630941707f631aa027c04f00ca11ac002800f0d16004c043840d18c63194341807f18d216aca9d8085093e24dc6218113227a0a9c4f58c5e80ff5854027c005001e01943458013010e013c62c8c65019a1114341807f009a323203fc29700fe312cbc58c14809f00140078065010e013c047840d18c631a462186830109023e0278005001e01940439417081a014c621822b18bd013e0328005001e1a2c043804f081a318c634953b126e44f44f580d318bd013e002801310a20dfc02782a880cb49e400280872e8a308c0028087001e103460f4051801e0d32026c5ab0675010e0088029183d00be69f953b1a8900160018005005e0d94087402f80060ecc0268053005e11c43458043000a1a140018051014e190402c969329760c2c49e8113036221d4032837f06ee12a42e3934f000604bc05580731c92363c2d5916527f21ddc3a781d880cb010c342802f00a2029c026805308e21904a5d811300b200142e380a902ce1a1405396931272226406597c70c820194001407388fe02e2032c66301a6577cb5694031b1e3b547a64051800a00bc026805300ca0144238868b008600140548449095212248b0863d11ea060489e91270362084a032c4710d16010c001864100b212a40698e1e80bf034c032402f80060ecc00285c7009a014c001805f015200bc1bf837700e6029c0c78d4080e7000c02f80430d0a5a4c039893d1a76356c6898875025e35542d581dc805f00142e3804d0006017c047802f1a76356c0538641025e35542d58663217900be029800300be01cc053802e80e711a405a8042809f176c027404d800a02a402186850006029434585c7019211c4026837b02da02740b5404d8006029400280c908e201341bb8043089a02a43318239081a01cc32084111b3501ce342807307120c2a026c0050b8e010c0548003081a0a5c072804d01be035411c8e6a81bf1a2c34285ab2a76037c24f40e58d0a1904b4994bb01bf24e4089889901d6059a064c003081a0ecc00182391c120164062c0d31bf5029600183b3000a0294ba28239081a355a052d745000a171c04780030c8204bc2068d5b1aaa198c2d59060813b044c065824524f61fb2028c2391c59013611c8e72805f08e46a040058006504c00183b3013a02940028003005e0144714804d00b2034c72340518086000c02880a71c725b1c2d5812f1c65014602184490d0a0142017c09d00860294002868500061034734812f01a60324723982d00b206c40178e64814b000c1d9809d000a010c00180a500be014c69e8d5308d202d402640a5874e001400180d330110276a2d8002800b000ca09800307660012017d263101a132c1954005811e00141d3804d014a010c31f893d10ea192c3428003005e0164238830b036202740559617025e085472440ab81c6393a04ed4dd008500be021863f128623f449d88731272226400183a700be192c342802f1ab61c8cb0b8d47100e209c68887ef013900be53f8042800b023c32580430d0a) (ReplayFast.packedGroup 6 0xc722406f80062ef2033c0031bb101960018cc480c3000c67b405f800633fa02cc00319c1015e0018b8c80a7000c5ba40518006382a027c0031d0501360018bf4808f000c0118e44808b00e49e64043800644b46348e450d5e38c4231848d07fe389a01cc00310a6391201bcf3d03de3f8200bc003002d00be7fb897b000100a60ea86d4804303040638021035613fc86e40218a165f2a00fc003056638bc2088d9c803b000c5eb840d17d900660018e67081a38da00ac47b053651740ac844280271e2c241836d05360ebcbc68357101e0bdc1a88a4e8023000c157400f91b2091a002c0030ad62fb2001c0032c220012001d27900060014a0b83868007000ca2d80048017118441d40058022004c005959f0026002c00780150022120caf0801924f20014149882305e2007c0148021005e120caf092bb0f3605fc00e402f80160a4cb40803702c25a4a014ca471aa22f942368e4e804324dc89e89eb1ab60ff468c401f85e2116424195e104e2027c1b0915f003e5aa4a4087f90ee6487a00ac0110026002cacf80130016003c00a80110906578400c9279000a0a4c3448823232a4aec3cd801d02260a140bf9681004200a401740378ee61bda017d693007215c2014c937227a5574688402186c2028200ac0130022002cacf8014803f1164138953d0f825aa200ac0110026002c24195e1001e006417880150ee6459c37b803f006e1fe41058361090604c200ac0130016003c93c8005002a004414980210016120caf0800f003249e4002882325761e6c00e8113003d008634496932a761a14679401f801e00140058293104624f444b801f1aaa326c5cc85ad01b6053200fc939113224dc89e89eb03c655845ed80711c910076178845906be46ac38c96950cfe128200cc459016601141cd93392836093a00ac0130016004410f84832bc2003c0be800510461164b40817f0031004e0088085002a0044009801f0042000c02b802905e611b400e40298006015c5c08b6903f25c045ca402180220054009801f0526015c2308773004200a420c8417080200bc0218c311c06317a021d16700de1f9c102926a805f343c7018d3880530cb402b802880430bc41498b810ae25a4c49c88992f8e105c0658ba506c20c9a00fc011077e004a00ed7010832307a009c0150022015c93c8087002600cc344801d1c7e2f6463486830b5a000c34c893911321904b0780e519c5007693c801300661a2400a801100ae007c00e80210086567c64b8d3f0fca00ba021c057003e105c2008ba51c062f32010c057003e49e40098033065a0084014c46d00b2105c3cd8272804311ac34482cf1701007e043800318862da41d68c62803b004493c8015003a01447018386803b004493c80130066015c2bc801d172a16dc075401d88c64fc4065801100260054235816502fa118c10f927900661a2495d80d300321fac3608113003e54f418685b71351006695d879b0135005602b9279002a34ec008970100ae49e400a8d3b0022021c630959f0005005693c80571c620044042868b00ae49e45e785b7002a0064bf58937127a44f444b8f191c3e007466c806101a636ea00ec21f22f6032c0a6857502260084714401980ae49e463080031046017a00ad27900ae2f3c2db868b010e004c7158c611c5a1a0ca9d8003127224f444c88970c82039466c950501b6549420e8151030201f40d940118032004420c80148023015c008804300060074b0d801d00ae00440218003052600540298029008e02749ee894311fa534c02684490156100406180e6809b000c1498689104611a493c826d009a105c2008c91193201fc20a404d8186067411a80ed01965a0449e889702a201f4688814f060e09c421a92e10ff208041528813109d011e00e80570022010c00182930d120054029802917362e84341804d08922de420080c3172d007602b80110086000c00a80290802034c69c401180ae014c00a8047003a0042023c68b0016000c62190c516d1007600a805700a6011c342961b003a44e4671401d85261a2c234807b0039011e3b982931046015c029801508d2013c03286412fa20c2c0d892fb008e01ca032c0a917b1013e8b387730526208c345846900ae49e4148801d00ca00fc3fc82a3135e12a40df8b83008e086200ec2930c8244e42548b808023005402b8053005202d4149801d0d0a1a0c0088e3f191202acb0b805901cd00460148053016a11841498469009e0044033807ba94e16dc89e893727b9019e341961700b22f7a027c6830d0a1a2c6318bd319ba046c2db89a901964fc200ec0570052014c05a8293002a5a4c02b805308d21a2c49b913d005202d41498243036227acaee894311fa1224224801d063e038c5c1401d80ae02d40698bcc802b005400cc01d009d005602b8053005249e400c80151c6234ec0ef8bce8033006402b802924f2019c0218d3b2c36000a033c07b00ce1a1402b805324f202a45e7800b0032459c3b9807b00ae49e45e7803f0ff20164023821917b501fe3b1804680f7015c93c80a70526000c63040678032015c01492790c1a019c66c8c111936585c0f14067a4f2035402b80290171019689c800a8033015c0148053016a0a4c93c80d3019e109c9ee8937227a0064aee8d3b2d5a344202bc0572e8a104c206806500ae49e403d811100ce)))) (q (q (ReplayFast.packedGroup 6 0x4164050904c818f023c0378d188023140c00840c58a0a0042061c5010021022e0458010818316a400840bf8ca2004205dc5b5002102e627f8010816b13f400840b38a120042056c4f9002102ae27b8010815313d400840a789e60042052c4f10021028e2768010814313ac008409f89d2004204ec4e70021026e2868010812f142c00840958a0e0042047c727002101be391801080bb0174037408d91460012044c1e70009021e42b8846810b1bac05d40818132490203fc20f289200ca017c02f09a501ee044801080e3158c024406588320d0a02fc21703d20122010c0210a92004202dc5a70021005e29e801680b30044338905480a72d6c8f74051811a0042026c54700b20042013c54300a600460088027010e214c8f08e29009a19842098c72809b00440139405010d009e011960b004d010e2a785bd0f364aec1a2859d0276549a013c85500c90046008885327c20044013809700fd009e0088853004e01343ce84872ae9009e0088027225a0144641852708fe0ffc038402780be01ec0088487010200cc013805117ee016c45b95dd1ac2103424281e70085009e013804d002250bc70840818022214c8ed807f880201c202dc0270022214c8448de300b647840214051802250bc013c02700be44b40284027809a01ec03f80110052215c113848727f6009c3a7840d107611745e8407f880201c4026801100fe12bc29d8e1080ff100403880110a7600fa03ec661009101ee03d9453002101ee2e58010809b1b1c0084019a9aa0122008c017009a0044243801880e701ec88e8073224101ee03d8815103e445203dd11f102e4432039c81b2225009e02f8be717722fc40138bc680bf017c039802319e101ce02f8401081a01c42fb8cda80e3029c429807127c2029a038c07319ce01c472380a728661d3c4308bdd00f64fec84493d11caa39442498dfd0d0e036c2d7852d1a9101ee5ee807319ce372406c80711c8e029c43094d527e901ce0388e470d5e029a038c07123c23882038c853014d019606280170099000e93c8002800b49e4002406180ba232c0374015802a001202dc21b088a016a00ac015002e00a202dc0d9033d016602c806100b601947af40678b96005a01ac03500cd01be38192c6803b007405280d919e5019e4ea804b2285007606d80dd0039019603084f11ed9018602c805b0a0e13bc7b0405b8a1614240e2405982425e3c28684f721d5014e029814515c6289202bcfff1e6e07bc7ee4053828a014c27f84e71ec1014e7ab84f321a1013e92b8016807f013c01f80231cdd00fe01f80518832012201fc04f01824f32014c0b30052116c5bb4029807e00a42058bee807f00fc3ff8038807f02cc45180388053008c059401f8e461c946d0401d80ca214c00e8c09279a019200ec419197e008c032401590aa0312009c54f0afe2b2c2bd400f9e6e07ec7ee4005802e000e038800300a6023a001c07b00060494001807b000a0324896801300b202fc22494d311ea214403d91db0066000c002801d0192004c05f913d2bba453c028400380f60014001800f003a032489680590892007c25780bf053600a4adf8014803f103403f400f80f6000c002839b0022003c05980a90892105c1038687018e01bc22c827102964ce405a818108d257041164003800a000c007912d00b1003e008912d00ad000e002807b08fe11240078003101620444078033002a0e6c008809b082e11ac34680c7091223d42a7913d2ac2090c08981b107d60a840bb803f052a0b6404a9124802b00cc002807b003a032402880c508d61a348ae80bf091223d489e95610486044c0d8801480074aec0078005089201ec23f8003003e5ad4008938b0066026c0d8868d1481007e00780050006112403d801d017e122447a913d11c2014408d801f1d4a55841624051881a027a00fc47f109e1ddc2cb858f066e0a2cbc683f10b720744915400fa29e01ea002c07b229e01ecb03807b282e01ec0658073225a0184050809d0d1a086c055800500a211c4af188b701a6019c1c780d91d66003a002c005010a028403e807b019601cc896806101020274346801f015611fc14d8e0300ce0364051879b00b6006433182172292068c09f817f2b2d016e95d880f0f3613942da814d02260054a4f81d100b5028e2268893112a44f444c88d9045206041d8820d060606c4212824280fb01ec0658073225a018404e868d003e02ac03e80ad010e505c04280050b6a1c8c55a80511c06019c06c8151089a224c44a913d1132028c11482d705ba0ec480c407b8186032c0618401002202e2029c053081a004403d40bf881a02fa02cc40d00b1032e00880aa80e3106420980730022005c20c80aa808f16143404045885e478a01cc0710072351402184931c61010e021841918d1010e0228070807300e403880432792390a021c68d01962f640238e3100e20334353804319c622dc44c960f1c7e16f403840cd81962f64af180d681974f840384003800656d2064c003056501260018048818f000c5d740c5800615aa061c0032df50306001918a8173000c5f140b580062f2a059c003180502ae0018bec8153000c5fd40a78006394a050c0031ce1027e0018d42813b000c6ac409b80062e7a047c00318f1021e0018e66810b000c73a407f800638f203dc00318cd01ce0018e2e80e3) (q (ReplayFast.packedGroup 6 0x1760938f3c807700ec09e811b0076049c09f8017016e0174024805b1e621cec03d80cd20c5017600b813f0236017402f80cd00f6022c0d4801480bf17c408d873b1d864ac202ec5f1002e046c39d813f016e017474792b080bb00ec00b811b024e04fc05b80cd0be217f40be84c30216046c7438f3100ba0294bc193991e5d01762f8868115964c1a02bcf35014a3cba01dc1170be217ec903883510721bc421984610d021d140848774803f007c0da80c6802703f404e80b91e5d003e0fd8fd8800f001c009800f0152049c88d80ad21f5003e0078007013e049c078403582620122007c00f00be003c003813501f2021481f400f8bfa04c4007807c8027001c00980a91ede3d8c03380350e1605fa01ad08502b2183c03f4013824e3dea003c007007612ac06180351d8e011c00985850bea015a023c077030a011c0f680e880771c340bf8035800e00d407d8f6a806b001c05c9064802704c4a1040079d8e018400380350262153c009815300f246f40838182802704c4009403580c23b1c01a8585011246f476380ef237616342c589710076018c041805c811300d4084806102f6438a01ad051000e01847638035237a3b1c01d91030d0202cc2f8910a806b46ec00380610b26164401a89710076440c03180b3221617ec2fe805da1423f4488b90af22323fac02e914d076d00d62aa800700c2137408a803500f304948814035806a4c42003c0611d8e3d647b986eb00f21314003896d237a04542c2812c80f33b1c2a792b10be246f41c2808880c33b1c03c8f5900c23dbc04a8f6b01d63de4077c585239903ae030881f1edd020e2c285f880c3018431380830bfa015e02b807c8107018430f8ec72561018638e8ec70baa25c47a28ec7237617f479f80631e3e17ec2f893991ef21a0478d83b70b2222fc0308f7680f33b1c04b80ef00f20144041818912e2062c8dd85fd0bf617c40238fe703de025c04d84c71d8e42a480a910701d64e641db87131f9622fc88288cb25d1062e76385d4831301e431385fd00ad020e0778079012e026c8808ec70b0a17e40c94079812e026c38e8189009e44040c5897100f242ac2c681310b163f3402491bb221e44b484e92e9119a234c8dc802b1102020c9ef82fd021a3e9a0c5c09b012e06248808ec72ff9062676385d500f9061e093815681df1c74077809721b6049c8734185826201f208ec06d0239042e10f84d1046a4a14085417b8e1a03e206bc70901f1004606b8011221a031487040a3814643e486a80c51ec9028e05180a1015a3d6a051cf7501464392074c17b01d1026604c91ee81d31634316897281a703a404d80ad20b102160968a690e12058c069931300bf021402f41818e1a05fe08480f882fb08948b4417781f20444412417381f20444376400588b60012044c0890009037e06f8004803300640024043808600120b8ca07000901f603e800480e301c40024087810e001201ac035000905be0ca800482db1964002416ba86200120b4c5330009059e21c800482cb129c002407580ea00120b1c345000905861a4800482bf2b04002415ba90600120acca9d0009055ea6a800482ab4b2c0024153aa4200120a8d4530009053e91e8004829b4f24002414ba80a00120a4d2510009051e9718004828b48fc0024141a34e001209fc661000904f642b80048277214c002413790b6001209ac5d3000904ce2e18004826316f4002412f8d4a0012096c6a3000904a63508004824f1a7c00241258166442a090d44b00090476002944b023a469c08f815325aa54aa08fc00528da054c1a4411d800a04741a494fd0ba9047603681490ba9046e32f800482333c5c08c81f31e4904660fe81f71fa5045e3538004822b194c002405b8182016c00140f981f21cca069c0d31e664164051904c807725b4003931080130024003803b0d99044e230883910761f043f183bc80b7016c06080288023026c00890e481af035c7b8411181f245d2001c111000610345f44111811a2f4a087d0090c2643f2011c0f90d55000e0118002821317242e68002820f03e498140e392e2038a060c0bb018200fa07fc0ff2095034e069801101564122081c20901324db2080c58b222103fe79880a320ad03f679680a7209103ee05c8f3681f3001437386e910a620d207bcf2d016a3cd207ac0b9209d02363ff808c815303d407b80a9015a3dba07bcf63013643ca07acf73221602ac87b40f39e7a4154051905e81e33dec87d80a321cd030e0778f6f1eb2030c7b940ef81de437c04d90e281df0314008910a813f03bc7b18f6f013e3d62077c0ef21be02ac86940ef8022028c87940ed815a3cc2067c0cf1e6103ae88090ed2fba402a074cf3301523cba073c45107365ef4b05873b22ea0b4c53a40e5a0aa41ac04e905e81c7517c95b8a7481c30384071904f013a416a071c0b5014a4122070d0572096028483140158092281c00a40df90a616f4926817705d6062206ec07b1e79035e7ba80c31eb503567b88f7501523d92069cf2f013e3cb2067d063018a412a047c08f1e5a3cd40508f2e811f023c82780a320b5023e05680c520910226a95808f2a410136200840d1b9636fc23f8088804f01342fd8026811f1bac981401f803e023c6d640cd80de00a2064c0c920b641b404f904e819747ec35d40c9819202a406190488193) (ReplayFast.packedGroup 6 0xc404b809b017e00a404680ad00f60284346841901222b4400c403182da00740008014805301bc83f806f20da049c018401d800a05c40244015803a001400a401d8016002493c841900c9002604b801d00f600a4004813b000d00a6799805b005100c603780a120c5002e005809702e200f4018402b814e00ac7ce403d844e01cc09b803d00de00fc03a8f9c807b019c83f4031807a11ac09d8030807b089c001807302763e72018c227010e00f2015c0891f1d002e0b8800b02d6025c005805f009201ec05f97e50ee21bd401585fb2f3e3cca015c0970016017c024807b026e00ac79e805f047a0264003402b80da1bd409b802b00624e84025406d80be012403d8eb11d0e0dd4c0a402b80be012403d807f011a00aa018c05f00da007c1ba808a8017025c230823d02760544052800b10721d8c3b8808f029601b409f809d0061023e0b3813b0b16161412888468113012403d80bf024e02167c88f33010a057203fceb114d23a1a031c0b10111012e26e862d0225006e025808f0035012e0b0813900fe028a00dc04b0281000600080630035029603180b280cf018c052403180c600c2017c063005d005e00b806680a7005c0294099802e0262058c06302f5027600b809c80c3005c03040ad80c6035a055c06301f102a600b8714814f018c0608000802b018c00a402380c6008a051c0172fe5028605d800080f701ec000409b802e0ada04ac0172c99024e00b87c881232ad40004033802e00ca047c01704dd02360318110810f55540004085802e4e32041c0172ced01e600b80b080ef0364000407581b60002039c017021901c60318d5a8073018c01c406580c633e202cc063002e0e3a01fc063007d002600b912d001247ba023c0170002012408b8f9d02661c5406e40138baa004a014c05d0025000693c8005002e023400080650091007631e8155017d003600b80630bce027402340018242046c0318017001a121c00e813100520454000817b00b201c42ea4059822a0164009400180c602d4000407180de3b0a00ec54f04420074311926a803b12142a7813f01be28c2006c0df001a04dc0ab400d802e01c4006807317321a345ed846f010e07945b681b72a3a3aa445c892f003a0342039c071010e09a2038c131028d01b604780a0805700ac03a401380c6004a02cc13f0109015609f8b54805b00b439d404f80be01c2025c01700da593200ec5e12561000e00b801d012a000a01ec017000604345a3804c806f0fcc05b4035827e079408d8006805b042405c402b8c5a056200dc0170bce04540f6807b017e01bc04e81771ed9006695d8ccc800f00d40f6802d0032005c00d8007005600f41878058805700ac80240358032001401a402d800e001403e90468033001400c8017000e006c802812901ca01b494c802b83e23f8200dc117025e001ca6585fb1069001e003813f022e006c0038117027e00d408b8109005641fc0bd80f28057001c08b80110c7a1c7401580a31d261afa015c0c502d1006e2fe8011030e0122008c0372009001e08b900500aa0044003801b1ee24434015910d015a43d478680ef00e500ae7b880ad21ea3c34027858d0e2e04c4bfe8fcf009246ec4b884e30b16427c856911100561bfc198802c8037001c02a90050036035404d80ab21f1006e025801102625ff407791bb12e2020c0fa807701363d047be801b1e4101de88e90a300363fb2025ce9301363c4a003c0550022046402580bf002204240278f71221a02b403d90f500523b5c003879f0201015602a8109009e01e404882b700ee044488a4091821205ca03cc0550212013c802861102e60ada02ac109009e06040b9927900660444053402d84aa015402f912d00664e347d48143017a048c0168891037a4c9203bc6150c1e4032033c0412dc100c60188000805f00bc05b811102b500be0278099006600bc08880b68003005c000405b8bfa5142000c13f000202dc019805702060104bf9807700b641ac9908092800302dc2f88067024e00cc76880a90d02040c02080790122161c0658000816f0324070812700b101fe020807e803f02dc00f804e8173007c09640b581ae058a059c13b014900c62c58127006102a60548f3c806347ec09385850b1600c2054d07f015a417a018c84700621d4a053c10f21e9029608880d7108d017e09f81648027004c0bd805e811f17ec04740a181a63cd483680ab20b5027e00b8174813b04543e4404782ee011a04bc11b02a902562978b84811740d481e80a1206d021e09f812080af015c0434013802603fa044c157020e058a02bc057014e025c82d405f819e017c07b4087a0ae03b4831407f823e01fa042c06d023a01feb26814080fb005c16e80b680f30ae48024077afe60582030c0b700da4a044b882e080a30b4409593be808f04540988020801f003c798403b873625c4a209688803f01dc00f8115002e0adc01d813f023602dc047866d00c6033479a80611d86011c7fe803500a206d45c84077822a046c39d813d029e1edc04391fb02f1007e09f811b002e02dc03b807b003e1cec0a787d11e55007e09f811b002e02dc03b807b1d0e00ec7968115011e3cd433680b5019e049c0238f230292007a03bc03b027e046c00b80b70092509439d8015017604c406740638212053a030c0f5019d017e067809701e9))) (q (ReplayFast.packedGroup 4 0xfcc020979f01460582005c1ed0006027404c800100c24a440f6801f00d60b5403c8041016d000ea1d8001812e07b4000800300f602fc006800b003900362428023002e55ec05b92d507e655b2005c4850046168c053801b00260052001c07b017e00040f6811501260034053801c8003002c20c800119364f541ef4001812e000401986490032028403d801d003200040198649005207b400c80010066192403d8063044e02a409d8227005200ac0108002800300640b680008007089c03a8077009a000a00ec01d1e790086055870f011a00b40038f3d0132014c034807d05b611f41f68095008900362f3800d02fa02ba006c1150019006620c822703da025c05f807b003200fc03a8021005e029c7d180a91ecd00be0108019007e01d404b807b017e089c0f680848043006401f8075012e07b41138021024e011a010c0a700f6089c0f68f31015200aa00cc00b03da025c038801900270884098801b0025006600581ed012e01c40988063003600561b880208017025c005912d043e005403780a10032013c0248131020a4ac403190bf0086016200cc0150142002c896823d017e01ec01480b1015a058c00c860d036a00c400e8099262600bc02a8ff88063001c04c8f3c803b3cc40938f32803300540058001013d002e00a800b003a) (q (ReplayFast.packedGroup 3 0x4dc008400d800211dc00481ed0cf6179c5184009800211cc00380030012607c9e1802503d2049c08d811501ce00ec0134009800e000c005811b0372001c00180088017001c00181e88013049c00780a1082600e2003c007026e0002003c001000e0884994816f0b12045a003c15f001607b4004814d0102001a005c00d02be002c2fe806700021144b4d80b701c600d2006c15f022a002e03d80bf1ee2000e0018133028a000e000800d03da007c0058003026e5bd404c8050801b000400581ed0006007c1b482dd010600340f6809c801b056c35d803707e60584bcf400b83da000404e800b026e056c03386bb006e) (ReplayFast.packedGroup 1 0x281710092002c08d8001000e4ca4110800b000601ec00693990012017402b40098002001c23b8022800f002c08a8009000e000c00081ed03ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37101 : (runProg 6 (evenMask 217) (s37101,get4 s37101 0) p37101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h60 h64 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u106 Z2992 106),(R (R Z7304 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u28 Z585 28),Z4132,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z4890,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u106 Z2182 106),Z5526,(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨Z147,Z3357,(R (R Z7479 u16 16) u80 80),Z147⟩,⟨Z930,Z4262,Z930,Z930⟩,⟨(R u93 Z1593 93),Z5016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z5803,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z291,Z3632,Z7798,Z291⟩,⟨Z1114,Z4471,Z1114,Z1114⟩,⟨Z1832,Z5153,Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R Z6626 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,⟨Z1244,Z4755,Z1244,Z1244⟩,⟨(R Z1975 u110 110),Z5334,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z2815 127),(R (R Z6902 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 (R u28 Z3067 28) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4154,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z4925,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2218,Z5588,Z2218,Z2218⟩⟩,⟨⟨Z181,Z3417,Z7552,Z181⟩,⟨Z970,Z4325,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5067,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u110 110) u111 111),Z6070,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R Z322 u39 39),Z3675,(R Z7852 u64 64),(R Z322 u39 39)⟩,⟨Z1142,Z4520,Z1142,Z1142⟩,⟨Z1850,Z5211,Z1850,Z1850⟩,⟨(R u60 Z2639 60),(R Z6763 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z499,Z4011,Z499,Z499⟩,⟨(R u93 Z1292 93),Z4780,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5376,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2843,(R (R Z6981 u24 24) u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3244 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4196,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4952,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2248 60),Z5638,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R Z7664 u24 24),(R u65 Z221 65)⟩,⟨Z999,Z4376,Z999,Z999⟩,⟨(R u106 Z1755 106),Z5093,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2511 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1179,Z4568,Z1179,Z1179⟩,⟨Z1866,Z5241,Z1866,Z1866⟩,⟨Z2705,(R Z6805 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z533,Z4055,Z533,Z533⟩,⟨Z1352,Z4813,Z1352,Z1352⟩,⟨(R u103 Z2060 103),Z5437,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2877,(R (R Z7076 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z3306 126),(R (R Z7461 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4980,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u106 Z2281 106),Z5698,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z265,Z3536,(R Z7753 u64 64),Z265⟩,⟨(R Z1037 u92 92),Z4408,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z1810 103),Z5122,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨Z1228,Z4734,Z1228,Z1228⟩,⟨Z1943,Z5273,Z1943,Z1943⟩,⟨(R u126 Z2768 126),Z6850,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z559,Z4080,Z559,Z559⟩,⟨Z1386,Z4843,Z1386,Z1386⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3037 127),(R Z7369 u64 64),(R u65 Z20 65)⟩,⟨Z600,Z4138,Z600,Z600⟩,⟨(R u28 Z1424 28),Z4906,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5536,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩⟩,⟨⟨Z159,Z3378,(R (R Z7483 u16 16) u80 80),Z159⟩,⟨Z934,Z4278,Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5025,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z5974,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z295,Z3639,(R Z7811 u64 64),Z295⟩,⟨(R Z1119 u24 24),Z4491,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5178,Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6643,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3986,Z471,Z471⟩,⟨Z1248,Z4759,Z1248,Z1248⟩,⟨(R u103 Z2007 103),Z5343,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7415 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4167,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z4932,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2225,Z5598,Z2225,Z2225⟩⟩,⟨⟨Z185,Z3439,Z7607,Z185⟩,⟨Z980,Z4331,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5074,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6234 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z330 103),Z3691,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1146,Z4532,Z1146,Z1146⟩,⟨Z1854,Z5217,Z1854,Z1854⟩,⟨Z2651,(R (R Z6780 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u106 Z503 106),Z4016,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u28 Z1309 28),Z4788,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2043,Z5385,Z2043,Z2043⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7021 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7444 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4202,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1503 29),Z4957,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2252 60),Z5654,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z244,Z3496,(R Z7671 u24 24),Z244⟩,⟨(R u28 Z1009 28),Z4380,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1773,Z5102,Z1773,Z1773⟩,⟨(R u113 Z2515 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1183,Z4597,Z1183,Z1183⟩,⟨Z1870,Z5248,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z6819 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z542,Z4062,Z542,Z542⟩,⟨(R Z1356 u92 92),Z4820,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u103 Z2064 103),Z5444,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2881,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,(R (R Z7466 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z901,Z4230,Z901,Z901⟩,⟨(R u29 Z1555 29),Z4987,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),Z5713,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z276,Z3572,Z7769,Z276⟩,⟨(R Z1041 u92 92),Z4427,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1820,Z5129,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R Z6565 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3860,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1232,Z4738,Z1232,Z1232⟩,⟨Z1948,Z5299,Z1948,Z1948⟩,⟨(R u126 Z2774 126),Z6857,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z563,Z4100,Z563,Z563⟩,⟨Z1406,Z4850,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5494,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2933 113),(R Z7277 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3044 127),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z614 u80 80) u92 92),Z4143,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z4910,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2198,Z5547,Z2198,Z2198⟩⟩,⟨⟨Z163,Z3388,(R (R (R Z7487 u16 16) u64 64) u80 80),Z163⟩,⟨Z954,Z4298,Z954,Z954⟩,⟨(R Z1654 u92 92),Z5057,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2446,Z6015,Z2446,Z2446⟩⟩,⟨⟨Z299,Z3645,(R Z7829 u64 64),Z299⟩,⟨Z1127,Z4498,Z1127,Z1127⟩,⟨Z1840,Z5196,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3996,Z488,Z488⟩,⟨Z1252,Z4768,Z1252,Z1252⟩,⟨(R u103 Z2015 103),Z5353,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z2828 127),(R (R Z6939 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3199 126),(R (R Z7421 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z696,Z4172,Z696,Z696⟩,⟨(R u93 Z1486 93),Z4939,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z5604,Z2235,Z2235⟩⟩,⟨⟨Z189,Z3456,(R Z7622 u64 64),Z189⟩,⟨Z986,Z4347,Z986,Z986⟩,⟨Z1735,Z5078,Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3724,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,Z4537,Z1167,Z1167⟩,⟨Z1858,Z5224,Z1858,Z1858⟩,⟨Z2673,(R (R Z6785 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,⟨(R u28 Z1321 28),Z4795,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2047,Z5418,Z2047,Z2047⟩,⟨Z2869,(R (R Z7053 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R u126 Z3292 126) 127),(R (R Z7448 u16 16) u80 80),Z88⟩,⟨Z830,Z4207,Z830,Z830⟩,⟨(R u93 Z1527 93),Z4966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2262 60),Z5663,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z255,Z3503,Z7735,Z255⟩,⟨Z1021,Z4388,Z1021,Z1021⟩,⟨Z1789,Z5109,Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3813,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1190,Z4606,Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z5254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2737,Z6839,Z2737,Z2737⟩⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,⟨Z1360,Z4828,Z1360,Z1360⟩,⟨Z2069,Z5450,Z2069,Z2069⟩,⟨Z2885,Z7158,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R (R Z7471 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z920,Z4235,Z920,Z920⟩,⟨(R u29 Z1567 29),Z4998,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2303 45),Z5738,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z283,Z3595,Z7776,Z283⟩,⟨(R u93 Z1070 93),Z4447,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5138,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6575,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1236,Z4742,Z1236,Z1236⟩,⟨Z1957,Z5316,Z1957,Z1957⟩,⟨(R u126 Z2778 126),(R Z6868 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u28 Z568 28),Z4107,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R Z1410 u92 92),Z4859,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u106 Z2164 106),Z5510,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z2950 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 (R u28 Z3056 28) 60),(R (R Z7405 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z618,Z4148,Z618,Z618⟩,⟨(R u60 (R u28 Z1432 28) 60),Z4917,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2211,Z5572,Z2211,Z2211⟩⟩,⟨⟨Z167,Z3397,(R Z7505 u24 24),Z167⟩,⟨Z962,Z4318,Z962,Z962⟩,⟨(R (R Z1658 u80 80) u92 92),Z5061,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6043 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z306,Z3654,Z7834,Z306⟩,⟨Z1135,Z4516,Z1135,Z1135⟩,⟨Z1846,Z5204,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4006,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1261 29),Z4773,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5364,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u103 Z2832 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4190,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1491 93),Z4943,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2240 u111 111),Z5613,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z193,Z3463,(R (R Z7651 u24 24) u64 64),Z193⟩,⟨Z992,Z4355,Z992,Z992⟩,⟨Z1750,Z5084,Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1172 u24 24),Z4553,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1862,Z5235,Z1862,Z1862⟩,⟨(R Z2678 u124 124),(R (R Z6790 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,⟨Z1341,Z4803,Z1341,Z1341⟩,⟨(R Z2053 u39 39),Z5426,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2873,(R (R Z7072 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3299 127),(R (R Z7454 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4211,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z4973,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,Z5675,Z2273,Z2273⟩⟩,⟨⟨Z261,Z3528,Z7742,Z261⟩,⟨Z1028,Z4402,Z1028,Z1028⟩,⟨(R u103 Z1798 103),Z5116,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z389,Z3823,Z389,Z389⟩,⟨Z1197,Z4679,Z1197,Z1197⟩,⟨Z1924,Z5263,Z1924,Z1924⟩,⟨Z2753,Z6843,Z2753,Z2753⟩⟩,⟨⟨Z551,Z4075,Z551,Z551⟩,⟨(R u28 Z1370 28),Z4834,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2074,Z5459,Z2074,Z2074⟩,⟨Z2890,(R (R Z7194 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R (R Z7475 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z924,Z4240,Z924,Z924⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5007,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z287,Z3617,(R Z7786 u64 64),Z287⟩,⟨(R u93 Z1083 93),Z4454,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5144,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6591,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3975,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1240,Z4751,Z1240,Z1240⟩,⟨Z1969,Z5328,Z1969,Z1969⟩,⟨Z2791,Z6875,Z2791,Z2791⟩⟩,⟨⟨(R u28 Z575 28),Z4126,(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u28 Z1416 28),Z4870,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u106 Z2171 106),Z5517,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z2979 126),(R (R Z7299 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2999,(R (R Z7305 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z587 u16 16),Z4134,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1421 28),Z4894,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5527,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩⟩,⟨⟨Z148,Z3359,(R (R Z7480 u16 16) u80 80),Z148⟩,⟨Z931,Z4266,Z931,Z931⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5017,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2331 45),Z5807,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3633,Z7803,Z292⟩,⟨(R Z1116 u24 24),Z4472,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z5159,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6630,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,⟨Z1245,Z4756,Z1245,Z1245⟩,⟨(R Z1976 u110 110),Z5335,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u103 Z2816 103),Z6907,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 (R u28 Z3068 28) 60),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4155,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z4926,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2219,Z5589,Z2219,Z2219⟩⟩,⟨⟨Z182,Z3422,(R Z7556 u64 64),Z182⟩,⟨Z971,Z4326,Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5068,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6078,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R Z323 u39 39),Z3679,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1143,Z4529,Z1143,Z1143⟩,⟨Z1851,Z5212,Z1851,Z1851⟩,⟨(R u60 Z2645 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4012,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1293 93),Z4784,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5377,Z2030,Z2030⟩,⟨Z2846,Z7009,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3246 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4198,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z4953,Z1500,Z1500⟩,⟨Z2249,Z5639,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z226 65),Z3491,(R Z7667 u24 24),(R u65 Z226 65)⟩,⟨(R u28 Z1003 28),Z4377,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u106 Z1756 106),Z5096,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2512 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨Z1180,Z4571,Z1180,Z1180⟩,⟨Z1867,Z5242,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z6806 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z536,Z4056,Z536,Z536⟩,⟨Z1353,Z4814,Z1353,Z1353⟩,⟨(R u103 Z2061 103),Z5438,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2878,(R (R Z7077 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3317,(R (R Z7462 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z883,Z4218,Z883,Z883⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4982,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u106 Z2283 106),Z5708,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z267,Z3538,Z7754,Z267⟩,⟨Z1038,Z4422,Z1038,Z1038⟩,⟨Z1815,Z5123,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6547,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3832,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1229,Z4735,Z1229,Z1229⟩,⟨Z1945,Z5279,Z1945,Z1945⟩,⟨(R u126 Z2769 126),Z6851,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,⟨Z1401,Z4844,Z1401,Z1401⟩,⟨(R u45 Z2095 45),Z5469,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R Z7230 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3038 127),Z7372,(R u65 Z21 65)⟩,⟨Z606,Z4139,Z606,Z606⟩,⟨(R u28 Z1425 28),Z4907,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5537,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩⟩,⟨⟨Z160,Z3382,(R (R Z7484 u16 16) u80 80),Z160⟩,⟨Z936,Z4290,Z936,Z936⟩,⟨Z1641,Z5042,Z1641,Z1641⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z296,Z3641,Z7818,Z296⟩,⟨(R Z1121 u24 24),Z4494,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5179,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6647,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,Z3988,Z476,Z476⟩,⟨Z1249,Z4762,Z1249,Z1249⟩,⟨(R u103 Z2009 103),Z5347,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 Z2822 127),(R (R Z6936 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3125 29) 45),(R (R Z7417 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),Z4168,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),Z4933,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2229,Z5599,Z2229,Z2229⟩⟩,⟨⟨Z186,Z3451,Z7613,Z186⟩,⟨Z983,Z4332,Z983,Z983⟩,⟨Z1712,Z5075,Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z332,Z3716,Z332,Z332⟩,⟨Z1147,Z4534,Z1147,Z1147⟩,⟨Z1855,Z5218,Z1855,Z1855⟩,⟨Z2660,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u106 Z504 106),Z4025,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 Z1310 28),Z4789,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2044,Z5403,Z2044,Z2044⟩,⟨(R (R Z2865 u24 24) u64 64),Z7022,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7445 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4203,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),Z4960,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2259 60),Z5657,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z247,Z3498,(R (R Z7672 u24 24) u64 64),Z247⟩,⟨Z1016,Z4382,Z1016,Z1016⟩,⟨(R Z1786 u39 39),Z5103,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3794,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1184,Z4599,Z1184,Z1184⟩,⟨Z1871,Z5249,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6820 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z543,Z4065,Z543,Z543⟩,⟨(R Z1357 u92 92),Z4821,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u103 Z2065 103),Z5445,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2882,Z7147,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z904,Z4231,Z904,Z904⟩,⟨(R u29 Z1556 29),Z4991,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),Z5719,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z277,Z3589,Z7770,Z277⟩,⟨Z1042,Z4428,Z1042,Z1042⟩,⟨Z1821,Z5132,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R Z6567 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3861,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1233,Z4739,Z1233,Z1233⟩,⟨Z1950,Z5303,Z1950,Z1950⟩,⟨(R u126 Z2775 126),Z6858,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z564,Z4102,Z564,Z564⟩,⟨(R Z1407 u92 92),Z4853,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5495,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),Z7278,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3049 u124 124),(R (R Z7402 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z615 u92 92),Z4144,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z4912,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2199,Z5553,Z2199,Z2199⟩⟩,⟨⟨Z164,Z3392,(R (R (R Z7488 u16 16) u64 64) u80 80),Z164⟩,⟨Z957,Z4300,Z957,Z957⟩,⟨(R (R Z1655 u80 80) u92 92),Z5058,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2456 u64 64),(R Z6026 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3649,(R Z7831 u64 64),Z300⟩,⟨Z1128,Z4499,Z1128,Z1128⟩,⟨Z1843,Z5197,Z1843,Z1843⟩,⟨(R u113 Z2613 113),(R Z6670 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3998,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1253,Z4769,Z1253,Z1253⟩,⟨(R u103 Z2016 103),Z5358,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3202 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z714,Z4174,Z714,Z714⟩,⟨(R u93 Z1487 93),Z4940,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2236 u111 111),Z5608,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z190,Z3458,(R Z7643 u24 24),Z190⟩,⟨Z988,Z4350,Z988,Z988⟩,⟨(R Z1736 u42 42),Z5079,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2497 49),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3735,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1169 u24 24),Z4538,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1859,Z5229,Z1859,Z1859⟩,⟨(R Z2675 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,⟨(R u28 Z1322 28),Z4800,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2048,Z5419,Z2048,Z2048⟩,⟨Z2870,(R (R Z7068 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u126 Z3293 126) 127),(R (R Z7451 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4208,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z4967,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u106 Z2269 106),Z5667,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z258,Z3505,Z7736,Z258⟩,⟨Z1022,Z4398,Z1022,Z1022⟩,⟨(R Z1791 u39 39),Z5110,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨Z1193,Z4607,Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z5258,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2746,Z6840,Z2746,Z2746⟩⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,⟨(R u28 Z1362 28),Z4829,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2070,Z5454,Z2070,Z2070⟩,⟨Z2886,(R Z7187 u64 64),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,(R (R Z7472 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z921,Z4236,Z921,Z921⟩,⟨(R u93 Z1580 93),Z5002,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2304 45),Z5739,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z284,Z3613,Z7777,Z284⟩,⟨(R u93 Z1076 93),Z4450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5139,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1237,Z4745,Z1237,Z1237⟩,⟨Z1962,Z5321,Z1962,Z1962⟩,⟨(R u126 Z2780 126),Z6869,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z569,Z4122,Z569,Z569⟩,⟨(R Z1411 u92 92),Z4862,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u106 Z2165 106),Z5512,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z2961 60),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3060 60),(R (R Z7406 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4150,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z4922,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2212,Z5573,Z2212,Z2212⟩⟩,⟨⟨Z172,Z3399,(R Z7506 u24 24),Z172⟩,⟨Z967,Z4319,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6046,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3656,(R Z7836 u64 64),Z308⟩,⟨Z1137,Z4517,Z1137,Z1137⟩,⟨Z1847,Z5208,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6743,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,Z4007,Z496,Z496⟩,⟨(R u93 Z1281 93),Z4775,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5367,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u65 Z62 65)⟩,⟨(R Z722 u110 110),Z4191,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1493 93),Z4946,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2241 u111 111),Z5619,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z194,Z3464,(R Z7654 u24 24),Z194⟩,⟨Z993,Z4369,Z993,Z993⟩,⟨(R u106 Z1752 106),Z5089,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2508 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1173 u24 24),Z4555,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,Z5236,Z1863,Z1863⟩,⟨(R Z2679 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,⟨Z1342,Z4807,Z1342,Z1342⟩,⟨(R u103 Z2057 103),Z5432,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2874,(R (R Z7073 u16 16) u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 Z3300 127),(R (R Z7455 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4212,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z4974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2275,Z5676,Z2275,Z2275⟩⟩,⟨⟨Z262,Z3531,Z7743,Z262⟩,⟨Z1031,Z4404,Z1031,Z1031⟩,⟨Z1799,Z5117,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6535,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z391,Z3825,Z391,Z391⟩,⟨Z1198,Z4694,Z1198,Z1198⟩,⟨Z1936,Z5264,Z1936,Z1936⟩,⟨Z2757,(R Z6847 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z555,Z4077,Z555,Z555⟩,⟨Z1374,Z4838,Z1374,Z1374⟩,⟨Z2075,Z5460,Z2075,Z2075⟩,⟨Z2891,(R (R Z7195 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R (R Z7476 u16 16) u80 80),Z139⟩,⟨Z926,Z4254,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z5775,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z288,Z3618,(R Z7790 u64 64),Z288⟩,⟨Z1091,Z4455,Z1091,Z1091⟩,⟨Z1829,Z5148,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6595,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,Z4752,Z1241,Z1241⟩,⟨(R Z1971 u110 110),Z5329,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2794,(R Z6877 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u28 Z579 28),Z4127,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z4871,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u106 Z2176 106),Z5521,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u126 (R u106 Z2989 106) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3002 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z593,Z4135,Z593,Z593⟩,⟨(R u60 (R u28 Z1422 28) 60),Z4904,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5528,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z152,Z3372,(R (R Z7481 u16 16) u80 80),Z152⟩,⟨Z932,Z4270,Z932,Z932⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5023,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2333 45),(R (R Z5895 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z293,Z3635,Z7808,Z293⟩,⟨(R Z1117 u24 24),Z4476,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5160,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6631,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,Z3983,Z465,Z465⟩,⟨Z1246,Z4757,Z1246,Z1246⟩,⟨(R u103 Z2004 103),Z5336,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 Z2818 127),(R (R Z6932 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨Z35,(R u60 (R u28 Z3072 28) 60),(R (R Z7413 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4156,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z4928,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,Z5593,Z2223,Z2223⟩⟩,⟨⟨Z183,Z3424,(R Z7571 u24 24),Z183⟩,⟨Z972,Z4328,Z972,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5069,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z6110 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z328,Z3689,Z328,Z328⟩,⟨Z1144,Z4530,Z1144,Z1144⟩,⟨Z1852,Z5213,Z1852,Z1852⟩,⟨(R u60 Z2646 60),(R Z6778 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4014,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1304,Z4786,Z1304,Z1304⟩,⟨Z2041,Z5378,Z2041,Z2041⟩,⟨Z2852,(R Z7015 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3255 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4199,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z4954,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2250 60),Z5643,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R Z7668 u24 24),(R u65 Z227 65)⟩,⟨(R u28 Z1004 28),Z4378,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1761,Z5097,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R (R Z6327 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨Z1181,Z4572,Z1181,Z1181⟩,⟨Z1868,Z5243,Z1868,Z1868⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z539,Z4058,Z539,Z539⟩,⟨(R Z1354 u92 92),Z4815,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u103 Z2062 103),Z5439,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2879,(R (R Z7078 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R (R Z7463 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z894,Z4219,Z894,Z894⟩,⟨Z1553,Z4985,Z1553,Z1553⟩,⟨Z2286,Z5711,Z2286,Z2286⟩⟩,⟨⟨Z270,Z3540,(R Z7758 u64 64),Z270⟩,⟨(R Z1039 u92 92),Z4423,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1818,Z5127,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6559,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1230,Z4736,Z1230,Z1230⟩,⟨Z1946,Z5280,Z1946,Z1946⟩,⟨(R u126 Z2771 126),(R Z6855 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z561,Z4087,Z561,Z561⟩,⟨Z1402,Z4845,Z1402,Z1402⟩,⟨(R u45 Z2096 45),Z5475,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R Z7231 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3042 127),(R Z7382 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4140,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z4908,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2189,Z5538,Z2189,Z2189⟩⟩,⟨⟨Z161,Z3384,(R (R (R Z7485 u16 16) u64 64) u80 80),Z161⟩,⟨Z941,Z4294,Z941,Z941⟩,⟨Z1647,Z5043,Z1647,Z1647⟩,⟨(R u45 Z2395 45),Z5995,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z297,Z3642,(R Z7822 u64 64),Z297⟩,⟨Z1124,Z4495,Z1124,Z1124⟩,⟨Z1838,Z5183,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z6650 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3990,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1250,Z4763,Z1250,Z1250⟩,⟨(R u103 Z2010 103),Z5348,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3195 126),(R (R Z7418 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),Z4170,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z4937,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z5602,Z2230,Z2230⟩⟩,⟨⟨Z187,Z3452,(R Z7617 u64 64),Z187⟩,⟨Z984,Z4334,Z984,Z984⟩,⟨(R Z1733 u42 42),Z5076,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2493 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3718,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1148,Z4535,Z1148,Z1148⟩,⟨Z1856,Z5222,Z1856,Z1856⟩,⟨Z2667,(R (R Z6783 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u106 Z505 106),Z4027,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1315,Z4793,Z1315,Z1315⟩,⟨Z2045,Z5404,Z2045,Z2045⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7026 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7446 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4204,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1506 29),Z4961,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2260,Z5658,Z2260,Z2260⟩⟩,⟨⟨Z249,Z3500,Z7733,Z249⟩,⟨Z1018,Z4384,Z1018,Z1018⟩,⟨(R Z1787 u39 39),Z5104,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z6339 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3800,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1186,Z4602,Z1186,Z1186⟩,⟨(R u45 Z1879 45),Z5252,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2731 u125 125),(R Z6822 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z544,Z4066,Z544,Z544⟩,⟨Z1358,Z4826,Z1358,Z1358⟩,⟨(R u103 Z2066 103),Z5448,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2883,Z7153,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R (R Z7468 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z906,Z4232,Z906,Z906⟩,⟨(R u29 Z1564 29),Z4993,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2299 45),Z5720,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z281,Z3591,Z7771,Z281⟩,⟨(R u29 Z1044 29),Z4432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5133,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6571,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3866,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1234,Z4740,Z1234,Z1234⟩,⟨Z1951,Z5314,Z1951,Z1951⟩,⟨Z2776,Z6863,Z2776,Z2776⟩⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,⟨(R Z1408 u92 92),Z4854,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2121 109),Z5499,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),(R Z7282 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3054 60),(R (R Z7403 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z616 u80 80) u92 92),Z4146,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 Z1430 28),Z4915,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨Z2209,Z5554,Z2209,Z2209⟩⟩,⟨⟨Z165,Z3393,Z7496,Z165⟩,⟨Z959,Z4314,Z959,Z959⟩,⟨(R Z1656 u80 80),Z5059,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2457 u16 16),(R (R Z6041 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z303,Z3651,(R Z7832 u64 64),Z303⟩,⟨Z1133,Z4514,Z1133,Z1133⟩,⟨Z1844,Z5202,Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R Z6707 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,⟨Z1254,Z4771,Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z5359,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z43 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4175,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1489 93),Z4941,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2237 u111 111),Z5611,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z191,Z3460,(R Z7645 u24 24),Z191⟩,⟨Z989,Z4352,Z989,Z989⟩,⟨(R Z1737 u42 42),Z5082,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2505 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3756,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1170 u24 24),Z4539,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1860,Z5230,Z1860,Z1860⟩,⟨(R Z2676 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,⟨(R u28 Z1323 28),Z4801,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2049,Z5420,Z2049,Z2049⟩,⟨Z2871,(R (R Z7069 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R u126 Z3294 126) 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4209,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z4968,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u106 Z2270 106),Z5668,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z259,Z3506,(R Z7740 u64 64),Z259⟩,⟨Z1025,Z4399,Z1025,Z1025⟩,⟨(R u103 Z1796 103),Z5111,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,Z6350,Z2522,Z2522⟩⟩,⟨⟨Z382,Z3818,Z382,Z382⟩,⟨Z1195,Z4608,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5259,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2747,Z6841,Z2747,Z2747⟩⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,⟨(R u28 Z1368 28),Z4832,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2071,Z5455,Z2071,Z2071⟩,⟨Z2887,(R (R Z7188 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z922,Z4238,Z922,Z922⟩,⟨(R u93 Z1581 93),Z5003,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2305 45),Z5743,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z285,Z3614,(R Z7781 u64 64),Z285⟩,⟨(R u93 Z1077 93),Z4451,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5142,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6579,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3915,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,Z4746,Z1238,Z1238⟩,⟨Z1963,Z5322,Z1963,Z1963⟩,⟨Z2783,(R Z6873 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u28 Z573 28),Z4123,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1412,Z4863,Z1412,Z1412⟩,⟨(R u106 Z2166 106),Z5515,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R Z7297 u16 16) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u60 (R u28 Z3061 28) 60),(R (R Z7407 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4151,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z4923,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2214,Z5577,Z2214,Z2214⟩⟩,⟨⟨Z174,Z3412,Z7547,Z174⟩,⟨Z968,Z4322,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5063,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6055 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z314,Z3660,(R Z7841 u64 64),Z314⟩,⟨Z1139,Z4518,Z1139,Z1139⟩,⟨Z1848,Z5209,Z1848,Z1848⟩,⟨Z2628,(R (R Z6749 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z497,Z4008,Z497,Z497⟩,⟨(R u93 Z1286 93),Z4778,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5368,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2840,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z63 65)⟩,⟨Z724,Z4192,Z724,Z724⟩,⟨(R u93 Z1494 93),Z4947,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z5620,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z195 1),Z3467,(R Z7660 u24 24),(R u1 Z195 1)⟩,⟨(R u28 Z997 28),Z4370,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u106 Z1753 106),Z5090,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2509 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3761,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1175,Z4556,Z1175,Z1175⟩,⟨Z1864,Z5237,Z1864,Z1864⟩,⟨(R Z2680 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,⟨Z1343,Z4808,Z1343,Z1343⟩,⟨(R u103 Z2058 103),Z5433,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2875,(R (R Z7074 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z3304 126),(R (R Z7459 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4214,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4975,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2277,Z5693,Z2277,Z2277⟩⟩,⟨⟨Z263,Z3533,Z7748,Z263⟩,⟨Z1034,Z4406,Z1034,Z1034⟩,⟨(R u103 Z1808 103),Z5118,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3828,Z392,Z392⟩,⟨Z1199,Z4696,Z1199,Z1199⟩,⟨Z1937,Z5268,Z1937,Z1937⟩,⟨(R u126 Z2762 126),Z6848,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z556,Z4078,Z556,Z556⟩,⟨Z1375,Z4839,Z1375,Z1375⟩,⟨Z2076,Z5464,Z2076,Z2076⟩,⟨Z2892,(R (R Z7197 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z141,Z3352,(R (R Z7477 u16 16) u80 80),Z141⟩,⟨Z927,Z4258,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),Z5779,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3619,(R Z7796 u64 64),Z289⟩,⟨Z1095,Z4469,Z1095,Z1095⟩,⟨Z1830,Z5151,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6599 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1242,Z4753,Z1242,Z1242⟩,⟨(R Z1972 u110 110),Z5330,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6882 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z580,Z4130,Z580,Z580⟩,⟨(R u28 Z1418 28),Z4872,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u106 Z2177 106),Z5522,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z2990 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3009 60),(R (R Z7342 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z595,Z4136,Z595,Z595⟩,⟨(R u60 (R u28 Z1423 28) 60),Z4905,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5533,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩⟩,⟨⟨Z158,Z3375,(R (R (R Z7482 u16 16) u64 64) u80 80),Z158⟩,⟨Z933,Z4274,Z933,Z933⟩,⟨Z1606,Z5024,Z1606,Z1606⟩,⟨(R u45 Z2338 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z294,Z3637,Z7809,Z294⟩,⟨(R Z1118 u24 24),Z4479,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1835,Z5161,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6639,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z470,Z3984,Z470,Z470⟩,⟨Z1247,Z4758,Z1247,Z1247⟩,⟨(R u103 Z2006 103),Z5341,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2819 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u60 Z3073 60) u64 64),(R (R Z7414 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z671,Z4166,Z671,Z671⟩,⟨(R u29 Z1476 29),Z4931,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2224,Z5594,Z2224,Z2224⟩⟩,⟨⟨Z184,Z3427,(R Z7572 u24 24),Z184⟩,⟨Z979,Z4330,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5073,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z6146,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z329,Z3690,Z329,Z329⟩,⟨Z1145,Z4531,Z1145,Z1145⟩,⟨Z1853,Z5216,Z1853,Z1853⟩,⟨(R u60 Z2648 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z502,Z4015,Z502,Z502⟩,⟨Z1307,Z4787,Z1307,Z1307⟩,⟨Z2042,Z5384,Z2042,Z2042⟩,⟨(R Z2861 u64 64),Z7017,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4200,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z4955,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2251,Z5653,Z2251,Z2251⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R Z7669 u24 24),(R u65 Z232 65)⟩,⟨Z1005,Z4379,Z1005,Z1005⟩,⟨Z1765,Z5098,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1182,Z4576,Z1182,Z1182⟩,⟨Z1869,Z5247,Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,⟨(R Z1355 u92 92),Z4816,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u103 Z2063 103),Z5443,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2880,(R (R Z7080 u16 16) u80 80),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R (R Z7464 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z900,Z4220,Z900,Z900⟩,⟨(R u29 Z1554 29),Z4986,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z5712,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z275,Z3542,(R Z7762 u64 64),Z275⟩,⟨(R Z1040 u92 92),Z4426,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1819,Z5128,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6563,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z402,Z3854,Z402,Z402⟩,⟨Z1231,Z4737,Z1231,Z1231⟩,⟨Z1947,Z5281,Z1947,Z1947⟩,⟨Z2773,Z6856,Z2773,Z2773⟩⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,⟨Z1404,Z4849,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5476,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2928 113),Z7267,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3043 127),(R (R Z7398 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4142,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u28 Z1427 28),Z4909,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2197,Z5545,Z2197,Z2197⟩⟩,⟨⟨Z162,Z3385,(R (R Z7486 u16 16) u80 80),Z162⟩,⟨Z953,Z4296,Z953,Z953⟩,⟨(R (R Z1653 u80 80) u92 92),Z5047,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩⟩,⟨⟨Z298,Z3644,Z7823,Z298⟩,⟨Z1125,Z4496,Z1125,Z1125⟩,⟨Z1839,Z5195,Z1839,Z1839⟩,⟨(R u113 Z2605 113),(R Z6651 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z3994,Z486,Z486⟩,⟨Z1251,Z4764,Z1251,Z1251⟩,⟨(R u103 Z2013 103),Z5352,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z6938 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3197 126),(R (R Z7419 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),Z4171,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z4938,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z5603,Z2231,Z2231⟩⟩,⟨⟨Z188,Z3455,Z7618,Z188⟩,⟨Z985,Z4346,Z985,Z985⟩,⟨(R Z1734 u42 42),Z5077,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2494 49),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨Z1160,Z4536,Z1160,Z1160⟩,⟨Z1857,Z5223,Z1857,Z1857⟩,⟨Z2670,(R (R Z6784 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,⟨Z1316,Z4794,Z1316,Z1316⟩,⟨Z2046,Z5408,Z2046,Z2046⟩,⟨Z2867,(R (R Z7038 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z87,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7447 u16 16) u80 80),Z87⟩,⟨(R Z776 u111 111),Z4206,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1508 29),Z4962,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2261 60),Z5659,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z251,Z3501,Z7734,Z251⟩,⟨Z1019,Z4386,Z1019,Z1019⟩,⟨(R Z1788 u39 39),Z5106,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3801,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1187,Z4604,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5253,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z6823 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z545,Z4068,Z545,Z545⟩,⟨(R Z1359 u92 92),Z4827,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2068,Z5449,Z2068,Z2068⟩,⟨Z2884,(R Z7157 u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,(R (R Z7469 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z907,Z4234,Z907,Z907⟩,⟨(R u29 Z1565 29),Z4997,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2300 45),Z5721,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z282,Z3594,(R Z7775 u64 64),Z282⟩,⟨(R u29 Z1057 29),Z4446,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5134,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1235,Z4741,Z1235,Z1235⟩,⟨Z1956,Z5315,Z1956,Z1956⟩,⟨(R u126 Z2777 126),Z6864,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨(R Z1409 u92 92),Z4855,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2122 109),Z5509,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7293 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3055 60),(R (R Z7404 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z617 u80 80) u92 92),Z4147,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z4916,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨Z2210,Z5555,Z2210,Z2210⟩⟩,⟨⟨Z166,Z3395,(R Z7500 u64 64),Z166⟩,⟨Z960,Z4317,Z960,Z960⟩,⟨(R (R Z1657 u80 80) u92 92),Z5060,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6042 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z305,Z3652,Z7833,Z305⟩,⟨Z1134,Z4515,Z1134,Z1134⟩,⟨Z1845,Z5203,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4005,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1255 29),Z4772,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z5363,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z2831 127),(R (R Z6942 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R Z3206 u125 125) 126),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z44 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4176,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1490 93),Z4942,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2238 u111 111),Z5612,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z192,Z3462,(R Z7646 u24 24),Z192⟩,⟨(R u28 Z991 28),Z4354,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u106 Z1749 106),Z5083,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2506 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3758,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1171 u24 24),Z4540,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1861,Z5231,Z1861,Z1861⟩,⟨Z2677,(R (R Z6788 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,⟨Z1327,Z4802,Z1327,Z1327⟩,⟨Z2050,Z5425,Z2050,Z2050⟩,⟨Z2872,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3298 127),(R (R Z7453 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4210,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4970,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u106 Z2272 106),Z5674,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z260,Z3527,Z7741,Z260⟩,⟨Z1027,Z4400,Z1027,Z1027⟩,⟨(R u103 Z1797 103),Z5115,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z3820,Z385,Z385⟩,⟨Z1196,Z4675,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5262,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6842,Z2750,Z2750⟩⟩,⟨⟨Z550,Z4074,Z550,Z550⟩,⟨(R u28 Z1369 28),Z4833,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2072,Z5458,Z2072,Z2072⟩,⟨Z2889,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,(R (R Z7474 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z923,Z4239,Z923,Z923⟩,⟨(R u93 Z1582 93),Z5006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),Z5755,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z286,Z3615,Z7782,Z286⟩,⟨(R u93 Z1082 93),Z4452,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5143,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6587,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3974,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1239,Z4747,Z1239,Z1239⟩,⟨Z1966,Z5327,Z1966,Z1966⟩,⟨Z2787,Z6874,Z2787,Z2787⟩⟩,⟨⟨Z574,Z4124,Z574,Z574⟩,⟨(R u28 Z1414 28),Z4864,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u106 Z2170 106),Z5516,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u126 (R u106 Z2978 106) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z3066 60),(R (R Z7409 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4152,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z4924,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z5587,Z2217,Z2217⟩⟩,⟨⟨Z175,Z3415,(R Z7551 u64 64),Z175⟩,⟨Z969,Z4323,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6062,Z2478,Z2478⟩⟩,⟨⟨Z317,Z3672,(R Z7842 u64 64),Z317⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨Z1849,Z5210,Z1849,Z1849⟩,⟨(R u60 Z2633 60),Z6759,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4010,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1287 93),Z4779,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5369,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2841,(R Z6975 u24 24),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3242 127),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z4194,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),Z4948,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2247,Z5621,Z2247,Z2247⟩⟩,⟨⟨(R u1 Z200 1),Z3488,(R Z7661 u24 24),(R u1 Z200 1)⟩,⟨(R u28 Z998 28),Z4374,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1754,Z5091,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,Z3762,Z347,Z347⟩,⟨Z1177,Z4567,Z1177,Z1177⟩,⟨Z1865,Z5238,Z1865,Z1865⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,⟨Z1351,Z4809,Z1351,Z1351⟩,⟨(R u103 Z2059 103),Z5434,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2876,(R (R Z7075 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z3305 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z4979,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u106 Z2279 106),Z5694,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z264,Z3534,Z7749,Z264⟩,⟨(R Z1036 u92 92),Z4407,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u103 Z1809 103),Z5121,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z6543,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨Z1200,Z4733,Z1200,Z1200⟩,⟨Z1940,Z5271,Z1940,Z1940⟩,⟨Z2764,Z6849,Z2764,Z2764⟩⟩,⟨⟨Z557,Z4079,Z557,Z557⟩,⟨Z1380,Z4840,Z1380,Z1380⟩,⟨Z2082,Z5467,Z2082,Z2082⟩,⟨Z2893,(R (R Z7200 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z146,Z3353,(R (R (R Z7478 u16 16) u64 64) u80 80),Z146⟩,⟨Z928,Z4260,Z928,Z928⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5015,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2326 109),Z5802,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3620,Z7797,Z290⟩,⟨Z1101,Z4470,Z1101,Z1101⟩,⟨Z1831,Z5152,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6603,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,⟨Z1243,Z4754,Z1243,Z1243⟩,⟨(R Z1974 u110 110),Z5331,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z6886 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u28 Z581 28),Z4131,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u28 Z1419 28),Z4889,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u106 Z2178 106),Z5523,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u126 (R u106 Z2991 106) 126),(R (R Z7302 u16 16) u80 80),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37101 ok37101)
