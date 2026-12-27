import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297789153296) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 105563719991326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 8707754990291166740488) (lf 117111478853765) (lf 117111478853765)) (lf 62129453998121)) (node (node (lf 110510650499207) (lf 1080963977066709046) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137682572) (lf 9076843000750429503508) (lf 129757137682572) (lf 129757137682572)) (lf 16443662547)) (node (node (lf 783713206178758790) (lf 86871082516496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1008905281033994292) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 8707610890496253411364) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 118208171532423) (lf 7822203199355556839452) (lf 118208171532423) (lf 118208171532423)) (node (lf 104466222563498) (lf 1135023662786642004) (lf 104466222563498) (lf 104466222563498)) (node (lf 6376054815) (lf 9076770970644182138950) (lf 6376054815) (lf 6376054815)) (lf 3473729))) (node (node (node (lf 1335443) (lf 1080971123422527516) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 131951999451166) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 101164465455116) (lf 1646665) (lf 1646665)) (lf 1071986469458493610)) (node (node (lf 11476770955) (lf 13422362659) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 138550008840236) (lf 61026049810471) (lf 61026049810471)) (node (lf 925713) (lf 9076843001849941131286) (lf 925713) (lf 925713)) (lf 139104664330421)) (node (node (lf 10134659219) (lf 8264952072126085890064) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 954863185017077814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 127554489745446) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 972878684649324680) (lf 8265006121918684200988) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058221) (lf 8707493781512778776584) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 3211609))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 7896107275837910876200) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 107761669537806) (lf 57729259970569) (lf 57729259970569)) (lf 16980484325)) (node (node (lf 10537246859) (lf 1135024762163740739) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 7896107279136445759534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 1769560) (lf 48933972254741) (lf 48933972254741)) (lf 135805995245751)) (node (node (lf 117110136283283) (lf 9298113855443775946768) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 8855392024062220468288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154291384394) (lf 134153572876356) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3490079)) (node (node (lf 1288081174635470870) (lf 1008892086894460956) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341871) (lf 129751499767816) (lf 8523341871) (lf 8523341871)) (lf 7047258181) (lf 3342691))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 11275321384) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296258696) (lf 8781695092272004923406) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080995317913796782)) (node (node (lf 3154255887) (lf 138549404876924) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 1080959576537169966) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 134153572876356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720444884563509310)) (node (node (lf 47832447049751) (lf 711654511487467548) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 8560172056890246201400) (lf 1843421) (lf 1843421)) (lf 3506479)) (node (node (lf 1400995) (lf 774706005782396958) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 118756383326216) (lf 12953575609) (lf 12953575609)) (lf 7986815079) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8855337962174994251806) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 8707836055084459556872) (lf 5839069255) (lf 5839069255)) (lf 132506789404841)) (node (node (lf 92918464454789) (lf 100066497904694) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865973856059404) (lf 900814491930394668) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 909387) (lf 127553416003606) (lf 909387) (lf 909387)) (lf 1108019665060905138)) (node (node (lf 1140973577) (lf 8264898028930557345808) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 12080627764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 118758262374436) (lf 135804653068487) (lf 135804653068487)) (lf 3391749)) (node (node (lf 12416376981) (lf 9297942725255005323292) (lf 12416376981) (lf 12416376981)) (node (lf 4362575901) (lf 9298239994716249522262) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 9076897071433748742214) (lf 15101321431) (lf 15101321431)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7822194198753371848744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 129751768203276) (lf 40136939708425) (lf 40136939708425)) (lf 68726792429613)) (node (node (lf 909820592747806859) (lf 1135017070347386952) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328842320922066958) (lf 7822239238048180518958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704933395) (lf 108862657576996) (lf 5704933395) (lf 5704933395)) (lf 1135041812513849524)) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 963870384271835190) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 8707908129171172032550) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 1279055281468375052) (lf 864776898818342940) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091053) (lf 8781289765007005958152) (lf 16980091053) (lf 16980091053)) (lf 1876131) (lf 3440987))) (node (node (node (lf 11074183301) (lf 1135014319085289502) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 8855392010868080934952) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 90169483231246) (lf 119310502125765) (lf 119310502125765)) (lf 1957999)) (node (node (lf 9731940485) (lf 15033983072) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 7896161322331974303790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 1998964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928128694)) (node (node (lf 12147925125) (lf 131951059927056) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 117660629778496) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 135253218738246) (lf 1827027) (lf 1827027)) (lf 3309861)) (node (node (lf 104464276177038) (lf 138548935098396) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 6789140484234552836104) (lf 12953575583) (lf 12953575583)) (lf 7852564517) (lf 3285391))) (node (node (node (lf 11208417415) (lf 11678277678) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 98967589650476) (lf 3154485291) (lf 3154485291)) (node (lf 614411) (lf 108861583835156) (lf 614411) (lf 614411)) (lf 1974385)) (node (node (lf 87420906365067) (lf 6715317483540607893520) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 130855172161606) (lf 48934106488855) (lf 48934106488855)) (lf 16980517057)) (node (node (lf 12282159251) (lf 92369446043676) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 138551887888456) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 8781695115361749106744) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 29140078338053) (lf 783713205037154334) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (lf 6912794663) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 734173611149213724) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 8855392005370522796062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8781713103371979554824) (lf 127008023060679) (lf 127008023060679)) (lf 132506789159081)) (node (node (lf 110512261111941) (lf 963875879145463872) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 954857687458938924) (lf 130304812884133) (lf 130304812884133)) (node (lf 909327) (lf 101165136543766) (lf 909327) (lf 909327)) (lf 68727329169461)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8560118002699601379364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 14564139159) (lf 7084369465202851627036) (lf 14564139159) (lf 14564139159)) (node (lf 8389107765) (lf 131956428636256) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 9076897093423981297774) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 7084360464600666636328) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 81373390077966) (lf 57730333745223) (lf 57730333745223)) (lf 16980484331)) (node (node (lf 24740152582149) (lf 14228414548) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218744414351) (lf 9297978763947629002798) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 1359910) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 46731190509573) (lf 7822284257551779889168) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 108863999754296) (lf 15101272279) (lf 15101272279)) (lf 3391773)) (node (node (lf 103364630315148) (lf 116558702215196) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592311) (lf 90169080578056) (lf 4362592311) (lf 4362592311)) (lf 1892515) (lf 3375457))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 101164599672846) (lf 119310502125705) (lf 119310502125705)) (lf 8523735147)) (node (node (lf 95118293049477) (lf 1135039060579942512) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 954858786970566702) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 127555697705016) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 117108525670533) (lf 6346391615862070296604) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405158271937314856) (lf 1008911878103760960) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810525) (lf 130857453863016) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 999903581552427150) (lf 8264898036627138740254) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864796144030826654) (lf 91268592222216) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638241477) (lf 3342711))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 7822239236948668891180) (lf 11611234443) (lf 11611234443)) (node (lf 13624713357) (lf 134150351650836) (lf 13624713357) (lf 13624713357)) (lf 132507192107241)) (node (node (lf 96217938927759) (lf 702640715162943504) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 9298023803242437673012) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 130856380121176) (lf 65426780905495) (lf 65426780905495)) (lf 16913400000)) (node (node (lf 14429708439) (lf 7895981168451274506268) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 963886876946251860) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 9076689904751377694788) (lf 16980353181) (lf 16980353181)) (lf 3211577)) (node (node (lf 99517413531813) (lf 98966650126366) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 9076626821371245559816) (lf 1630403) (lf 1630403)) (lf 15638257831) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 900827138327379996) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 9298122870339612098590) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 7231790286609372577804) (lf 963880284776317062) (lf 963880284776317062)) (lf 1080992019110232232)) (node (node (lf 13490266249) (lf 13087801408) (lf 13490266249) (lf 13490266249)) (node (lf 1062944631225090188) (lf 963864886713696300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 925769) (lf 134150485868566) (lf 925769) (lf 925769)) (lf 139104664576181)) (node (node (lf 9731948680) (lf 95667175669776) (lf 9731948680) (lf 9731948680)) (node (lf 65424767508503) (lf 7896161326730020814902) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 9003056033251550101540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 14564139145) (lf 9297978754052024352796) (lf 14564139145) (lf 14564139145)) (node (lf 12953559221) (lf 16107159664) (lf 12953559221) (lf 12953559221)) (lf 942181) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 954849988058832926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 57728185999399) (lf 100066832859176) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028805) (lf 90169483231246) (lf 7047028805) (lf 7047028805)) (lf 132507057823917)) (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 8265006131814288850990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 134151559610406) (lf 1744981) (lf 1744981)) (lf 69826975162423)) (node (node (lf 12147925139) (lf 8265042144118633463824) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 8855337980866691924032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 108864805060676) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 990895282651824268) (lf 9298122869240100470812) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 107761266884616) (lf 4228309039) (lf 4228309039)) (lf 1990851) (lf 3539297))) (node (node (node (lf 4765048839) (lf 11543273516) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 130851414065166) (lf 128106595131529) (lf 128106595131529)) (lf 132507192090799)) (node (node (lf 6346382602072256233604) (lf 16913031292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 963865986225324078) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 118760409858116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 12885934144) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 134156257230956) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 352291) (lf 7084324430306089467934) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9002758780282980319240) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 98966986276916) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633859947400709554314) (lf 819749698637578284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611341) (lf 127553281785876) (lf 15906611341) (lf 15906611341)) (lf 132507124990184)) (node (node (lf 711647915559436422) (lf 7084261372214724771856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859493557) (lf 8265096207105371308084) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 135255768875116) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 100615985488019) (lf 9297933718055750565916) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 131955623329876) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 8707908145663846449220) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 125906229469349) (lf 100066161770526) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953868501719538221060) (lf 9002893888271801679880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16577781959) (lf 711647910458277904))))) (node (node (node (node (node (lf 548871) (lf 900799095143686160) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 864777998329970718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369674949) (lf 9002902895471056437256) (lf 15369674949) (lf 15369674949)) (lf 13282160193960349040712)) (node (node (lf 11342520455) (lf 12215148598) (lf 11342520455) (lf 11342520455)) (node (lf 11068316684945203691532) (lf 9298023798844391161900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970471896088716) (lf 90170020102166) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16443662515)) (node (node (lf 1187857) (lf 711647914417700880) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 8781397866791225835556) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 118209782210711) (lf 7895990175650529263644) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 8855446079352376918102) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 8707908146763358076998) (lf 1040479) (lf 1040479)) (lf 3506497))) (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 138549069316126) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528773) (lf 107761535320076) (lf 4899528773) (lf 4899528773)) (lf 1941613)) (node (node (lf 13624254603) (lf 13422362691) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 11543756844) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583899665) (lf 91270471270436) (lf 7583899665) (lf 7583899665)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 98965710602256) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8855401025763917086774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 134151559610406) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 118759605059720) (lf 8855301932278463594524) (lf 118759605059720) (lf 118759605059720)) (node (lf 12685058205) (lf 78074452492296) (lf 12685058205) (lf 12685058205)) (lf 1925349) (lf 3277145))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 8265042157312772997160) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047159881) (lf 108861181181966) (lf 7047159881) (lf 7047159881)) (lf 15906676909)) (node (node (lf 11610988683) (lf 15033172003) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 8855337970971087274030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1900648) (lf 64327403610133) (lf 64327403610133)) (lf 135805189939383)) (node (node (lf 10537312389) (lf 954842294296150032) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 118760544075846) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 1288081174635470862) (lf 131951865233436) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341855) (lf 130851011411976) (lf 8523341855) (lf 8523341855)) (lf 7047258149) (lf 3178857))) (node (node (node (lf 10134610055) (lf 864786790463569966) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 95669054717996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296242312) (lf 9076870019049658892302) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 131957436268718)) (node (node (lf 25840603750411) (lf 138551552360572) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 118760544075846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884026638398)) (node (node (lf 47832446984199) (lf 7084306414808068325404) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416622761) (lf 1008916276150272072) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 8781532985775163473976) (lf 16980386013) (lf 16980386013)) (lf 3277107)) (node (node (lf 1466531) (lf 7084333437505344225310) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 127552476479496) (lf 12953559225) (lf 12953559225)) (lf 7986864231) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 109961766567966) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912925767) (lf 8707908112678497615880) (lf 6912925767) (lf 6912925767)) (lf 128108608430249)) (node (node (lf 110510650499205) (lf 900825483422752832) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532865973856010252) (lf 7896161321232462676012) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 614415) (lf 134150485868566) (lf 614415) (lf 614415)) (lf 2007157)) (node (node (lf 1140957193) (lf 92368640737296) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 7822284278442500816950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 127554355527716) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 14563860629) (lf 783712105525526556) (lf 14563860629) (lf 14563860629)) (node (lf 8389140541) (lf 1080981566769725526) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 8707908156658962727000) (lf 15101321375) (lf 15101321375)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 89620667678748) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 94569274638376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 90169349013516) (lf 5973286983) (lf 5973286983)) (lf 13429734148749317144620)) (node (node (lf 1155085) (lf 109964250038344) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 7896026214343152943150) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 118758262374436) (lf 14430150867) (lf 14430150867)) (lf 1103514964915290292)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 8855446061760190873654) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441764553) (lf 9003056034351061729318) (lf 119311441764553) (lf 119311441764553)) (lf 3277079)) (node (node (lf 1279072875734867988) (lf 109961632350236) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 16980091037) (lf 82472499068936) (lf 16980091037) (lf 16980091037)) (lf 1925351) (lf 3490139))) (node (node (node (lf 13221666949) (lf 89620801896478) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 8781388847497343172622) (lf 128106595147973) (lf 128106595147973)) (lf 8523751535)) (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 8265096203806836424750) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 2015350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1112522164304265398)) (node (node (lf 14295408773) (lf 138548129792016) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558569) (lf 9298122889031309770816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 127557845188696) (lf 1827019) (lf 1827019)) (lf 3326245)) (node (node (lf 122056462221454) (lf 10470015004) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 8560027915313891016712) (lf 12819292335) (lf 12819292335)) (lf 6778560549) (lf 3482023))) (node (node (node (lf 13355901063) (lf 13087653934) (lf 13355901063) (lf 13355901063)) (node (lf 3020251147) (lf 9297969755648862617644) (lf 3020251147) (lf 3020251147)) (node (lf 1925323) (lf 118757188632596) (lf 1925323) (lf 1925323)) (lf 7584211053)) (node (node (lf 96216999387275) (lf 7084252365015470014480) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 8265006135112823734324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 134153707094086) (lf 65426915254295) (lf 65426915254295)) (lf 16980385985)) (node (node (lf 14429642899) (lf 6715389547731715719196) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 13422805064) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 8781713129760258621496) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 55528894341157) (lf 7379508364282998194206) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 7231952413996934955016) (lf 614467) (lf 614467)) (lf 16040927463) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 9003074032256896827400) (lf 118210990497927) (lf 118210990497927)) (lf 1080992019110461640)) (node (node (lf 11342585993) (lf 1080969474624847936) (lf 11342585993) (lf 11342585993)) (node (lf 130303739076749) (lf 8855401020266358947884) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 107762206408726) (lf 7449698375) (lf 7449698375)) (lf 13724936101522781667380)) (node (node (lf 79724123619464) (lf 9297933711458680799248) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 864791192469504054) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 9076626836764408348708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 12416360585) (lf 7822239228152575868956) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 138553498501216) (lf 4094009373) (lf 4094009373)) (lf 15101321433) (lf 3375445))) (node (node (node (lf 2483200005) (lf 864780749256523806) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8264952085320225423400) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 8781316789903305113614) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061)) (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 819750798149206062) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 69826975260759)) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 9298239977124063477814) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 118759604551736) (lf 14564384969) (lf 14564384969)) (lf 3440925)) (node (node (lf 120956816359564) (lf 9298113862040845713436) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362592303) (lf 91268592222216) (lf 4362592303) (lf 4362592303)) (lf 1990891) (lf 3408225))) (node (node (node (lf 4764803079) (lf 92369916510248) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 963862687690440744) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 108861181181966) (lf 128106595147913) (lf 128106595147913)) (lf 69826438324271)) (node (node (lf 10537246853) (lf 131952335110256) (lf 10537246853) (lf 10537246853)) (node (lf 16308953267) (lf 8855401021365870575662) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 129754720993336) (lf 134704738771093) (lf 134704738771093)) (lf 1711436585663037500)) (node (node (lf 117110136348821) (lf 6715326497336932417564) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 134155988795496) (lf 6510321749) (lf 6510321749)) (lf 3408169)) (node (node (lf 1335331) (lf 8855193846986918133790) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 6789149491433807593480) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772000427) (lf 7896026213243641315372) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 90169885884436) (lf 15906611397) (lf 15906611397)) (lf 16175194349)) (node (node (lf 96217938911371) (lf 6198817656675055681552) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 864790092957876276) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 134154915053656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16913268928)) (node (node (lf 12282159239) (lf 8264916049926136627228) (lf 12282159239) (lf 12282159239)) (node (lf 1414164371881738282) (lf 8855446078252865290324) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826911) (lf 8560262135479863541828) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 95119098552453) (lf 9297969747952281223198) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7969876220142187741192) (lf 1663171) (lf 1663171)) (lf 16577847527) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 954848888547205148) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 963857190132301854) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 90169349013516) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1080992018976014504)) (node (node (lf 7379454313395251101828) (lf 105564056043584) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 8855446056262632734764) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 598033) (lf 135249997512726) (lf 598033) (lf 598033)) (lf 134706483601589)) (node (node (lf 9731932296) (lf 783705508455759888) (lf 9731932296) (lf 9731932296)) (node (lf 30239992635415) (lf 8855392018564662329398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 101166210285606) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 101165137297544) (lf 819740902544556060) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559213) (lf 1135039055949430896) (lf 12953559213) (lf 12953559213)) (lf 843843) (lf 3408215))) (node (node (node (lf 9463472261) (lf 963857187447791646) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 7822284270745919422504) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899512329) (lf 91268994875406) (lf 4899512329) (lf 4899512329)) (lf 16980517101)) (node (node (lf 95117487743115) (lf 14362632278) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 8855301942174068244526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 1507384) (lf 48933972369477) (lf 48933972369477)) (lf 69826975031351)) (node (node (lf 14295408787) (lf 8855337954478412857360) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 118760409858116) (lf 15101272265) (lf 15101272265)) (lf 3408159)) (node (node (lf 1302559) (lf 963856090620674076) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 108860778528776) (lf 4228309023) (lf 4228309023)) (lf 1990819) (lf 3228003))) (node (node (node (lf 9597689991) (lf 94568939765804) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 9298239969427482083368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874296258756) (lf 134149948997646) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507192058031)) (node (node (lf 1171471) (lf 1335422) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 123156980039726) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 127556503011396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549869)) (node (node (lf 30238650327059) (lf 7895918118056491204636) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 1135012667670364224) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 135255903092846) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 101164197019656) (lf 175926223028284) (lf 175926223028284)) (lf 16443547845) (lf 3391869))) (node (node (node (lf 9740205152083120300036) (lf 864791188308672547) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 129757137682628) (lf 134150351650836) (lf 129757137682628) (lf 129757137682628)) (lf 1990771)) (node (node (lf 783705509597364358) (lf 7379409277394614468624) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 91270471270436) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 118208171532435) (lf 774704906270769180) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 1080980467258097748) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 9076843027138708570180) (lf 6510338079) (lf 6510338079)) (lf 3375425)) (node (node (lf 99517413499013) (lf 819742002056183838) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9076680864566774104072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 756683906732064784))))) (node (node (node (node (node (lf 548883) (lf 963849490866397200) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 7822320294045380313118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295801989) (lf 9076689871766028861448) (lf 14295801989) (lf 14295801989)) (lf 13282160193960349040680)) (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (node (lf 11068532865973856059428) (lf 864785694911365164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 129757137633420) (lf 1228822) (lf 129757137633420) (lf 129757137633420)) (lf 16577880243)) (node (node (lf 9346855575561) (lf 6420223621556246741008) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 1080962875072053300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 9002758795676143108132) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 8855220867485170778140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 8781695123058330501190) (lf 778271) (lf 778271)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 10604232734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 108861046964236) (lf 48933166964805) (lf 48933166964805)) (lf 68727060930667)) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1135001672554086444) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7584096273) (lf 1343524) (lf 7584096273) (lf 7584096273)) (lf 1135041812513980628)) (node (node (lf 14161207443) (lf 9297969740255699828752) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 135251071254566) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3293461)) (node (node (lf 118759605043336) (lf 105563585773596) (lf 118759605043336) (lf 118759605043336)) (node (lf 16980091061) (lf 78074452492296) (lf 16980091061) (lf 16980091061)) (lf 1990885) (lf 3359067))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 109962437656616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5973286921) (lf 118756785979406) (lf 5973286921) (lf 5973286921)) (lf 16980484269)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1933420) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259798)) (node (node (lf 12147990677) (lf 117657408552976) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 954868682575216704) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 127556637229126) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 10551960982613777367054) (lf 9298239962830412316700) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 6125057697579801018376) (lf 12953575607) (lf 12953575607)) (lf 7852630117) (lf 3211625))) (node (node (node (lf 11208351879) (lf 1008901980485435427) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 7084360466799689891884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 1212436) (lf 1663051) (lf 1663051)) (lf 131957436235950)) (node (node (lf 2080497675) (lf 6346382602065745772560) (lf 2080497675) (lf 2080497675)) (node (lf 93089501971846011145191444) (lf 11677974574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 127556637229126) (lf 1761367) (lf 1761367)) (lf 14093884494345342271550)) (node (node (lf 10256777044238822162438) (lf 7379454319987958022172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526441) (lf 131954818023496) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 8560181064089500958776) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 1351717) (lf 8264925058224903012382) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 130851011411976) (lf 106115624304824) (lf 106115624304824)) (lf 7986798663) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1134986279256612880) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 9298059819944828796958) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839052807) (lf 9003056017858387312648) (lf 5839052807) (lf 5839052807)) (lf 132506789388457)) (node (node (lf 11342520453) (lf 954868679756505152) (lf 11342520453) (lf 11342520453)) (node (lf 95119232770189) (lf 8855392013067104190508) (lf 95119232770189) (lf 95119232770189)) (node (lf 909383) (lf 135249997512726) (lf 909383) (lf 909383)) (lf 68727329415253)) (node (node (lf 1224988445433233416) (lf 756683910691487760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 130852890460196) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 12416376969) (lf 8264952078723155656732) (lf 12416376969) (lf 12416376969)) (node (lf 4094074925) (lf 138552827412566) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 8781695132953935151192) (lf 14967038111) (lf 14967038111)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 85770363232284) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8264925063722461151272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 134149814779916) (lf 7047028807) (lf 7047028807)) (lf 16175177963)) (node (node (lf 15944059559947) (lf 963886874261880899) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 8264961095818015064110) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309199059) (lf 127554355527716) (lf 16309199059) (lf 16309199059)) (lf 9298262528114529304756)) (node (node (lf 46731190509587) (lf 819734305474789392) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 9076870032243798425638) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 1279072875734867980) (lf 8265096193911231774748) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 9298023808193998979228) (lf 8559964864919107715080) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1990887) (lf 3539291))) (node (node (node (lf 13221798021) (lf 1080956280485314600) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 9298113868637915480104) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574767)) (node (node (lf 10537279629) (lf 16107044931) (lf 10537279629) (lf 10537279629)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 107764488110136) (lf 134704470319301) (lf 134704470319301)) (lf 135805122822326)) (node (node (lf 14295670933) (lf 9664708624) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 963875881829974080) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 135254426697816) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 122058542669974) (lf 1134992876461064220) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 8707601867903835865096) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 3309941))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 7181017131) (lf 810742499382820908) (lf 7181017131) (lf 7181017131)) (node (lf 1663115) (lf 127553281785876) (lf 1663115) (lf 1663115)) (lf 7584211049)) (node (node (lf 87420906365063) (lf 85771570872336) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 8855301945472603127860) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 135253218738246) (lf 47834326425623) (lf 47834326425623)) (lf 16175079617)) (node (node (lf 10671546503) (lf 7084324429206577840156) (lf 10671546503) (lf 10671546503)) (node (lf 499755) (lf 8855401042256591503444) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 8707755023276515573828) (lf 2072797) (lf 2072797)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 8264952079822667284510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 7305739390291907379208) (lf 680003) (lf 680003)) (lf 16577798375) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 9298113863140357341214) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 78074720927756) (lf 127008023044231) (lf 127008023044231)) (lf 1080992019110461608)) (node (node (lf 13490069641) (lf 12886237248) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 117659287601196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449698319) (lf 108861718052886) (lf 7449698319) (lf 7449698319)) (lf 13724936101521842143284)) (node (node (lf 79724123619464) (lf 7084333429808762830864) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 8265042165009354391606) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9002983975657512042532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 14563844233) (lf 8264961085922410414108) (lf 14563844233) (lf 14563844233)) (node (lf 8389107757) (lf 15033417824) (lf 8389107757) (lf 8389107757)) (lf 15101305049) (lf 3391829))) (node (node (node (lf 4630683653) (lf 864777994370547742) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 98967321215016) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 82472901722126) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091621)) (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 7822284274044454305838) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 127554489745446) (lf 16309182611) (lf 16309182611)) (lf 69826975260727)) (node (node (lf 10182981059645083369476) (lf 9298023783451228373008) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 138550679928886) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 127555697705016) (lf 123709622493385) (lf 123709622493385)) (lf 3490077)) (node (node (lf 120958896808084) (lf 954848891365916700) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592287) (lf 1114120) (lf 4362592287) (lf 4362592287)) (lf 1925315) (lf 3490145))) (node (node (node (lf 1543626759) (lf 11543085091) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160357) (lf 123156577386536) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 118756785979406) (lf 128107668906181) (lf 128107668906181)) (lf 8523735143)) (node (node (lf 11610988677) (lf 16912769148) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 117659421818926) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 134152767569976) (lf 134705007206597) (lf 134705007206597)) (lf 1711436585662906428)) (node (node (lf 117110136283269) (lf 7084261378811794538524) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 1080969472141819968) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 135255500439656) (lf 8389402717) (lf 8389402717)) (lf 3391789)) (node (node (lf 303139) (lf 92369580261406) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8560036922513145774088) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443613413) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 12080144436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 91269397528596) (lf 14832672909) (lf 14832672909)) (lf 16175194345)) (node (node (lf 96217938911367) (lf 6346391609265000529936) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 8265042163909842763828) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 129757942218856) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16107962560)) (node (node (lf 14429642887) (lf 8855211860285916020764) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8781623064364780814404) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 125905692598437) (lf 810734802801426462) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 8560172030501967134728) (lf 1728707) (lf 1728707)) (lf 16040911047) (lf 1335363)))) (node (node (node (node (lf 1335435) (lf 954870333855924252) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 91268860657676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939)) (node (node (lf 1006739467) (lf 963880277192015939) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 925793) (lf 8560181045397803286550) (lf 925793) (lf 925793)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 6715425569931664982032) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 116560447045686) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 107763280150566) (lf 53332287348821) (lf 53332287348821)) (lf 3408145)) (node (node (lf 118757323341960) (lf 7822284264148849655836) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559197) (lf 16912466044) (lf 12953559197) (lf 12953559197)) (lf 942147) (lf 3424599))) (node (node (node (lf 10000343173) (lf 1080953531370700830) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 8265006128515753967656) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 1163278) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091565)) (node (node (lf 9731940491) (lf 14362001475) (lf 9731940491) (lf 9731940491)) (node (lf 1071952929991475342) (lf 105564793733166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369429) (lf 1605700) (lf 48933972369429) (lf 48933972369429)) (lf 65427854778423)) (node (node (lf 99516339626131) (lf 109960827043856) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 900825487046672448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 127556503011396) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3440927)) (node (node (lf 1288063580368977934) (lf 8855446047466539712540) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341879) (lf 118756383326216) (lf 8523341879) (lf 8523341879)) (lf 8929278100447367282850) (lf 3260771))) (node (node (node (lf 10134560903) (lf 810743601377476654) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 1080956278002286632) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 972888033719779464) (lf 135249460641806) (lf 972888033719779464) (lf 972888033719779464)) (lf 131957436268774)) (node (node (lf 25840603766799) (lf 1032259) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 1008901982499110958) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 129755526299716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 86871887822876) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639145) (lf 116561655005256) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 135256305746036) (lf 8389369885) (lf 8389369885)) (lf 3408175)) (node (node (lf 1351843) (lf 8855211861385427648542) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 107761266884616) (lf 175926223028280) (lf 175926223028280)) (lf 16443547813) (lf 3416479))) (node (node (node (lf 9731907719) (lf 864791194952532022) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 8265006130714777223212) (lf 59926403964965) (lf 59926403964965)) (node (lf 120959836651660) (lf 9076689878363098628116) (lf 120959836651660) (lf 120959836651660)) (lf 7986913395)) (node (node (lf 783713206245908618) (lf 7822131135164449013776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 6789149506826970382372) (lf 122610110881991) (lf 122610110881991)) (lf 3219847)) (node (node (lf 118209782145171) (lf 6715398554930970476572) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 8560262136579375169606) (lf 778327) (lf 778327)) (lf 3408193)) (node (node (lf 125906229502117) (lf 8265006123018195828766) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295834821) (lf 7969885227341442498568) (lf 14295834821) (lf 14295834821)) (lf 15503777959) (lf 819734301515366416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939924496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8265042151815214858270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 8560262102494514708488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789404873)) (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 614471) (lf 108861718052886) (lf 614471) (lf 614471)) (lf 16309182643)) (node (node (lf 1140973581) (lf 7379454313390888255504) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 138550545711156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 101166076067876) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 10134659209) (lf 95667980976156) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 9076843028238220197958) (lf 8523603999) (lf 8523603999)) (lf 3547567))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1134993975972691998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 118756651761676) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930605)) (node (node (lf 13624270987) (lf 1135017065582231619) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 98967723868206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839167571) (lf 101166076067876) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596)) (node (node (lf 945853788350218387) (lf 810727106220032016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957927) (lf 9298122883533751631926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960968) (lf 8560118003799113007142) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3162391)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8707502788712033533960) (lf 12684992669) (lf 12684992669)) (lf 1876163) (lf 3391835))) (node (node (node (lf 13221601413) (lf 1134993975838007326) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335525) (lf 8265096200508301541416) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028745) (lf 130851414065166) (lf 7047028745) (lf 7047028745)) (lf 9298240007368016167084)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 900815591442022446) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 1949806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928259766)) (node (node (lf 14295474325) (lf 123154966773776) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558581) (lf 8855401031261475225664) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 134153707094086) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 105014031999119) (lf 1080949680932519964) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 90169080578056) (lf 12953575599) (lf 12953575599)) (lf 7315693605) (lf 3244397))) (node (node (node (lf 13355835527) (lf 1080959579020197934) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 876619) (lf 107762072190996) (lf 876619) (lf 876619)) (lf 131407344877742)) (node (node (lf 3154370575) (lf 6420169578360718196752) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337380) (lf 8264961099116549947444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 129755660517446) (lf 65426915254343) (lf 65426915254343)) (lf 16980517089)) (node (node (lf 10671546515) (lf 8264898035527627112476) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992488) (lf 1080973870188331080) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810645) (lf 8707908139066776682552) (lf 1810645) (lf 1810645)) (lf 3391797)) (node (node (lf 29140078370853) (lf 95668115193886) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (lf 7986798631) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 89619862372368) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 900806795349000222) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 9076842994153359736840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108474212521)) (node (node (lf 13490004101) (lf 963875879145439267) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 581647) (lf 91269531746326) (lf 581647) (lf 581647)) (lf 68727329300565)) (node (node (lf 79724190736521) (lf 8264916043329066860560) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 8855301946572114755638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 134151425392676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 14563860617) (lf 98966515908636) (lf 14563860617) (lf 14563860617)) (node (lf 4094074909) (lf 14362329174) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 9076843038133824847960) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 107212853723164) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 9076626823570268815372) (lf 4899528713) (lf 4899528713)) (lf 132507057873069)) (node (node (lf 24740957888523) (lf 14227767331) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943849737030778894) (lf 100067235512366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 129753378816036) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428)) (node (node (lf 29139004465157) (lf 7379562399781945344016) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 1008906380545622070) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 107764488110136) (lf 123709622509769) (lf 123709622509769)) (lf 3375389)) (node (node (lf 10478164998020038557708) (lf 8855392004271011168284) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 8707538817509052563464) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 8265105207707556298792) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 8781397854696597929998) (lf 128107668906183) (lf 128107668906183)) (lf 7584210991)) (node (node (lf 11611021453) (lf 16107724912) (lf 11611021453) (lf 11611021453)) (node (lf 16308936883) (lf 9298113871936450363438) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 108863999754296) (lf 134704738771141) (lf 134704738771141)) (lf 1112522164304265398)) (node (node (lf 99516339626117) (lf 1134986279391297552) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405154423445291048) (lf 123158187999296) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 122060556353738) (lf 129757942218856) (lf 122060556353738) (lf 122060556353738)) (lf 3211559)) (node (node (lf 122058542669966) (lf 6420223629252828135454) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819226783) (lf 9002749773083725561864) (lf 12819226783) (lf 12819226783)) (lf 16443580645) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 95668451393582) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 15906463941) (lf 129752305074196) (lf 15906463941) (lf 15906463941)) (lf 7584194665)) (node (node (lf 96216999387271) (lf 9297861653864642740240) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 127557845188696) (lf 65426781003799) (lf 65426781003799)) (lf 16913400032)) (node (node (lf 12282224791) (lf 7822194192156302082076) (lf 12282224791) (lf 12282224791)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 9002902928456405270596) (lf 1810589) (lf 1810589)) (lf 3178809)) (node (node (lf 88255274414891845003001860) (lf 8855247890182446678046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8560117987306438590472) (lf 1614019) (lf 1614019)) (lf 15638257863) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 117658348077086) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 81373255860236) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1049465172316979368)) (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 9298122878036193493036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794697) (lf 118757322850326) (lf 794697) (lf 794697)) (lf 139104664576213)) (node (node (lf 9731948684) (lf 8855220860888101011472) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 8707908128071660404772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681)) (node (node (lf 14564139157) (lf 100066027552796) (lf 14564139157) (lf 14564139157)) (node (lf 8389107741) (lf 138554572243056) (lf 8389107741) (lf 8389107741)) (lf 123709958095064) (lf 3424597))) (node (node (node (lf 4630814725) (lf 900827138461597726) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 8264961092519480180776) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286981) (lf 82472901722126) (lf 5973286981) (lf 5973286981)) (lf 16175177957)) (node (node (lf 9887652990688889487364) (lf 1135023662652096579) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 7896071250339426730030) (lf 131404458745999) (lf 131404458745999)) (node (lf 8929188018558074372242) (lf 130853024677926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975162455)) (node (node (lf 10537312403) (lf 864770301748576272) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 12214845494) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 135252279214136) (lf 15101272277) (lf 15101272277)) (lf 3522845)) (node (node (lf 120958896808076) (lf 117658213859356) (lf 120958896808076) (lf 120958896808076)) (node (lf 8523358271) (lf 101164197019656) (lf 8523358271) (lf 8523358271)) (lf 1925283) (lf 3514795))) (node (node (node (lf 2617434119) (lf 11544059948) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 1008898683964227624) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 127552879132686) (lf 119310502109321) (lf 119310502109321)) (lf 8523735087)) (node (node (lf 11611119757) (lf 16912449603) (lf 11611119757) (lf 11611119757)) (node (lf 8929043885775664726162) (lf 9298122879135705120814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 108864805060676) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585126035516)) (node (node (lf 7822230220957683957892) (lf 7379409283991684235292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 130857722298476) (lf 6510321693) (lf 6510321693)) (lf 3440941)) (node (node (lf 319523) (lf 6641602572536254922782) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8707610875103090622472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3219847))) (node (node (node (lf 9740205152082650513412) (lf 13087703092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 9297978762848117375020) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 101165002326036) (lf 15906414733) (lf 15906414733)) (lf 16175177961)) (node (node (lf 6420178585566483398790) (lf 6420178585559972954128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 134155988795496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 138554573062336)) (node (node (lf 14429905047) (lf 94568469331996) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 1008922873220038740) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 9076770969544670511172) (lf 794719) (lf 794719)) (lf 3522875)) (node (node (lf 99517145063557) (lf 8264961087021922041886) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 8707745983091911983112) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 702640711203520528)))) (node (node (node (node (lf 1597579) (lf 1080953531236483100) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1008893186406088734) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1146892) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235)) (node (node (lf 9597722763) (lf 1080973874818842696) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 131952938975276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794641) (lf 8560262110191096102934) (lf 794641) (lf 794641)) (lf 139104664461493)) (node (node (lf 3422724115) (lf 7084360451406527102992) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 9298113876334496874550) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 118758396592166) (lf 48934106603593) (lf 48934106603593)) (lf 3457297)) (node (node (lf 118759605059732) (lf 7896071240443822080028) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980123837) (lf 76974940848136) (lf 16980123837) (lf 16980123837)) (lf 106994141370981130044981282) (lf 3490135))) (node (node (node (lf 11074084997) (lf 10603487262) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 105564391079976) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 101164599672846) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 95118293049483) (lf 14362894422) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 864786794422992942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1622086) (lf 64327403610181) (lf 64327403610181)) (lf 13798700558169410289718)) (node (node (lf 117108525670547) (lf 116557896908816) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 7896161332227578953792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 130855037943876) (lf 778333) (lf 778333)) (lf 3473695)) (node (node (lf 1288081172555022350) (lf 123155772080156) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (lf 7852597349) (lf 3309923))) (node (node (node (lf 11208302727) (lf 819750794189783086) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 8781478919489890746382) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080995317913796782)) (node (node (lf 2080514063) (lf 1597566) (lf 2080514063) (lf 2080514063)) (node (lf 31339638464533) (lf 131953073193006) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 130855037943876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884563640414)) (node (node (lf 47830836371463) (lf 9297870667660967264284) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288703145) (lf 117661166649416) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 7305793459875714990136) (lf 15101305045) (lf 15101305045)) (lf 3457327)) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 108860778528776) (lf 175926223011896) (lf 175926223011896)) (lf 15369543845) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 900819985864613942) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 8855301941074556616748) (lf 59926403964941) (lf 59926403964941)) (node (lf 129755929673868) (lf 9003056024455457079316) (lf 129755929673868) (lf 129755929673868)) (lf 16577896691)) (node (node (lf 783713206245908614) (lf 8855148803294062952464) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 8560036937906308562980) (lf 122610110881943) (lf 122610110881943)) (lf 3260675)) (node (node (lf 100615985488007) (lf 7084333436405832597532) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 14228111444) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 8781623065464292442182) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 6641602578041397330052) (lf 8855301933377975222302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495621) (lf 8560181037701221892104) (lf 13490495621) (lf 13490495621)) (lf 1908841) (lf 864780748316999696))))))
set_option maxRecDepth 524288 in
private def p28985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174426885e48ee71fa43b983729da717bc7694eed8cfe1b123a8c3f10bde114c20d46bf83be389a271c6bf0fa21d4226fc4df0a8a138a775c39b05293ba62e786751cdd101e1f784069dcf15ac0d94ee58b9e3b8e2f686149dc315342a5850e9dbf0de415c4e81878a0ce41bb83e48faf17c4128878988b23a02393c035098204741fd81650f121f5439347a186321afa03dc1d700f51e2e3c584c10fae1e842934edd8c3a18aa194c32907013b6e23a84710a9d3b4e2e88ed28a0b14142a74ed980a6103a3e8c7790fa13b5e3278b988457077c1154ed58bde112c740c5d10c2d01ee2f38e8080f301e4000807a9da7112c3094ed1866608aa767c3e7005a0fea2f2c3ef0bc93b36285854e9d971cc439d4ec984ee0e0273bce770f153b1e0eb85e7063e084a2f2c04b0bc93b160eb85e90425093e2f8824e8bcb1154203440f87d21794273840e9ce3002400c85db099e101a27fc54b08f513ee27f84fb0a9d145e1f8844d1ce1145628a85490a2d3b0e025819a9c7f01b471f4ec18a5a3afe25585129d7b19fc2ed85bc9d7713041fd4eb98bb6133c22b4dc587de371238cc0770f5e1c621a0c5f900c2107219fc33f06f60d0275bc5cf0c2d1dbe0ea876e882f0fc420b472b8f921caa187c06708350c2e187837706153ad62af8eb38b12165a713c06d1c4d3ac60b8858d0a253abe0a3856b09b92bc6280841694d729ac578839514c929ae1c58385070e29aa756cead1d5e32b411e8cd09d5f09041218ca69d5b2efc5db823f17613aae0ee804503fd3aa61da857b1cc91abe34889b08d531abc2d286a89d4f1f843acc7cb0eb13a9613482aa9d47177c1034ea1813e036274fc67f0d4d3a7633f85db0d4d08b61e683cf04593a6e1e583389d33168c32f4dc19b820aaa74bc15306113a5604f80fa8d9b027c07b46c98d9216b43664e938bf608b2748c3c71c653a3e3f9877786e61e1c3bb4e8d864a1fb43b6c7d30ed90cd619a85109d170f1c32f4e898b16165a743c4ad0d113a1604f80f89d07078413880249d030c5c1094e7f878e0f9273ec0170b7939ee16583809cf3077c2fb85bc8e8f01d43a38e778fae1c523c7c0750f1e1f543894e75802a006c07c4e7384de0ae23cbc7d30f2d115e1f784571ce301042034e6f8bd618523edc3b307ad1c2e3ed870b0f66164260cc031006e3062736cca5198608d465841ed83aa07b2735c5eb0c251a06340854e8edf0b7c2e1803303dd1d361a7874d0faa1dba734c1711ccf16340e84dc9879a3722732ce5d0b21398e2b383fd08f939861df80e70385393e1d98e4e9cbf1a7434b85bc9cbb0f6c72dc7b50f6e1e0a72cc591098606aa392c1dd007e177417e825304091bf600d80150b1a03e237dc0070dfa1bea20fc06b083d1c0e3f387b0883f0fc428685f9083d093e0ef8331049e08aa26ac7030e49133626684d50a9d395e2e786149cab0b4c1c04e538ace1202728c2cb0675393e1c583da8ee31e8c3b84e4d87de077402680249c9712ac2a74e4984de0a523c6c7af0f191e8e3eb87468e9717bc72347078e0e1d2a3cfc7c90f451ce63cf873888330fc420c4e4787e2106a722c5f50bfa0aea71fc3f11c7d05460a887389c87192415f4e418c3e197271fc5fd083538f62fd822a9c77077c1164d9b8aca366a71cc3a707b905463f487b0827f054409f80249c6f04ec0a580249c6b16cc3534e3384de0afa1eec56b07b938c62b384da9c5f0fc420f4e2d86ca37f2715c3f10bfa107a3e7c1df0bfa08b2391c7c90e451f1e3e787c69c53158423e4e278bfa08aa712c7b10f331fa43cc4e238e621eca3aac7dd0ea91e7e3f487d88f3b1edc3cf470d8e1a1e72710c56f1c3f0e740db4e1d8ada120a70dc39b1be938663c587d70f4136762b78d9c9c2b15c470a4e178f161f5c3e24e15875606da709c61f0c8d38463b487d30fbd383e13782ba9c1b17b43094e0b84de190c0fa82968c37168436346198c32168430d4e098b5a16cc32e4e078b42168c32e4e058e1e1f8a701c0ab0c4637d26eec3931bb938063f387d89bff160c32586de9bfb0e6c1f24dfb86ca0f926fcc3611b4d37de0f081e3070137d6137829a9b47192c6d14df386f20aea6f8c3a90c8a1b726f7c05b0136002c07c4ded80c603e26f5c77d0e631f743984de99baa0f5a6f3c0f5039d37963be87678fba1d9a6f1c3f307ea153a27bc4a709ed378606a81fb0539377e094868b09b937762ae86270dad376e1658dd984de0e841c04dd78aba06aa6eacdbb0ef9374e1d18145036937461058cb09b9f0d740d14dcd8aba1b526e5c14d034937260b781cc9b8f173c3094dc58bb6101a332c7d50e99198e33185ab0cc903fe06f8db081fb03f400980fe9b871fcc3c2c3d70e231c443c24dc18dc61fbc3afc7cb0ebd1d6e3f4875a9b7f04840124dbd895613726ddc7dd0fb536e61da83db1b6f070c6dac77b1b671fa439c4db18b0a192c1e186e31b5f070c6d6c7f10e831edc3a047e78fd21f9a6d5c3e506ee0cea6d4c35f1b4f0e641f24da587420a5a6d1c3b70b061b8c6d0c3db1b3f1f9c3f4877a9b3b035c6cdc3a7036d1cd61c483db01661e0c0d6870f8e1e1cd238ec7310fba1c721efc5b30b460eac2b881b507ba1b740a286aa87bb051c0da436987be0da41ee4d998aae0e240d54d978af60ed40e04d95813206926c9c46b08f5) (ReplayFast.packedGroup 6 0x402e1a683d6a0131edc19f50078be2184a802c64d0dc5400e05d8024a003033c3228fd29fff152c2404ffd88da12047fdc47d1ff3175c2034ff78e121f8a7fac6b102b20cfa7f9cdd50dad3fc626e8fef8a9a12027f6c0cf0235366e2b28d9b036a010c05f813700493ee61c88fb90da91cf63b6873c98b703f462d4f9d874e3e727f5c7e70dc53fa625781269fcf08cc6904fe58c961b8a7cec5651f393f8e14a85d904093f861b2808303453f7e0a283089fbb07c47ed86db052d3f6e0f883069fb312ac2884fd78d160c22191c20b06453f5603e81009fa73c642404fd182520c2a7e7c14d06113f3602d81009f9718fc7e4c0cf05353f1e2c58dc89f8b1d7c1534faf8d760b1c7d74fa3879e3e8a7e1c3c31b5e1b827e0c5f9082d3efe3758b969f7b195c3714fbb8d762e1a7dcce1105d13ede09481aa9f6b02ac0d74fb39c021b527d8c7090fe13ebe74786e49f5b160c20486bb0a3e129c2794fab8aca1e7a7d4c6bb0dc13e9e16387729f4b04cc0d74fa381e21f023cec79d0fe13e862fc841a9f3f17741004f9d819606da7cdc04903fd3e661e181c50dc23e5e0ac86b106793e5610a82b89c3f159470f4f9381ce2b7a7c8c565036d3e3e03584189eff1c7c39f4ebd88a63af26dfcf7f05c20d3a2f4c0631b7d08462f482109deb1aac35282cb1de93d0e0328f428bcb018c2f281849e03019c78047b780ca1eda7c6c04504053e0e2ef8f829f17092c1024f5b8bbe01347ad4f8980d20cc41154f878092177418182049f0b0f146fc45b38b66168c3554f83809a101a27ec4fd09f2153a78ac04b1e293d761258f5c9f030bec1024f7f85c217240f7462188d618823b8c2cb06790d3e3b8834e9efb01a47ae471b8bfa08a205bc6f90e3602da7bdc03505be07ba7bcc7970ee93dde2ee82049eeb0b2c1e5833c9ee7150c2894f718b42080a7b7c3a11be93db6067847e9ed705346de4f6982d6049a7b3c5d304053d961e38da89ec7157c26d8f618a92165a766c5071d990d4616f876f0ee20d427afce010dc53c962f58f249ebb17c42e98f5b845608a41028ddb04053d662ef82049eaf0e6c1f28f5586fa0a6a301c5df040517062e086029ea700fc0ff4f5180c2114c04d475180c21d427a7c04108b2026a7a6c345033d3d2e0a283a3090b15bc0da43258ed60c9223fc47f0a8e12127a4c945128e3d1e28e893e9e8b18fc33c4f43856a17dc71d47b7856a1eda7a0c3cd06793cfe25a8685024d3cf61ad83e49e77164437f87b29e7319b46864f3785960c1270bc5fb04511a0613b85bc84f30d3449140a1814209e2301c6811c2e180a338c5eb0b9a19c430a45258b9a1852207c40f09ce149279ac379036d3cce3b1872e8f171e2c3404f318bea38ba797c55f09b53cb62b0847a9e5705040934f2986ea0d0a793c5ed0c2d1e7e1ce81b48f230f240e445258f221e7c2924c83990632a2792c6750c253c8e128805f01353c8616881268f771eec6834f1f8ade06ca78ec5671e37136c2a6847c9e33152c2cb4f178b16072a641ccab09d2320a78ac4d71b893c4e03084189df32d7c0b08b169d7b01843d74e6b892e242272cc46d0151379e1bf8342985727e41a489f08fd3152c23e46059872041c61545bf8b7e18123eec6750c311f5605c80248fa7381c73547cb9c123be23e4c7eb1b7637723e0c58b039d1efe2f58e408f7b15940d947bb9a1608e467d47b78bee08a2391c723000d1ed62fe841c8f5f17bc20e47ad8aae3962092cde3024901ee028807a8f570fbc75e41ef83aa07ba1fcc3e707f108460eb82108f0f0f3c6f34681887a1a023a1c7870e851cde3c387368e131edc38447798f6e1ed2382c7790e091c063d787008e3f1f2c38f47698fa61da237fc7dd0dfd0dce3ee837280731f7401c47638fd21d8a164c7c905911be63ea86f88b3f1f042cf47a98f7e167a3d3c7bd0b3d1e963dd859e8a831eb42a047758f5215023b1c7a50a811c263d585408dff1e9c2a043738eea0dca164c763059100e63848038800f1bfc00346f98df2001a380c701000d1c1638280069e2316cc3234f0f8bea105a786c5651d113ad62948eb49d8b0164762434187e20d0276cc4331db10c3e1f8830e845b077c1164ea383ba3a8a60cc033183139862c28e608edf08fc3b74dfd878e37f213cc1e104f108a60ef8228844f077c113420783ba081a102c1dd040908060ee820084070774101422583be089220ec3f108390b5e0f182d683ff07740ff4dcd872e373271ec0691c7914362fc850c849f01a412747cf80da1f3a6f8c56d1be13c2e1bf837d06753c2601285af04510a7e0b3802485330a641bc829e9e0f11347234f0580c238ba340c0350d013c0e0308f018bea391a77fc45107e214041a04ddb8796376a284c05f049a142277ec46d09013bee19383809df317cc36247d1814e03ea396c7d10e5938f60ef83371c793bde2a685189d77077c19985fb044d14260ef850895e317e457847958fba1e52340c3e70b823aea25bcdeb07a90496340854f024a12da715c06d1c550fee1f383fa8427075c1094ef5874a0e02749c06903be0cdc7494e2783be389a779ce3f067d3bc62fe8ed09c4f0cc47134ed180ce38ba284c5fb1da1141628485048a1b0fc4035850d08393bbe2b384dc88370fc4030841a80f708dc18b874d00f5179600d810089a3)) (q (ReplayFast.packedGroup 6 0x30f28c1c52d09563aba8c0c55d0dad45fe1df81c2a2fb0b346ec517b8aba0e5c8b781aaa2f314cc0d151778a36068a8adc0f522b545d60fd8149061542060a79080a2e731448218d1aa2e303741df9118a2df38146e6516d94aa0d2c596516b84162952897c1cf013e44ba09ec13d029e0092881c611220545a66f583daa253159c89451679b6a0f6a88fc611223d45961fe847ea2c70c2c30184de9d2f0e8c74b5161830207328afc46d225d45761bf83790d01456e0798024a2b304e40125157859e1a228aac3070612454e0248202a2a30b34012514f8ace0ff488784d88ec339841df8760a29b029c04f847ca2970aec8a182be858709d41615149808e118a340cdf70d020e028a3c3b5076227da8a2c0451d4137466e88adaa287019411551419bd60da289fcc1f020e30f289ec10b183d44ee1678380a2730fbc1f8845aa26f03740e141bd82c206f2365c5a50b421b2a89ac3811bee09cc2de513381fa44ca890c3a1224144ce61e913181c2037c4f2512f839a073c03180faa25b082c5da912b19613c162318f0508b544ae02f8224a2530ff423d512781be16140e1512583f60a62891c3fd0a72137a890c29705db0bb41c0429d85da0a7287cc56b21f1447e10a809904c544761398620a2370ec46f450698a7241a288cc5810385445e1da81c2a22b037c6dc5113874e035c14d511182c216040e0510f8a9a11ea886c2751f29442e2ae907ca21337742ae8e0520f9441e0fc85bca20b07941434f4185963d02881c09921ad07f61d081fd220309bc14b50f78cb2196c2de407780a201da3c7c4330f1d40062b190009efb092c7be478b887a1e2a802c3c1200913de2ba84f6845b01b411650c38ba2430a160c083058141fe255907ea113160c8444fc38b0e3f0a7efc3a31fbd3f6e1d08fda8593076c16450dd8b0e43da7d4c3bd1f5108461cb90dc80b3016410850138ab2404a7c5c5d31f152bc61f88af0a1ff0f243e050fd873a0f72301c04d0c051ed603687b49d47013475150fb8792422a816d02d050543e60da81b7013e04fa87bc3c30dc13f5e1cb855d0e6236ec0d58fd71b9943d61d2814d0d420c22879c2151d353ea62bf8fa8a1e30e1c1ea45db8ade176a877c55b20f943b62c38db30fce070418c86e0a1d715e42c84d9b874e366a065c0cb207143a610c865b1c1d439e0669074a1cb15d42ab8590a1c70e8c1ee4723813a00bc39147038b221c0c37044f78a3a13da7cac3cb1f2943860b783cd0671437e1bf837703e20a5a86ec55d0359436e31f829aa1b315bc0db50d783e2099286ac6bb16bd434e23784730a9d08b62fe8e2f0b1a08b40e650d1989231341198ba4a19f018c0c250cd80c60402865c36504b539f600c8e7c8e333dec38c87489ef7172c7bd4293808a0a4a85ac5cd216943260bb819e852717641498202a18f17b43c450c58076026a861c44b1e491d1e3a381ec80eb08cc03a50c18a7614c420b50bf8b0e070a85ec009020142ee2ae83970dad42e66da83d88e3701b438d50b78efa0f523c0c7590f01198607786608e471c8c09a50b58cee185276cc5f10c2938d671a86468f1f014c3c78ed8a1670404088461f8c3e39e203bc23700ed42c62bd828aa15f025c308845ea15b0e24855c3b507b13d6e2fe806d1eb542a610a835d04c5429e0a6836303414296291893ca14718b431b85bc8eff0fd41f885108edb1db43bf50a19c2a010c68b418182f6060401250838c7615b4255852b07fa420c26c8d931cbd427e2bc85570dfd427613a82bea1370fbc1f9847aa1331a6434f85bca11309a40709088a12f0f342c68183039942562d685a10d55424e231845d0bde38ba848c55720f9423e1e6816f039142362c681710395422e2c68171039942261e086571b81421e1e6817f039142162ab907d1c47388c2c850838c0e104422d45db8bb63c54203908181a606e21b6c54d0a96144a145c1c302a305442c8428785160db4143507f8a5a41a283ec393016606b283dc5790af6280a82dc2150579086e10d833e9a2f15c482d4d01979a345c11d8d0085d7384417550798126046a83bc5dd040d417e2b8905e85830d7410d825a857b0b041be82bca0eb051c7735039874640e2839c0ab022541c631d847aa0df129c3b1506d842a0cfa835c0db038941a60a384daa0cf0f2c785c2151e160aea832c1750345418e2e98206a0c315946e9505f828a416a82ec0cd1c29416e1d581b4a0b3195c15550579b3e1b8282ac0cd0365414e2c485310b2d41461e382baa09f17ec113504d8d220ba2825c4b3024d41261e38dfaa08f0e7479e5045807a026a818c58707861aec818504380ca0892265c4cb0fbd4106326903f8786161c371503d8126044a81dc35b1cfd40e60a281b0a06f17641014fd782523f5a81ac3c71bf140ce0738c58a06305843728dad0389390e06d8e428ec31d841554757871a0b1c1a481e705ca1d5c145502f8bb208023b0c7410ec140b61b882e6a057085415d50298402409e2ee85d90db940960668e20a0470b1c0f382e6a0431f9c7f2501f87560f723abc7690ead3ee63488fb889971e5c265501d843a3a6a80dc7010f5118be31c862f0b794066043811aa02f0edc3705015869a1f6a7f2c5831fc93cf61e28f3ca0270e4434886d4a0230d641f2500f8ac2165a801c0c7200540362c283c31fc9) (ReplayFast.packedGroup 6 0x3f92142c387050945561d291550db9484e15f82bb00ca3a12908c58707860702876c3a50d4215a436e50bf878643b2753c3c3217d089e3798361044d369e2b384830a9a1382113d1d11d4e089c1e78da6a41f47e401f8304844f2e4c3798f85044d3e360a28f8d20714836397910a9ba316b430a49bd873239fa113cf4b044e26f46fc8ea7044e0f1c4dec9bd14fa2c344fe89a11ba2442a905c4910dc5482613a80c11cb1481e1d883d49fa31a2c7e852058ba6173c18552038c0611fa900c64901b60af2144c627051114ae29584ab23ff0ff471851fd80d20af28fdcdc30dc51cf60f081df05750c8639e83209b5f40fc1e185871b5d47e618286d9040547de02d8e84a3eb086415e51f3895614ac8f8c56707fa13622d5c5ab0c8d47be3f391ef0c9240fa8f7c3bb1b661f9c85f831d01b61dcc13382be82ff05fc0bc8024863b0ef42c390dd063a07028f6c043008a0c2a8f1c2bf0572477e2fb822a9c97159c72551db801203ea840c56f074642025b9c4b30a9d053e1d1814f16e5473e1c383da9f1b1b647c68304a20f1f6436b49e593ca2b727cbca7d21122d42753c22715b62a748448b949d2f161c1e18db30fce3e5a36cc3050bba0c22144c39505123a9c36c476184d21d820a9c1531d2e0c2c1679106a2ab0c1c2ec9154a37b0974132805f1c753dfe7bf810ca34715b431d86dca33315b436e49e581fe279280dc7e721b92a6e0a48a9a841f0edc1ed420d841e083480d4dd59baa0f6a8b9cdd51b9941661e080e120b10aae1e0864d055545be2b3847a830716340c181d08ec3193c3b050db8bf61b1a80ed16f22153f9e1e48df89a4308fc6904fdd8e6e478a5eac0b323b52f4e8ef833c978b2f4c5e2823f17a932d665a8bb7196608ec6684dd187762652595cb2b1a163f9c5f14b2b965608ec1208cfa98af181c33c4bc780b6017c15c4227844e474238fc17320390bce1bf82f3052d089e1d0871f044e0d7c1f2835f07420dec1be8fdc844f0d841134b2b978e08d45e842279bfa089a556c5af0b6a1972113c3a1239e089a4fbc0130449089e11389f71f0a2caa516c6b102b2468a4fbc6e90e3d089e52a83111ba208241139043225617c462b471fa37a45cc38f83c7169d26563978db3224d1cfe1cb8dd68e3f46f45a783610dde45cc1be83a1233245cc1e2871f079244ac516471fa2e60df41d086ef0e3e07c414b867704b91c7e377917307920f141d7837d17260e846e88aad146e27dc59780dd226e1cec39f87310e3e26540a281b1197632c40558237021926564ca82110156436a6e8cdd114a946861e18587234240fa8f5c3bd204146fe1e191bea3d30b2c19c5173a37a45cc5a751d5815647528f1c7e50db145ce1b091e2a2631f643f38fa8a09f15240e642a3996230f41518cc69d2b3a540e44a2d8412089c8278225208617c40348c57146e28b461b91730632317262bd13118ad479e352830698af2e948b9824318ad479630485bca3c746f41d083e5169d4786352830ca3bf17ec0328228a3bb016c74a4b2b96562ab28edc2110e3a04328ecc58107863ea40b091a096572cac4fb8b2f19470efc8e04bb3976608f411b8ca297672ecc1188bb0996b32d411c8237177d32d665a82431765475e1788380a3ab1c3c10851d39fae1faa8e8d1bd169d46fe13782b91c1e036c32491bf217d473e1e483e4a39b0afc15c85f72397017c11551c18c9a44dc8dfcdad207d46f61e989bca3730b1418646398afe40120fec63903f946de0048224a36b413c3e7822500d214528d8c12923613fc62b38ff0a33b0e2c36a49bda38226f2899c26f074a18f436e82fd052d26f68dc9133172a26f41a286f50ada0edc8da877d0e620e9431d86dd0d4246724decb95237244cc8db8973076e0f6c3be8da3137946de8dc8b95226625cc1d283b70ada18ec36e86a107b61df4398919ca3671ac486e519da37a26fa4b9c389070e25ca899c6f5237218f48998df105fa1a841a283690efa1cc48df8299015646ca899cb95226605341db8129137e0e241ed8deb233946c605581a8a33b26fc5ba855b035544ce8ce8ddb23720e948ce82cb060a07c4184869f0d3246dc0819132a33b46c413791b9074a46740f88645052d46c68dc83a5236207c418286f50c7a437a8d9c9bf23662dd28d8cb9522da0da43bd87e7076e46c456d836901c21dec3ad83b714aa082c32b82aca393053418546e58d62192437251c783e20a628e2c3572191470e31f8298a38305148c58d17172546fe1c489bea20b0e947ee4b7383ee0c1254dc1f7061526f63aa8731074a2a6c4de8b73016615b4350814d220946f654e90ef16e92dce54d90ef16e5441636e830b0c4644128ddc6a1224546e68c58b92a36f05bc87083cd07020cf42fd82731cfa08a28dac3d521e20e244b951b38ab606b28d8caad1f7b160c7de4a2d945a03744e851af80b6018c0ce51ad832207328d5cdb323530ed489351a78d7e14528d2c175082614528d1d0dd234336b40e04f97a1ba3e5c0e0519f8a8a1534241519da2da32ea8cdc1e322a146461db91909c8740fc72190bea33307c48cbc63f052d465670282109fff150c7ff45518aa2374a8c9c273070144de2c39136a3231f643f2918fa1da1e1214fc16d053d463602d809aa3171b44379518982ce3fa28c3c1a5033e017404d518581fa))) (q (q (ReplayFast.packedGroup 6 0x77c78450d5a1aa2c5a991c4b703593da609c8f68a6131744984423797ba347411b8d2e943715e42bd857514354c862bc857b120545fe06e917ea63f0b2c0c24ad78026002406c4acf959e147456b4bed9c7a143a5f5cbeb084e2fb26b2cd3d085235126b0cd610852359298ecbe317ba109c5ef531b8b42107298cc39303554c5e1d286dc9fd73fac3d8531586f60dd4183530383ba4c0a989c5710db94c461bf82cb22954c3e1cb8a8282830034166814123f13cae2578f2aa61b2ed4661823b19613a1e1678e86a61718f4876413d827a06d2984c047080d4c1e1fa85b90b5e1b1c28c5305871206b2981c1e1052d4c068428954a5ff0e2c10752fd9f0611fa7b4c4b31ed14bee0bb91e8a5f3173c2e98306a5ef174420352f58d762d22979cdb5239d4bc61c4838712ed4bbe1db8dd4a5db284c28e8a1685e70e8417952eb971e14745bf52e9874a426436e47038af21c0a973cd091a3e08cc5f052e58ada11ea971c56f08f54b865d190aaa5bf05645e2528b86c605349454bcb83ba2f2a96ec1f7009d3be62908ef8a58f03240124f2b859a3caa7b4c2cd1ed105462bd8151037d456635183069d0f1a6c7434e778c06136c18184d880ef39dc03b5135874244d2693c5550aae154c4d94d11812e046267fc3890716272267ec04322b12f2e0ef825a9793280496389d497470e241c3838b12f1042e61f810718410426085810702122e7a085cc1502162e8a34ac69518792f162bd815103810bd61da8db685db0bd417642439796090c5e4823504822f12121cbcb048608e45e24bc9979208ec67e4bcb979633fc118823d178933fe693823317dd2f2e6888cff046e2f2a89ed13d17694b169628b48a5b719dc22f52d9859a04e409352d780c601948f452d584623292969c3a322a337dc8a88380a5a3018408c50a5a14a24fa967c58f1e914b362d685a10d49479e0ee81e323cd4b2e031805b034137561c58dd52339436606690d8a3cf16ec2d491e6a5932d0c2918b3aa58f0d2c4fc432387720c8a962c51d16854b0e2a28126851715ec1da828a92270e1c1c58912a58315d427952bfa45a3b2c88852bd802a00240ab52bb8b72169c35552b98126046250fc3b7076a287a153c269054d31ce0f38c72a56f180c817927b9d5611fa172c13305ca48b274cce6f0bd63a628c0c3970e6236ec1089181015649ea95ace010dad4ace1639290a0ff05cc10e833e864f0e0419382b88e331774353435f8ad641fa016c02d0e310d661ac835f05ad39f69408e7d0b794ab675182070bb211ea867d2ad219d2b9e5738a3714660d1c51e51db8016476a958c00b001203e2957c205002a169416b52ad8036005407b4e7d9cfa007c07b52ab85ae0e02954c36303ee023412d4fa5871e3e92953c1e714793e962ad8fa4a2570894895806903354a960f38a54a53315bc0a19298a47b05a491e52a39b863ea2950c161025d45862c69160855b0e6c1e382aca53f0d345a751c18782470450e5137878244da1b7c3cb06dd4a767cf902f1d563a8c7cd8da6a537079c65242e9870a0ba294cc0d303654a5e1c2838714cd4a561c586d6a2bf152c8af529387760f0c597529184d20e341b951138c7e444a947c5a10bb246f2516c3cb042a0f0c2c390f3145a0cea93bc1f324ed4a361a390b8a51714e46ca528987520e02943c21506ba4382942c2e30e754a0e0c781cca3cb18348f25281803a005c07b527f880a013a93ece311d3a137293dc62305313e9e1dc8fa6a4f31a0c353527781aa0a52343c68709660b5a93ac3a90c8a486c6f85257969e495c596527385a60cea938c215079646fa173c2c705cd49be10a83cb1c1d47ee1db91faa4db422c364501ba0362cb2935c2d5070149a62d885b70cb9390e6d987e71c85499e1cd9048a0230f148085221858e0d1c9104e05a45a381480952659bd648b2930c39724c1498e0f9808d04c949863f587f30f0b0b8c3c2525f83ba077c12e525d83e6035414c525b873637ee1e48dfaa4b30b4419e5233a4661dea92bc34715fd4956358858d02e23b02929c3b1076e2cba928c099034109fe13f8772a49f0de4909524d8cfe1b1a925c61107fa14e4231524986ee0cf2923c4a70991060e1e68182a48b19fc84a86c685bb0b74141523fa47e3e52921c0db0571490615d835d247f0dfc87942e3872e0b8a91ec2d121e53a3625784ad05ad0dc606d8f9485b70dc416d82828e0b05bc740412f877a1aec7468fa8825704ac09787049c6b175471a4bd3a11e05bc5e990e0a477087415c523985a20e0291bc26f1bea0a5c02292358ba60812919cdb31d4d0dbe6d987e71d2e0dfc72142ad84de380c3f5873b1c850aa6156836f055148c62e786150b5a1a9a917c62308fd375e8ff854d1cc50b8e3988dbb1bae0b8c6e6504d82664132916c38f0ab604cc0d5522b8aba04cc7dc52298efa481a701c3970aba1cc46dd8e029c870f0c721511187764442913c5a10d4d380e1088e030dad48961de8fe4a4471cc40d54f59809a3d62172c7330ed20b92910c3d51bca0b9a90fc5cf0d4d4876133877295cf4874573834d161948761a4834b15d53f762ae83971fba084290dc29b052e01147bb5219a3461bd290bcb2d23a32e5480dc6bb17091a560848bb48d27406c3bd4227844e47422ccc6950b321a4a113c2270dd212845c85215876e) (ReplayFast.packedGroup 6 0x117428d85330a723e2437490af0d4a1b14101811901b620bc0a888131e121c1444388d111b221dc34888b491a30fcc1f88d91091a3622417c39911a24dfa0a8cfdd11922074011801102ae20bc1ad8151033520be443882f1f8621127c4cfdd0dde4e84405809507de0fc42d785a708be185408c8019003e0e7c8248dfb02013446374883690173f74464849f1015204e0788d1107920fcc2d780f1057e1e4415e83791f120f920a8c15902a2204a924d2491e794e864528fdd092e2322196c2b106594e7e38586d69fbb1bac7ee539da73a0fcc1f88c43092233a29cec3f3091e1234623539b819e11f2443c88711be1aec45f53859a3608d469a4bef86b637f2556c51b268d23461bd8df887eb0fbc1fa814727090fce55683f307de2fbc46892e3106d20660788818a56b4ad481f48e38156045a468c673155920861da91ce8eff20843bf88d090930ecc1ed48139092204a417c8e30efe20ba9ccc38b1cc920762ab8553103921263bf8848a72f396c1ec5395812a0462983c13318d513862b384e0a0e30fc42c68171212e4c1a6b0c1e71a0d2fbe2b69070886b10d46b08beea6fb0fcc1f7863f26f94e4e1f983ef0ade033423e4c6b897e31aa9c8c63d22014e3e1d586a6a71b0eac0dc53858ad6138282ac39927092fae2b7905488830e94184443597d610d42208d5e976f333c5db843519a14e2e1f983ef0c8a033c70e5389812a069286fc3ef07ea15a426d4fdba1be3f6a9c3cdeb03554e16165835306114e0e1658353078a0ce29c0c3c11fd54dfe1868197060d32ce358851497672ecc659537d8ade035c241537b8f6636ec809536d8af2405a9a3c3f107de4d1a838c3f307de41c2455c8ab0dce3f762da88d8919f095c10248ab919e22ac2d785a707e20fbc7ee8612a273158c1f983f526f5233e46784a1101520de41b88d89fbb3f7422e509b8b12143a455d1391155325e64b8d429ce7162428848ab915622926bac3c91cd1337e1e38e72915722ac21583ef19be0fc466b48ab87de4db484d8d750cea1234455537b8b16153a9bcc3cf21154dd62a181b4a137426c9ba8ceea1374db41f7909aa6db0fc4671509b884e33626bac42d084635ca455c4231ae9227e66c8ce308522ef241bc77f105120661e781ce8b6b15843bf909b103214ec84d877f103216d42d785971d1219742c4889f0b6a16bc32e83f119d2124441b8c42913f123c2468c47106f006400f936d01f120662ca88190aca20dc455889f0b6a16bc1f8865d0c9633a241bc59507e60fd42a7858b115620dc247848d1b5d426e2ca88a50efe426c1f883ef08b619dc41483f307de4b8a9bbc5611d1116569bb83f307ea337c2c985950a9d337e1f88cdea6ef0fc41f78cd70856426c66c4cdf886e108c671477f8efe4de41f893770cea337c2118cbe99bf0fc41f78cd7091a337a9bcc3f107de4de466b842d19b54de6211843919c94dde3bf9375884216bc2d38612a5f70d5c97d537383b2076c1b9537181be3a9a9b7c3cf03994db62d785a700320fbc7828fdd21254d1e04a845ca15f0fc41f790aea45f04a439f477f8efe229284dc5950b26378a3bfd22f0f66426c3bf851b0aba23242bb85908eff426c3bf531d876e0f623bfc77f1191426e2b0909aa45f0fbc917477f87de15dc3bf87b3245f1cc46dd8211245e42ea7eec0970c291dfe3bf931d1fba22d298ed347117d1dfe2ae859107de0fc422e86d10b4e16e47ee909b0a861dfc35288b507de061c25f51958d1604a48bd509b87e60fbc84d847d0c4645be0559149a32a42ea7eec3f307de0fd42b384d922de11f4345862301563f7277dc03b2291325e6a684f1192d17062f0843d0b810cb61968efa8e8f014c01587469acb359498e536b8d423f3a9b4c3950c4e155436b4ced9f8e49b2670c0411b8932369b48cef085a338a638d36b13a9319e6338c8709d633b2633c4e909ce323225fcce118ce12fc6384ce189861304670536b8c0228829b4c443085633929b3c55f0b2d4d961f2839f0ddd4d8e661823f197537a61cb8de921754d8623b8678a6bf1aec5304f8180923e029aec5f106752d9e327865716cd04ae095859e958f17bc1314ac3958e192c561535b8a063e3a9acc5a10d894d5e2f98666a6ab017c126809aa6a70e740d8476181ce1d829a8c77d0f064d3e3988dbb0ef21eb63d68dcca69b162c1e481cc8e9b1d34762534b819a11fa03ac02b00e932ce6538cb304662eda9a4d1691b314d1e28e90e4a0af0edc2bf905725fd499693283d4a68b15342a384d8a18b2b5c86253438ace13629a0c0cf053145861e491609b7b157c2948dbc853b0e841bf829ca45f02ac917533f8e7e4cf676581c0a46748cc1b44fcf85960d5c7e7533b87363cf299cc55711d918c62f784168c4318c4310469d8c821a7436e4e8f84d23a3c80244cba0261a442655337871e06aa99ac3c303894cce1e087029acb359422084351a711c161ad8704a37705348dd50698ad641a288fc35d223d4c3e1c4930e837b0eec0de523d86ba48f254dc3631535462609d91889f7b0f047de4f998b0e3e62816c38d20593ebe1de8fae8e4f0f9c393532387124c8a7f5c5791fd61642998c3b707660ec45594bf397e610e4603532f860e3c54182532d872a1b52995c39303594ca63989304a64f0c24992c37506794c3e1c9930e9e13)) (q (ReplayFast.packedGroup 6 0x7418286a71a2e036460d8c21182a305c16f92c6806f332461d86ad045e02c408185a903be003c0f085bb03c6077400e831106760ce471b80d9183630746108ef5097200dc26984cf182e308c60c85cb1ef61d143a486650f1a3b141fd8c250842143201bc0b10206003c00e8cc91c6e03640f085bb0b520c443568c3b03c6077c19d83391dea308460e81dd183608bc6138037182e0b7c0bb8d95034a0d043a68c24806f12e426b8c23030e00dc2e58b9f087e01dc767434f85be0d3c3b74e3783be30ec0f1833b0b52003c0f0801703c6007471b838107563a7a963c83101ba21727a8ce470a2930ee1ae86ad909e1ab4393d2d319751ab6427810306221812058c0b1015632ec89e92c703263c7a17ac2f506d102c6058885684633314082c281194902c696382310d5a02ac1a281df03c643840588103002e077400e83111b7e1c9c5d8810501f230e2393c1df03c615bc78f81b7030e0dd419c46ad815640e42d485bb1c2a41d43568cc8846308c40818311197618160ef8cb103ba32940ef8e6d045e003c00b8233176a06340cc809b1ea23d3c6428cc10842064c65f8cbd00ae13a463285cb0e4d08c60ef81e3068a4384081801703ba02ac00e86050206005c0ef801d0462041c07c8c3aa5a7077c0ee92d51961181607c8604a58f20940598856a57702340f9825a9ed71a847b551e58bde3b4249dc497093a24ea30fc2bf0c3e0ae28cdc6450ddd45fe1dd8b36a2c3089c49c473d857e1cf46f150b9a1720702124c249239543e6009800921f1457616583570611456e2ac86fea2a30ed48b3917ea2830f3c3e05139876a0e246d0462184ee188289ac3cf01e207226dacdb51cc143e62c5829f01da072a7f9c39d0aca3e447f981b4a1ef15d478550df896605ec28950a39b3e3e2284cc487091a1bfc3f586dea10714fc0e14ff3a69a004487f47c587163fcc1ed470b8af2154c38590128b2b09bc71982b91bea165414a47c387124e1c7c4421382b207b66d98d9680031f143e187a30cca07b400082129bbf1cc46dd873f1bbe1b5283ec3b70e0541c614782910701402e18c83151a490c5e64d8317191d021604780850049004604f80430021400e0e78375036d3f7618586031b4d3dd68a0907c9e9b158c2c583ab036a3e4485087c1039a027c008471d80ce1062086c10d0e3a06b2785c5530b211c8e39f8723042117a60b481730b5d004600885e89e0f00448b0413d802204f2747c01122693a0e00892e89cf300448cd4e5f8022454271bc01125a533f60088cfc82ff00440bf429f80220a7a0a9c01102a5378e008915a8d0300443404dad802245726cdc01121f1187e008861e99e300446cd462f802218ba5b3c01121ed060600881809587004471b4aad8022420a502c011214527ae0089098827f004409f48df8022400a468c0111d05233e0088e788b7b004472f450b802216f2012c0110049141e285850721a517860308f068b7f17842df48c9807e233a45fc8bf177610945dc48bf887e10cc66b48b58aaa15e49cf48ab894e132e2ac84ca9153385c19e8224914b1f643f38fbc9133380486e4887868e481a435cfa10a2121163548e9d09b520de0088bcb23c901d62e68074905328344ab89eb0c8f3814502440f8be209448e540758cee191a029c0530866103a028c05100e92076948877c9027204c569864b15b1204e32b864f17151f565b38ac28ee317b436245b9876a0e242ab9169035916d67278db5226d0a1e0f382868b5f004405e92c68b4f004406287d48b2b00442ec861e89270d341b440239f7a36b4730401f86ae3dd2008c0231192004424b88a480330d141b740119132008c4648011268e2ab429c8fdd09260a2c06d939c8023007c00c801101f24e72249c01110890fd66cc83f39f1204a47a643f1870a402a011c5a70b2a2292008c0230022232429b88aa8023237c45480230ad2378c2c6889907ea155c2da83f30b5e006400885b9076e43ac72d83f10e061ec43d983450d8a14e444387e70e623ef41e6816f067a3664435837f02520afc78580f109250fd61fa88288b6b0fd42da882887eb0fd401145b58a36069c41b83f19132008c46f83b70712437c09493488047008c46f43ef879a05bc1ab877080470fbc2da88c9103a41c440983f1079a37240b785431052232440e83f1113223442d785b90d8a008c72d8345067a1dc41bb92bb0dba18ec37a481387de20da249c09b03350fc644c83b711a2204a1f7c3ef0b6a232483883f1092623446714493a0e222fc2da88c907de22d42bb83f30aa614742538cf109263cea1f7c5b520e214f44548d17032a0eac2b8905f0b6a0fc41f792bb0dba4b6c74748a98b6a008c37945b58b4e16d489c859511514dfe078908e8b4f14ec45543f5a1c6169c2dc83dd271e0fd29bec3b70af215549cc531d8c8a43b272dc55721d6396c7c44ea987163aa2857c58d10313f769c9881c9f130e2498e402d80a608f40164f098b1e1bd2747c0230de92266011889891b30e5c0d7480b81b60a8a3bfc4f1197d008e40588d900463f744649025271612743bf4d218af24012688c3c71c1d2366011937d1a211eee3dd938504623482468c8b50a3a22fa43bc0f9057920be1e08e8e9027221c38141518332063428a40238b5e169c1f88023003200442dc83ef003e4e844059025012a) (ReplayFast.packedGroup 6 0x238441285b10b5216ec0f181dd230232943be8e8f06d202c44394d2983c2077477580749a0334047b58d290466302a7b5c241046a2f5a7aec3a321b136d66da8e4e855709a41554c31870a30c27a6c7e71b66161c7a681c0907b0e8c41e4f4d9fea437279fc4ab0a52144a77cc1f522013bd6301804909bd2fb635f8bec9d9f0edc6e18fe49d6714bc7594e3780d638ba6fbd375039936de0368f5c9b63177c7c04dad87564c4a69bc35b0d91348e17e8f769a370a6467dcf5908fd325e09988aa992314c40ca8f3f0d8916561e5826f057208741d485952472237a2cac3a9079609bc72a8594991f0e247324c67812a068a628c77b07b5305e1c28c16989b14b47b54c498b1a437a61fc4d31e9930ee1d2936a8d3b15b434e4c398b0e4cd261bc37d1b5923262e988c8841b18cc88e41d783ae0832193c3cb064d30b62728ef8982f0ec49104be78afe3eba09ec3a302792f461bd931097971734947436b872e413216dc36b05b51a26169868891a73e1c14c489384de444a440d3970b2121be16881691d35219e1d486451f91213606791c2907b0d8c5e8481f982e42aa40ad269198d20460f081dd019e0a5232fc3870712205218dc53b1d110b7e16392a08543162c16f8596838f2f9c1d78375185216dc2d888111016197c41e884d103e0e241ec877d198e219c66381df19620f341d782a105460dcc0e38c85063622043268888909b16dc2d88c291016197c61b8893198d20f62db85b11852202c32f8c2d102e331a408c375185216dc2d881df0cba234c15e80db107a4364408483d909a30a45f388d30796207c1b4877d0e62077c2db85b10cba0af406d883d198e15b41c48c37185216c42d486f50cda330c30a80170042024c82982df02360614415d1b10339207e437884e9023207c4088db11055234e2db85b10cba077c00b801d02020a8c2db85b10cba219c663484d986e225216fc5b10b52077c0ee80930a760b7a41ec83d11a62134919886f868a2f2a433c8670c9621ba5f3c1dd03be08bc5f38e6c986f0e7c03a864526052f2e2d885a924be2f2c04b86129097212c03a4c31876a4a348884c2da1b230a64658806984f0d1c16382e89197127c465410787120ed42bd83db020e36da465c8cb118930961d493909847155c39a4c21878e212a60fc3892691232e37384a1119530761db83b310dd306e1e583429127224c430864d1135205e40b881f0c9a20aa60cc18d0332144a60ac52121c9214e34588528feb156c3e1450d8b12403a095c12b0677158482941d381563e920afc129244504ae41285b10b761b1428688db076e22ec2bf833b0afe23542ae87f5076e0e240e98fc7108242ac85c8de910ba1f0c991877b02b2057c2e28db30fce30540e190dd207e21cc04e86b70d661874095433b91aa077c0f18345067e0cec0ac8375079a2f444208873250a07025e8c1e303ba2f42286c82511b614347c4877b0fce3062286c1dd11aa22ec4418fa90d761fac60d850d0e62442c42b4c1b868a220c403834b0e8a213a60cc8bb1f52220a60bc77b1b661f9c42d4c1583be078c0ee835723d20dd45e8c305029a479a5cfc67708fd22c61188c2910f3041460f48698aaa467242ed17307b1216e7539201207d214e0948dbc9017077c0f083cf11611e262bc86e285bf184c12f423d8ae24e3203ac2df06c216ec03a83c50b621b1c3c482df078e0dd40ef81e303ba0c1411e884f1796061c18bc80b10a60c5c6484853863e402c68d480b9a6e402c64d423d83be0774434820b19f6349468d8319047a323c0c38bd08f1301d41e28882862b079c68742df80ea0b7c1e4884085bf01d41e383c50792077c00b81dd003a1e2443c885b111221bc405885310ba0d945cf80f7101e03746248c4d18a20c5461b82df030e30c2405c1df03ba082c0f38cfa8f1301d43c483c710d11e264058075078a1e244414b9f812621723c4c075075e1e24439480b80ea0ebc2c3873b03860f1c2db85b103be199c405478d8cae039c8184789858e4a4442b40758f1a01d41f18df6887f319c64b407590ae2e7c1f2839d00ea10fc0ee81df0f7608bc2d887890b52185c311800f003a025406c847e97cf16c42d48614887f01d41cc839d109e16ec92f921f104a21cc00781dd003a1d1406c8be7100e02cc21f4be7985a0a046874b9f83c2078c1c083e3173e07740ef8bb2913f235444f8872973f0f8c5e5884e917f343c691823317cd22c607882b880eb37dc1cc807510e6077494d8856913f1a444584075909e0d942db925f00ea331242ec1df03ba432a425c1e103c60e6c1c048318c8a0ea4981478d873e37da3b7c8bf113d1d262b08fd281630b7c058474581262f2a356d1812451172e1da83b7109514362bf901723021faa1fdc2c7245502c6170917a80ef0dcc85b403783be078c0ee8c3b006e1a2c03b80b106720fec0c3830a87f70fec43940b187f601dc03880370d1630ec05881dd079a0f2c98a887910624b1c42e8f7f226d134e1d58df6887f306c1708c2087f730ec08181df002e078c00e90e101f230ec0f181df006e43840ee83fb01be21021fdcc3f05c230e203bc6ad18762f2a01bcc3b0162332401b83cd07960dd403b8103001e00741ee83fa80ef040c1ba80770b52003c2dd801d0d5605141fdc0d9183d01de08192810b52003c2dd81e303ba)))) (q (q (q (ReplayFast.packedGroup 6 0x11c6e248bb8e8622b627590dc913f0914451849b1011227628885f9061d21461f683eb10a1226e68b88d690b30c4442c48958d92332a444cf790991220e29b88b290f30fb41f5857f1f623ea2439c171113921b62b186f090b31b2435d8cca90830ff4420868b229e4d14311916f1cc521467de85831f6120b634586d70c46453a122c2450b16206e29d900e848b091442147f79b26015a122c8dd048a1bac44b881b101209143fb900d0fe61c44410853b200221623fbc7f70489206e12286e7094223323fbc6e711991d0e1f683eb0a821d0c0e0459d871642aa122c2450b3a1bb444b459d91ae091429d900f0a9615cc378859d0fee3eac0a3886c8fef0fb41f588cd0fee206c2ae87630fb220b23fbc7eb109e157425087f68b3b235c12286f10a76403c2b9854b0a920fb41f590250b3a1d8c37f87d90fd6233429d900f0a96206c416d0bb0c4644a4436481ba01a20b22cec55d0ab2167440d91ff2252398c0a680cf1c6909162c288d7048a0fb41f588dd10f221cc3f5873b0ec6437439787d9233a21444599013098621d4830873f104d214675a88bd09d648423d0c095033916768f8881a8b370ed42ce859b0fd61cec3be90dd03821e848554245848a2144460887d8a761432428c24510fa220c413906110a21614444485190a222b2444c3e707da0fac2ac87750f2e131c348887490fb091443e88839d6a22f243ec55d07da0fac43683b50b0a21e42a0873b0e6e070c893821101b620240558095022521b61f683eb1166225c3768585119a23748ad87eb201921462b28eb28f3711b4285475387da0fac2a0871125fd09162c083ed07d20fac46b887d110a21e43a9879b09ea13cc0ac86b110e615043ba87370f2e14ec122886d104d09161f383ed20c221d412288b30d22131a122ce39028e0f7442c819f033a0ddc1ba834506ba01c41a188510412079c122487391ae15742ac882710e622ca43cc8d707da0fac43c487d91ae16041f683e907d6058427a879b10f3456c42788b30aba209c439d0fd10961bc2436c3e707d2338c66c873f089a04a40ce4077876e09a41c3807690c309bc1bb82d1052e37d4022801c90af0f2c10a82bb103e0dfc1a28a2c88830b2c220484f87d60fb437f484b87fa14e42b3814720d2077c78d84af095a078c06080850c0e118a420c56722f6373409487e323aa3c6a41ecccd19a2109c66748338716446c8ce47af80ce1eba418c5a71e6a02a2412c1370b4d205e57f8b750d222e4a40ac58b02fe0732408c16f211e066c07480ed0a15203e31f8e1a900f4ca43d947aba2c22bd23a2c04924691c9e2ac83490d5b0b1c7dc465f81e20af22cac5451fdd0006000859480230004008462f800243e2042c001010917a600085e88c0b00047f945a78002169a2d7c0010b5d172e0008f06827b000409e45bf80023a0a2dec00119f905fe000817e853f000414f41538002054a2ddc0011bc516de0008d9a8b63000431745a980022d9a0c0c0010301142e0008ac289a7000455641e3800228120f0c00113d504fe000813e83bb000446f41b1800233c203ac0010f55015e00085bc804b0004285401d8002009200bc0571d8d003e2b085970a96439c0668ffb0e9100060008727000208bc2d885a9001e07840ee801d00ea005c85a86171b4a078c26980d90362116423f44d38b6216a4000822f002e185c04a81b083c701d42d485bb03c607741d1814520be438c8f0407589a601d444a44d387c2212a0efd1290a9a47fa0d9c1e7205901d603a81b18002077c0ee8ca5196208cc5da40b1836206cc1ba8543039901d61e98001045e0d9c1888605000208bc2d885a903be077404a86171cd9005e00081dd03be39b2000c0b1002e000403a82a18b1e1bca095c3c11b8100862048d888003000442780b1118a15940108375036a04ac0e3c1971e1904ae0ef81dd04b6065478640218b16077c0ee81cd1d1246b40c7825a802f02c400b8020806f033408d4001816201d400086f10043071c26940018162000400bc3ab0b5216ec80f905f0d56468a000c84f016220f405885b10b5216ec35388d51992000444f8ccb23061b12000c0b100ea005c18885a90b761a9c6648841112a172c1c583db0002215c01b8021100d00060ef8cb10bce077465285c90cd202c413d83a700024c0c2df8677198500860ee877b0efa36cc6dd80cd10f2045c94a80db2105005e44185b10b761b1c66585a90d4e077c00b8021054204ac37981850a7f159482942a18b5216ec353889f1082460c46d91d9117504ae65c831f191501d66ce80748163213c2db85b10b52077c2dd81dd016201d4694839b106202ac9818623109630841e483e104ba19dc4088e8b102a39f440b82a3229221b2058c0b1109e1ab444a812b054241e461442a1825620c432f800f003a02ac06c874501260d1408c882501b60a8499183d90a7e1dec6d981c310810a862b182a08d5b2254058884f0d5a1d1461486f28d5b2094407834503ba0e244628557106623549918de90d5a041442b4833918a232c4038557264602ac83c480f86ba220a150c6e70541202e2c587ff8a6e4d9a058c0b10ffe202c1d883b71111202e03a887d077a226a3ffc075006e1ffc1db85cb183a202c40747ff8ffe226c1e183c11066202c43040b1909e02c41d78e2c816322541db83af1062) (ReplayFast.packedGroup 6 0x437245bc38b05c642aa459c2e31f11229e0b381371bed0ba66f282e8911b0e3c0d6429d853a2e32427c5a51e2120b602e8184853b0a7443f86ed170e12844a2480d9c124aaa14ec87f128a20345a4838b105a0a7441d888c853b15741c5858b079e3f1c0e781cd109e03cc14f8dd50e6a1f141ed868b0c461df439893050e7e02ac09488a710f20a7454a48a78a6e101426f482d969221fc40688a7128a2e3c50b92ff105a1dea453c58b079e073c0e680f3053e4a644db480d969220343bd87e715aa3ef45c7489b86ea44ba448c0ab1ffd21e643c8afc911b217c1ed41d18c1a07448544805876e2012445c3ff08fd1e963d28edc910b193409548839c02404a43fc7a9170921e63488b6e8f53127c4a247018e021ea243ac539108121ce765909090c70ffc0274861902e1aa4664485f8ef636cc50b83b5224e285a428c58323f5213e1db83b11651211e0f88da49087049c00e483b876a285a3e3c6631026331a315c62b0f4b1f1c3d248359f7a26ea391cfbd1715000e001872283af000c0eb40078006001a37cc0030df11e9600187a48f53000c3d4459f8006167a3d3c0030f4d1c0600187008df7000c37d482d9b664dc45c74329878e0e6c13783291bf91cf67308ad483fb0f3c31f83a104de07f47b7913b01aa16a48be873c904f116c2fc8f04901b393c97f8ad8900b0ecc56c48038b764822400c2c706451ff62ab89b88b7320b436a4107820e16e23fdc37717a51fe6821822500d21e42396c7e723651c261e79141039a059c2dd45b18b6221822cdc3b71b4240122a0c3b7070e0fd66d08fbc816f01540718731016d0fb61da92f31cc10fae3458eee816f000c1cb855d0e7e06b408e802f016d0c761e18db30fce0c743b943e983fe3e7c77a435585960d54516429da2ea0a746ec400587fe424a001c8dd07da0fac1f48005213e1fac001820f8e76227a001c003041e43ec421420f87ea083c001800507d2155c1f683eb0af23cec28d85410e6e210c45e8879110a0d6c0b78c3b033e209c43a43f5841e0fa42bc80050aae0fb41f58f3b0a361c243f185410e6e235c1cb880d0422373436b812901561a2c3118ff0841f000c1f48579000a155c1f683eb213e3cec39d87eb0ff243ec44f88428007083c1fa884307d20fb41f58005213e1fac9b685570af23cec1c4883b00061cb42cd43f587d200141f683eb213e1cec3f5889f1069083e00283e90aae0fb41f585791e76146c2a08737213e1df43fd816f041e44d41fa800507d2155c423420f87d2083c24f8800841f0fa400283ed07d6427c3be8389041d1fee1f48579000a155c1f683eb213e3cec28d85410e6e1df4427849f092e20043fe880307120edc1ec8d9910f20d2c1a28129100a1fec0b89250909f0fa4002855710a2125c427885f10fe03c49ca484f87d200142ab849710a221e44278863215e2242427c00507d2155c43c83bd07da0fac2bc8f3b0a36150439b909f0efa0e241ec8d99068a04a49c48873033d211e42888628a8300141f4855707da0fac2bc8540904f04a499b480d800a0fb41f5888290130e240b08581217109161da9322800b091400288c687cf0f242c688df1ae90746046923d010600720c0c58d030207420a1cde5184d0016413849f000902c62098752800b23742bc8143000a0f9c40488b7101a154c291851d114e23040588095108e213c39d80cd0226036c7534809a0ba20222edc3ab1136176c470823c907305d470a87538182034c00e47438b9e17346d64143800a407c46b400582862372001c00500060fb41f583b50ec61d0c3bd816506320f620a1c3e702861d4a3fcc8bd0a3a22ca3a9c8bd0a4214743fc8753111622323a9c5790aaa1d4a3fcc5550af222f441d8839019a127c3fc483b87da0fac7d8883a911b388478f81471119222e06080d30a360a7c45990fd07ba051c4458375209e47fa451cbeb019a15bc4514839a0ea20e2451d299026e228a41dc3c3117520e641d851d1071050e2bc855507da0fac0a183dd23060e0c3458ff70da9050e4598f4b0af215541f683eb0ec6050a4f5c1451ed240e42d3817500fa06720a1c7d9202621d2058c0b1211a050c09b88308b370fb41f586ff0b352336134812a87cf23741f483e70aaa15e446640b182e2422c84680b106f60dd407681b52586169a44dc04b1e2a3fe46d643e7904e226c46e83e90af204a4413814707ce22ca470c4771b59237e00881cc91b74624418829f0391228e0db837510620724801816d11460a7a418c0ed1061222684788d5106303a400e456b879e16ec0e443e787ce0fb41f58553111105e646a83cd0ad607240e781790a96169c41888ca91ab03b484348cd87da0fac79d48cb827e3b9a451c54b1061145e030931b0a2d0fa6463824587d21bb412288a30932233244fd03f112f124475348838e7e157479943e987d2225a429cdbb0e621cfc4298dcc8eeb162479f43f38a16007420284da87d3237444f83ed07e6146c1f48beb20ba436409488d7074621d4265888287d30fcc28d83e707da0fa41f588270a62220c45e855b0afe1dd43cb870d0992131c27a84f3025204cc34581590d621aec43a888505960d5c99343f3913e158474488430b0e0edc12288a307da0fac24c88cd0dce235c1c5800f104e15743b187430e5e1dec0ac83f30355003e94c800e918b)) (q (ReplayFast.packedGroup 6 0x8fe11f834e99bf08fc6df4351847e0d42535c0db02551b761d4863d0db927a61d983b7076a27a24fbc557071222024d1c49d1345243655188f38766473a407c985242a262a406c3870fb508f61038049008a08f22e0cc65197a330c2e08cc08b632e8c6f28a6a86db4c3c0d6424986da27dc1e3826f093e0e6c12490fb101e030c9098675101a0d6c2d88cdf1d0a2f1c7888cb5121a46fc47945b184de16c2406d0fb101e09bc1e392130cea03541cd863f052e40d44068e751d0a0ad45e38fc9040a16947f0480d901e03541cd826f0c7e0a5c81a83c719be382c1c092af23c509261b689f717de27dc1b6858f206a43ec7dc82491cea0f1c137839b1c362034909502d813218447e4500d9236039c4814de19bc224020c0d04303013aee966867723793786073891893ef127c1b690fb1bc11c6e38d8ebb066214520c1c64f198d06060c189f70301402e3269380a00712744a44ffb8d8249ca7fbc7430c25100e2b3840309b5024604883ff08bd3fd656f865717311b1e36385149fe7038406f89e69fe3104430a4fef91a20a527f1c60d00493f8613792aa9f930d941314e919f72386a2d8c21d0b620e02705c26f1c16085c7e485a884933a4466f85f7206a09bc1cd86ef1c0e3ee47048df124ea386c14b86ab1f2a49dc1b2821701860924296850b1fa728140d04fc9a4d6306a7bcc21f1ef13ee631f919a8b630b4c10f85b08a33436c28c4fb1843a337a7d7c50b03490bb61768294882310442f6851489ff150c27f4f8786fe049c46848d38c8a234c6f84f8188c211742e88e6e9eff17b4770461b8b4a186a7bdc29b0cf209cc9ab4181830646dc0c04f798d860cfa363c4b10d8d3dde35385ad23793dce2fc924c807b010401e84da9ed715542ab89c89e7f0dfc139833d1e6b1b04012468989621a22749ce930a2101be209806e9e6738fc7d0833e8d131b043444d1f9a12347c11a8d4a9e37037c07089e89a6734cc6a582391a3d3c46032805b04c5172e1e4858d039a172c05384fa98d709bc1cd8fe31c351eb639d8db30e6236ec3d887ac898b31ac67984c519b10b5e1e3839b1d22337c16b8e091c0e3b2446742d7878e09bc8f18e91002a0b5a763d26b0c651a1e34383809bcb0e441c789a6989b0e5c626436d86da32e624f8932989b1fac9a787f093c715a4626454d81be03844f1436d86da127c76383a11b3a163c78486f32616309457a81fb015605ec990856d018644cc2a68f112149153699c85910f661cc498288ec882b1514887436d9e120db428d8d9d093e3b1c2c786f3197214cc6f8869f0d3215b4985863f0a3616348468171082a3cfc8ed86b10a990db67848ec71b3a127c2c786f306da378265cd33919710db66f886990ada4c2c84b81711bca3cfc358851506da3ccc79a4de5a14a3ccc66686b112163c6c1a5892a9bc32404613cc2712991056299863f09fa379420a846d01f6378279fd33920fa2532799c17118420db431f91a509023ccc6f04f359be21a7c31f8de5082a37848ed80fb080e030c70e4de19ed20e847348c1b06fa37826f2c63f004a391c0048de49e67030c07d4f1b91da2534851936c9e2b17e42f684609e233da438349fb876e0ec44fd4f0d8bde1452783c56d0b7d3bd66cf8e4e9dcf26ac29189b09d8f127c4998e8f1dea163c7738f071dea127c7478ec712953c1e24f8d9d11d93bd677a8d9d093e15dc77588ed12020ed449f922d0e5e36cc3f381c32416253277acd9d093e3bac4768ef5093a24fc916872f12921f9c34189191f7a253277ac8ed1b3624fa775c49f12453b9e26986f49dbb404c4e44ec7a3e646542954e8f893e3a2e24b893c9d07154c4d84a2d945a288a73ec5550aae269a710c5570aa62672700c40501aa11fa579cb4515e648b44d4454d9b8a14642a692e49bef04cc3e14d29961234a45bf489d82e2163444e8eb09bcb101c6c94de39c0a2da26ecc93f1b8348b44764d29a45a272a4a1cd291285346e06a925d1a35368628584dc9b3738144a54d2991e2249c702894e99fb12c43194cf1976e010441e4c1b9836030c00e4ccd86c6440a65cc9331202246461fc0e7051530a65778b570d222d0a613c0231231308e1db87b1231e1ee2610c5451ee530764919013127d190e49f894b0d22248a319c6430c66009260dcc1b003925062aa85531281306e4688e58970705dc00f4b67870a221a502c1751409034605f80d095eb18f46fa4ad985a24a220e7cdad0c7a1bd20bdc58d079e073c0e6817b0b752b0e29991a4955b05d47f04a2d94261a444f84a0582d60072452c8a520251c1e299801d010a41922cfc7070b3d238614e87c7128a1ba437588e08ee30b4c3b848bd8f8e411c14e87c70dd21bac4a28b850d92332c25288bc937316a415d48e1893e12845c1487f842a0d7493947c7853a21fc37387c690bf087c60d47c7970e1f1c5a489b70712368c5c7483b87fa14d422e47c7969225143e3883b1b3a217a3e3c87f053a235c3e348df81be0bd246bc3cf187d1e6e8b2912903be2b5c3cd485f90be235a341cdf1184a17741d4863b1bea011413781fd079e3ddc94490e90d0616a446ec20d0049235e8e78a9485bb1d541c283b304d20b7494840d181a200720f5c1e903d61c02003c1650e56001a463c3b7184523063e582ba85af382416b48bd97163eec59148bba272) (ReplayFast.packedGroup 6 0x49a097ca9d030204bc1d2872d0ed60c767b4908d1062021c064811a830306043748b4f06461fd450e84e5030204bc31d90ed10ca2dd45ca8393103e230c18e8ada903f04bc0c083a523461a6434f863b0b52188433c8f070c1217c48b6881e863b0e4c13488f30ef60c745f34865972a0604097863b21da0d5c0bb8de710ca008c5654865830204bc1ab81771bce0c442728b95004621926f3c3a523461a6434f863b0b523de43108f0690cb0edc1c988651ac30f6c5f3c55b07261dec3be8db30e623a9c90893050356015405a80af000d1fd65ca8a1d0fea406c86e87f10e8246523fac12f06ae2e541db802315b60dbc8704323864604ba396c2cb211e05bc46a835701d245cc267c19b054b024c90741db871a09a45f3412f953a2bfc0c086e9169e1cb43fa925703b6060431d84cf06ce379c6d482a5226a35840ac8a370cbe295c0978a4e854b1b2492982a520364a946894da98a5a12ac269918e854b0e3456e8b2f14ae09a416382a4899f18ec04992b920f203a407680c90a1625cc14f9189033a066c1bb837b235a468c26784fe8e5b2d3c3fa9257071a076c80f81811b5226fc5968a1d172a20247c48f51170a1dec296872c9ea33e243bd87e71b66161c141885b1b7e1ac480d8219042e056429684d31ea136a63fa8b2d15b601dc5ca47f583b606043fa816f11aa1a4c4b9c56912e51fd60c081db071a15a46d48b4f143a2b6c5ca85870c761fd48cd8dbf103e056410e86930f01379e751927a90af03ac84e47f581260d7410a923d2152096c3c0860d0012081a349c2d102763fa20edc1810dd2076a141c6931f11076e5a7828324ae41744df8b75172a076c3fa428385062bfa22ac3cb01260d7410a90a910ae3fec30685a885070a0c22a937f15b51156141905d169e0e3450f8b95137e28745ba8adb03b6161c2ad93370e5e1cc4372877d23360f52141c1811b52423c0b78dc9212e18ec7ff84ff0156043c751845505062d3a22ac35d0306099422a853c9b5336a45ca4b7396e616ba6d4cc95143932de89d922c92e718ec3c046e5878636cc3f38ea72422036c0ac905b0dca379a3c0c5af233906060c08b908cbf28cc1638a36864f025429c81a484ef413c3f5414b833e068c09d814b00fa007413a917a8307024c6e7418192e6060c3c083c91b5209dc3b590af0302198c5968327196e45ac56d43278c96193c56e427783063e144b941838ada1e044b9839f030639fc85780f1226a1dac1939011066209dc814865f0cba17ac7368a548307198c0c1864b198d060e0c18adc8ed71dac5ca4781953a28748d38781206a25ca8d3d1a712e60e7c824856d20522bfc94d8a54a29f14e48a74973969e25cc5c851b183ce27428d3c781143940be751902f0905469629c83fd2125467623f8481080a11b400e5073843e3bb24b9d05d12e6368c5ca42dd812641ca0d4c73105ba06a2003c12d000d466e1e990d6a32b2cb48888b84a2f704ec28585af1cb1435e8bd8afe8f031d8456d46418c823c1a142c26911e61e041425027847a09926f3c3cb1bcd08f61d58571204e08f241bd0d704e61a6441b5179812a45e28c7c89d2119187e1bf82cf0c3d1dae364901b19950c8e82f89be854b082c1b9875d0ed60a9419180db211a47425f3c65717cd460e074809322e6066a408c3cd17a52036049835d10210a0e134838522f620343be8755254a0a0a535cdc9211e15cc5354d0d83ce34328c0c3b7254542e6163834725411cb639690b8896f0e2425b5175a12a395a742c215247a3a141ae9174a2fb01f400e517ba53e29528bac0ef01d64aec00e51738272052400e516f8e7244420edcaff02662dd20ecc1d903b61dca7dac1291f6945a60fd801ca2c302ac04b4c9584d2161c64a506f8afa41ba8abc129024d452632692b4992b195c073812a8813102464a51418abe13726efc3971bbd44ee1db9168a26f157439a4ad995b2105a25bd22d069a12da40ec3b3068e0b1c40e880c80ef0d1c16380769b87370c80b5133868e2022179c2f3243544be6608cc3087a32f273dce47061e4b4256cc71d0b6d232e13783cb15b116de2fa8e3f0579103623185ef08b9000e08e8002881705643ba42c988161034380417f87824ccc3bb86b30d6e0b220bcc275003904fe46a817901d216dc465813f06ee03142d3817f1fd12ace13a8e7a94f329e44798ab28f4f0dfc1bc830885930b243d3511d85b64a42193c3c5064e4d9288dc6bb0e05444e97a8b1092fb3ea47de897ca21f16443d891038fce43e655e8fbd16b143de7d489f8a1d3195c4f350e18ef6473a86fc1f704c9025e04b811a8033006439750db8cb647d2865c21504c142e63f38db32422216c0ac91a69cf70f2c73d422184420af27cac0eb01de00726f3c2151bce3e5285bd06713a9428e1c38950a1331274581508393aa079c4ef42a78772082c15350699f7a2892832c159267d28ae1058a2aa09f0f049594e939d26143a826ce6112c140360f091569e373c6c80648098776202238dc71b236924ee24f893a86030c048eb487f879621fa821c51d21ed20e60b58838902b0f3440a4fe1870e368a42cc4e510b137961c28de493f70ed44fd4af587522bd2788c24911c1145e22685169d0b09bc7ca42ed9bfa09bc1e3839b05d9382e2c1909890bb0e2442e4dbf876a42e21a7c39726a1))) (q (q (ReplayFast.packedGroup 6 0x45c7e6811a83f728041d291a30c7643b48578a25217a3f2c4268f5104e20c0c0fd82fd012a14cc7e950bd8a82277a857c49f1201428e7328bf52145421e2ab855312b11ff62aa87fca0cb1fac7de4a158aaa154c50a4f8d8c4e0e548a448cd8c9a233273bc49d00462e62073c0e7216137d62b38dde989b225c5534ac1812a046a4f5d389012a04a483281a2915314742918ac08bcb37e41bd8f8506c20e640a290871f1a133c04985e50231225e4f5839911521b44153858f13ce37d444b8df906fa3f2c37748979bea0d841cc8897159a159c0a68f851bf239441bd852d09560c146e580931ced225e85789870af60d841cc8c4d1bf22b941bd903f1fae1cec44b50afa04a37d2152c2a51b95421e1b08399028a4d4c26780b9018a28127dcc0030385298e299938893d70a9c4f38abd115227ac4c3828f0a36298c56688411e77125c5624a638af60ed44f5898707160d3c1ed49eb93d6438c56649eb851e146c28e8ad513d637d2001c055000606aa454c8a915c61ba442348a9854e211c45489e715c6298c56a851d159a30ec57291d9155d298e55e89e913c615ec28d8acd15ca148c5628df520be02544c38a63155e0d5c0bb81a102523664754cea90e5d298e82f898715ca27a4775877b215a473c1a58a63106e28ba775c57b1d5336cc3f381c3092240fa46dc4951e75001e1c9932b015e06ac017800691530a9c4f38ae3157a0ed482f857b17ea261a423c49d15bd1fee24a906e8f2312744c2428f8aaa3aa2146c28f051a11fa392c35b02de3cf4382880d06ee22a2191c7ed0d761c3470542a786460a9c5538fe715790c762d69226854f0c7458482a7210e3bac1e4858f0f220e6c067872507c91e4618e8eeb054e421c7de87ef0ebe2c0c53483c90b1e0aac06d879102ce05b42d79365031a0442392c6ef1f7237c43929340854f3bac18e8fdb210e0c741538b0886e71fec79e42a7863a29a418e8eeb204a263c7de87eb0e62155c1e083c90b1e09a41c98373058a211c153835b17a5211e87d83c906ca4ae483c80e90156032446d829f108d0a9e7de87ef0ebe195c57482a7146942a603e80ed023142765f9884d04a7094c7f65087863a0c8c5774eeb863a3baa838d1dd0f2141760329086a0b71ecc821503183f24562752cf6717650c761918ea51fce0c7280dc49d17150c7618e8b589fd32d242908b3a863b3e1c18e86c92226332a7eecd211f522c3a705c557094e14747054ea586463f9c65c4e0b9c1613ca6f3c51d21091b3e78a86ce92eb14744d8479f8d76265a329cea512e918a635d892a87cf34844e141b78ade1e7c1f381b682ff36ec398839704221cfc36b80ab0252188c7ee411f878209a41c9855721ca3fac99988b50f621ecc3dc86530d7618a43b9873126e605fc08f81aa8c57171431543239bce0c8c5534de79e520c8c6f38fdb161215045344fdb819e41e45f94f51819e18fc97e884c8e5b2abc42c8ae486471cb46f38f5d06463e1c728cae515aa21645574323864605c472880870292146c57289871ea2066a269c4d315c53ebe24487889f0f0f34165908f06ae05bc5e988d523053dee2a089789ea30d1472d488b8b5e222a79fc5af02351cb66f38c8f1e520a6c3968f2987a63c22396c72d20be0ecc31d8f2925e243b42ab85771cca146c72892ea8e5b0e94396905f0c7643b467d83b30a8229d432b88591fd62a5428d8e509e5341744e5483592fa20d214dc0cf074218fc14d4f0784e23962728c32302923942741d079240539461918171010e06726f3cde71beb127c48c4de79dd6127c6478de7122215044a64de787a609243e3857520be379c1d98bf511d9379e1e987c70b1e14847a491bb127934ae99c8bf51cca0e1c4724d1980763a82682c3a50d42486267dc5571d05323e1e982a0981b2dfc4e590ef15451e765509091139113de35d8fa90f3a13da3bcc779208525ee4bd8fa912d52a964e68aa52122253a5fac557191d1e9630e87a497e7033c31f8cfb10992f9e2968fae864b0b1c1dc9291064909fe2ae90e11bd209fc99143f38ace0fca5ecc5e90d2616ba5e7c52d2191210e043819310852b2e755902e85d7404c348813305d508ee0b49258846b08d45e78d1904763412527c81f17e5276e1bb8f2893a30ddc093423593a208d41208bd893a334ac1198c0c903f10dc221844517e917764ed91b113d9022e00590bc8103022c040801c840b219c1be83a907c901fe1d480cf0c8a37d46f8884d1f960dfc1be82711eda013403f8d231eb2081408d81171f060204080407f87523f2c13880cf0c8a37d408d811700fe0402183c0c7224909ce4548338840b0ea435090ed20e20c1a097c12f07522e5440f863d019e37c44268fcb1bea0df41398f6d040a4c2c8e381e105fa3e0c3038f451ef619242fb85f51ca20a6c04a811508c232d406d8533146e27448188a4e840b207c097884d0c7a3db402680cf1be2177483c820491870df41bf835d0671211e0d78129033e066c04a853c84470df41ab81771ed24bec79f822311a10bfe0d182ff03390a6e14c829b03f60df4138829f039a07242a480ed22e63e1a41bc63d108e024c1b188371fb5219616382e4903f1bd40978645019e0a646f88f570e4b1c9408d47f58b42381c8a54323a11a3da44184181853e15142a181cd03960dec07688310b7a) (ReplayFast.packedGroup 6 0xd141da84d50a36127c488838707b236fc3be81590e620674094903889ab0ed42bd849f1a5500a6014830d13c6417c09c8361068a0fbc84389128883127c476430d82720d84150414987de42ba014c13906ae0d841a283ef0f8e05241d2905f0052146c22084d5029a43b43508569033a137c26e86030bae12bc186818506f646bc30f44d58a3a25d49628809163911064ae8557122500a682f83610f8e0d5c1a28029088111ee2ba816125e236fa014c6a1029a12e436882d9199233046328bb5032200a4642811d026a13543e68598888315d4220847b1c42164434fc7b11b664444588447b8aea0ed423d836913ee1e0c3bc89928883421c2c887b90e220da447d414982720d841ab834507de1f1c34f814921c63dac48984411971244e4ae890114023dd44ef48fb93b24c0447c447ba22236cc3bd8368888315d424f892b12260bc60b08dbe82930a742c78149093e3d220a4c149093e25020a4c575029216443d887b91b661c4488890311621052650a85910f721c448188a0082730fbc2c782f10346069409c81490d3e21dc1d284cf088205d423d822b0b4217c48a98eac8d7f1afc11585f108c121de4de86f28d474bac976851d23b22c7228cc6bf0d4608aa267c2cb0e3e2acc8b94441830a3dc40348ea48607018c8fe42f185e20c0c7db853312750c0e17883cb1bf23c22178c2f10316056428d89bd0882402c2998175099e0fbc4de82a120be0c0c90286750c2e17c45d982bd25623d9a181cead196a2e0411585a1040601149588109267224bc47d89fb17890bc60cd8149137a1104150900b0a66133c1d282f10cea3d9c5d985f117a24be430b42f19d5a32d4181915305e21afc8aa85a50a8a150c28c4441937a0fbc165871f05420e94559917308821b6434c85a907961a0410f88769def4b8c27f8ef6a06340c41b44f719d5a32d40348185045600347b850399b3223b2818cbc906960a3c59a43ef87de40c40bcd13502da059c9bf80f1079e021c0498178a0630fbc7dcd13502da059c07885af02213a6e2d7903c8f3b1e744a543ef879e3ee4165816f07de0d5c38f8e9b043e422c6e4908f0a9203cc8b9819b024e15ac01f8eed06152e067568cb50c061afc6b24b1f963e3ea45c0500d8a66023c0d04fb99f720f3c845900b9d921f1a7dcc3cf1bf13ede4708ec99d92127c4954ec990b22782433c26f10cd236e2c887b11b660f0c7f587031d4e484427788da9cbf1b2c7934c37a16229be06d80ba90c704a4363415593221b1c53740818152020408a80ef10c60072054c27501d611b405e80a8811316bc00e840502aa022496e46a38bf6145210bc263042e1a8c131801d1cf2397c10c8ec9186e12d480646418b42168c3204e939b26197273bc90b14c203fc4ea447b9d4a32d20f1c56726864d1423d84ad03c539ae7228ed09c3b10bc6be4d21839207347508ffe919f3ffc02384fe8d47022486f45eb857a0ae42f58c3682a7436c1d187fd05720afc32c88cf0d46054a606c6b11c1505e60bc91e28443196c110490790b226623fec37f206230da34fc49f121516fe1d2863b234615b434f86990b52188433c86090b7d1b1e1c98557035517963e582bc8b7b3e0415e44cf8b1e127c7358906840b1b1c28840cb981a253205dc3a50c76468c34f86990b52188415e86790be20782037cd21040a01bc1cc82a7099e3c44374836101961ff450d83e5171a0dec1d78a17136e3f5c39d87b30382070c2c8815901b6146c0d18117033e01f405d85bc899f3484102806f07320a9c1b086e9053a37e45c68a1b06f60ebc50b85e5136e3f5c39d81c10386056406d84cf027230fa690c205141f12745c349dd8726155c2bd864d1a4220bc8d087eb058a05643988fb7099d271e3088460854b12744e3420580de313410289dd141e37e41bd8361018a1ba47b483bf073220dc86482a51a4e30fc06d90b1004609c261fc119022e01f42d74a0f989a081401189e1893e25324eec2051cee31324b0c58f0ddd169e2918b64818b3da40a29039017203142d38a0500fa066a47acb9921122a7a102c06f189a0a9c10242a58a5a053415248d3810e45f2102d0af06c20e647a582050dd20f941bd88371446125c507895723a63ef241bc533106d0c1e36886ee840b163c3778361040a0d84183851b106e234624e8497141120de5318095158204643d6c01103450c1e7a589e3210e15dc2c887b10f661f9c39887ad060e4cac1c980ab035604a41b08a6313c60e641f2837b099e0c141848f830db638742368a05219a021c08847ad87ce25821a7c49f11e90c1e4ee900b13c10bf62bb85910f621f9c834428d871215ec1d988f321c21df41a78db30e623ee46cb41fb8f9e3a4a065c0cb1e2101fe1cb87ac80df01bc0fd8f09189a0a9c89d807f05190a661df80e6851b36d45c6407f8f8e01fc486427196fe148c5b5406fa27607ec7848c4d0b1e01bc3794223829a14b48e2406f8b1e0e9431d856d1a0a468c34f8f691ba6452c61f851b121a3c447e580cf106e0a6418388d104e20a3411188d3236a3e0c17e8a0500fa4b2c037490d804639846d9877b1219452e2ab8553004626d28a4c09f003944ee0fd8c4d224b008c5ac50c986fa0dd47e58f1083f73c2462682a703f542f60678ac11ea107ee0fd8a169fa715542ab895e83f707ec6478a009f9b)) (q (ReplayFast.packedGroup 6 0x269210cc51b03db21047f44135a3763fa2057c1ad035602d40578081023b070c0e08055023a04d439086f910f60584447415382a607b20fcc14d0e621cdc3be87e525c221a41a2813883c312745cb41b98382054e6d981c303b2000a017c58f005d02761da809c829f0d8c1658215247a1c7c954801d01d64432040c3bb162100be81a86f4805302ec003814d00520d8c0dc814f010200bc45e81f902a607842aa828b154107861da857b0b22148410c824b03c20702125c51b02b24944616421990962a1a0a9c1f9076a053c01788bd000e00a404081b906c602ec2bd87b10f661ee46d98dbb0e2244440e180db0d923a1c0a9837b1fbe1a2c434882114ed07e60a7802f000e43f40dc80bb0af607e410c855516ad0866497859083f3053c01788bd000e00a404090fd0d3d00be003814f00520d8c296802e829f02ec6478029017615ec00383710432053c73e928b1fd216420a7c0bb04320a74014814f0aaa155c4e6835523b226620a7c1b9078e0e6405d8219053a0ce401483630af6001c0a6814f0e5e1f643ce932d072a1a2c36b91c906121e9c31181f9059e16a433c824b0575053e1b1814d1b66053c17a9111166d086665c80bb1ed6001c255852d067205341d185bf0fb208622dfc02906c6001c0a6814f13c10e8e05d83a30e5e1e721d1c02906c6001c05d814d029e127c4a74371867200a405d857b0f621ecc6d987311b760dc414e911105ea2c4401483630176001c0a6814f0b7e0e8a17ac36305e90e8e01483630176001c0a68399029e2a94996868b1f9e266c848892c86e31ecc39887b11b660ce40148363017615ec003814d0746053c1b885bf8aaa2a921d1cbb30a5a0d8c0a6819f02b2070490883bb16250dc600384ab0a5a1ecc6dd87310f6200a41b180bb029a053c552821987d64cb20a7c3c707321f9c6d98e4310b608640a74339893e244217ac2cb0796085491e871f06724aa400e815904ea0dc40df428b966a44440f0cdb30ef620820dcc0bb12c1053e3fe869b0f4d05162c78d048177001c4f18c3b01761ba480540bb800e46ec49d409d8f721c448e7408186c60e8c165923d15661c7c0a7801c803f06940cd851b25bd001e0038f5d003e00a47b282a0805f3da40a283a3210215bc0dc80c10ea6281404181a0803f417c003c3ef000e277c003801f118e3da428d89d905ea1ba44a080bb1221007e17a800713b225dc2bd85570b221ee438887b30e621ec46d986e9074a00bc5408d971b3242b4040815902520d1400f8a74805f15ec2ab85910f661cc43d88db30dd21394540828b1b2e3664982808100aa0474017809d03c10bd60038271893a2a7a0f0c1650e52215437d40818712308c5514007800e09c404083ef000e421c4ec82f50b7e146c1f782f525da3da434089fb0e6a240405dc3a50c7619042b691a301761a6407785a90b5e188433c848103c217bc7bf4681874a0d5c267915d0d320b2c36c83cb02ee3de434045bf87de0e9431d864123461a642d4862103c21de450d85910b7e1ecc16583570e3e133c5598f37043e1cc4437932b1c9a02ac23f4779874a468c32086990b5218840f08577101216fe37489fb13ee16fc5e442f58dd22802138c3ef12b9020679483ef0ef2001e040800704e2276417a85bf00510bd64a88f6911163b9a138c007136202040038271076a0e1c2bd85531e1622043d883451396308c1b7899684e3276437489a4800f001c50a83b507262dfc1388b1d05960d5c1e58e9718a109c650a800705ea2dfa003ca15076a0e4c04089d904e2001c28d851d0a460bd43e688b91ac11f3608387fb07260e94537835702ee115426787cd034129be7b4888b162d1fee014835512550bd61c983ef0622169c3bd82f4800f0ed41c985570af616441458feb178a1ec43d98c2300aa1cc49b987fb000d09c60838a6f25d609c461b894c94df155c537828a803f0b2c1e5915d003e41cc19c4a15942a276404086e917064b249628cb9186f3da4445c63b017602a4077888b00392e0e1e18557186d28564ec80810dd22d62404c6c31705020650a808113863f844e545a7876a3baa040c081029312745bc4081942a27641d2849d1a563a9428d851d0b4e2e645c3808116620b2c1ab83cb02ee0524267900d23f102067b480950aae0ed41c38eeb0e5e1dec9959319215602ac09483450696068404080a910122962752c557076a0e1c2bd859111021ec41a28b9918460dbc5984d2b820e25225e8c57b0b221ec46d98bc524220eec5904a15893a28525d9c3cb02912e0681a8b56942b40d45a949d98b1e40d4379480983ee281217ac9fb07b5052610a92fa805300a440483a50f9a05244f18fb68293202424f8993093e0fbc014880920be0524480857b074a1f3449583bb1216429499c92cf1ed2021413a88ed12660d2c99182f50156036c72c4149893e20240a489938dd2400a0a4c49f267205242bd85910f721c444888821126525464ba89b6918f231c54a494192ee041c54047cd85960d5c3e64809893e323c404492fa1fa212c7f4491392ee2a8453a916f1b9923ee2aa855712f1231e28e8a8e901340d4499461f9b7605fc345861e8f9b133c907478387de1de681a8a008c3f373499689508b330ed41ed84d5a3561dea186c8c7144904e63459162805304e41b08cb9005215ec186905f0272) (q (ReplayFast.packedGroup 6 0x2ac08b80db023f047c09ac49d14fd047e82782ab161d047653d904f1615039e2bb8fdd200a1c8a071c49d16a902ee24e8aba816b268c15283b7016a1fbc3af87910cae127432940b587ce203a044c1791f7102064bd897080df07344678d2080530ef47af401f815230fc07785af20320072003c9cb132e058427b40038052438c040801f00520b64001806f0aea0a9c44b8fd3000e288c4ae8395011202d450083b30272399205ac2d9029a0d841938a0b0a42047c51240898aea054a040c02921c602042ab801f05b2000c153895c810300a4350801f05b20534001806f054e020428d852109be0ff4505400785b2007c003408185b2000c15380bb003f02240408f6b003d02068718028803f0b64001806f0102007c04488970052139405a80e31b6a092a071c3ed16ad02d616c800300de02042908089112e0efc014814d097215d40738134810300a487180b4803f022416c8003112e0efc014814d00de139415390fd07320d84071851b1ed6020400f819f012601f40a0931f241d0206044802905b243f4001806f01c63dac290851b0732225c1df814d097215d408e8fcf0d1604d404089c911da4cb439c9170826b2a844bb83970372373208ed0fd1ed6148428d811d088202061df84b90aea02041c9894b127a06e436b862303bd0476290891301cf2a1c345912281c700a487e80b581123dac0a2408985b2000c44b802900de30ec07380b501121484071811d11e61dec6d9911123762c5a08ec4e50269038e16c800300de00a461d81f914e902d616c802921c6039c87686230d420e940018897077e05342ab89a512ee09a44798387050a1dec3b981e52371022616c802921c6039c61d8003112e0efc25c806f0aea13948588591178a038c3d887b30f7205846d987310e220224479899102aa4cac05a811c811300a48718c3b011225aa073c0290b1e1ba41b090f506f64d92014c2d900060a9c01480e71e962572073c2d901ce07b4014800300de053c0a241ed8aa2349a0a7c4e51e9625420a2c2d9029d039e16c8003054e039c014905f12b9039e01482d90006225c073905f028a154c71083ed12dd051616c800300de1394014905f12a20512073c0030052417c67d82d900de225c1df80e7078a0b2c272895106c215d415385910f6236cc74b904c81cf13944a88cfb178a05844cb402985b2000c03784e5054e00a4976855701770bf444b40298052155c16c800300de15d42728897077e039c05d80890a36148428e8b7d115e2d7414692c506c227aa073c2d90006225c03784e50176022407383ed2589039e16c800300de022428e80e706ae02ec1d2802909ca225c3748b7913ba4baa0a7c003028b0a6444b40e785b2000c03784e5054e1a8c04440bb85b2000c03784e5118e022616c8003112e0efc2ab80e6810321cc8b8402985b2000c037857509ca0a9c01492ed0102277a014c2d90006225c037855709ca163c24f8f490531001e00182a713bd000e001800707de438c4ae80070176438c00183ef0aae05140148357029e088c5118a170c3e1ecc8728c150a360222014c1450052155c00390e300060fbc0f689f9142e0ec42ba8139214507b60018007029a0fbc295817f892e282a05dc0bb191e00a20a9c0810273146c2908a23011321045054081a10a2402014c7830007001c014814d01020ed4001808906ae053c0a98555051e375428d813882a730ec87189c88113000c040800721c602240a989b7132e25a41a5847a82a702240a280030102001c871814d0a5a12ac4e48555132e25a41a583eb106502260a2808102a60e1c00183b5000e00a48718089139215544db899702c244445e2873b0a3614846dd85b9135502262968f6902fe05d4054808882a7000c00390e312ed000e00180810052001c1da91cf03da1dec1098f2a828b051400340038102001c01490e3000630ec1ab814f02a5000e0018a75152a07e68ec8aa2800702040148f69000607b62ab83b50af6473c3bd877d1b661cc40e1930501b602ac08a80af810e01f4054801c80070b6400389e3095614b404083890aae0ed401490e30af612e40578d97038605640bf81ed03f2000a0f6c00713c62a820bfc093214d02be2ab873b1bea2a82040c00721c640d44d2800721c640d40408c3b1cfa085c111857b015e08640038c3b206a4c3c8718e7d06ae1ecc6dd86d50d1605fa057d03518762d5a040c00721c640d44d282d9206a15ec003855701022a040a28b57059e02bc0f68590815f2a041c985570af612e43d887b31b661cc405742cf8726155c014857b0a360a2e2c887b30e6236ec0d686d7015604143118e82828b40d40a240818aae0b6481a857b000e053425c852d0956278c987828b010206e41f586d483731f643f18db30e1e06e2145c9e31701085e00390e3206a26940038029206a0d8c540802f0af6155c145821716ae0b3c10cc2190b210b3e1c987b30e6236ec0d686d50dae02ac34586231d06472210bc14f01260d8c1d290ed21ea19cc33b86350d920dec42b82168517155c0038029206a0d8c049814f0af6053429684ab13c606840ac8b57010207046fa873a82a723ec5d183b50af60b640a684b90516164428d91630d162a8436a81f902a61f62145c8fb17460ed42bd87b10f6636cc3988d9703862a84001c8550005092e28d8fe91082) (ReplayFast.packedGroup 6 0x53c24f89931265053e28e811d054e15e42a983b7070a399208ed299023a059c401829e823b0f3c2b581cd026e229c2a489d081c72784065c8a3005102060018a688053127c0408029127d02060148081029e032c91687310f66410c3d490fb1971032e08e8579054e0f3c0d7815501c605bc06586b111c215e48218e251c1506be00190fb093e247a071c003093e038c4a2415580061f1c48f8de714c9047608e90fb093e24da08ec003023a1cc43d990430f51053e040802913c2053c1db857917e9053e1db85790712154c60f83db097a1dec3b187e71f5d0476916892721de29b2040c11d01020a9c2a980290aee053c0d790fb12a205542c887b31b76404c0a28213051e25e20d7c2991351055601480810aee154c0aa89510b221ec43f3883512fa260a0aacec91375053e2a988f111d6239c32b90fb12a24e0208ec0810052127c47888e50a82239a05dc35d20d902060149379010208643e340818aa64de4014895100063b2404089a50aa64de42bb83cf12a216440b784a70f621e643f380bb01961ac436f848d2581032e1ad92488177154c9bc857712a2164405ac7b30e6234a2040c977005215dc2c887b90e221ecc39880cb076e473a014c089054e02042ab838f017637240b783cd0ae600a41ad80b50a3616443d98731035604a40cd809306e502d61e681f8805302ec0408089005202d408e8ab514f609a432b8a6a823b0a9c1c78557159a37242b9816f0a82195c8fd9381069a146c0c18a28816b02ec6e48573212e0204044802915a22d141d980b48177020404482a7005202ec87d8b7f023a2c645458223159104760148b7f10b22c7205dc2a70176053c5a2811d1569053e1538155035e0d1c0a741af8af2422c1d7837b02e242342ab87c313ee04a428d904b055606720aacad11522207459040bb854e02ec5a28ab514f62cfc0ed8b0a817702ec5b88b19151601dc56440bb8176039c0a7ca710a822aa2073cfa91b3e2d9a05dd3310aee02d69758bf4810300a40448981136a25bc2a0814f133900a604482a7010248b439887b320861cbc3f385530006163c05a8029017605140d78154817743ec15380bb0dd206e205dd0fb093a1c8a05ac2a7245a1cc43d9877d0e5e1f9c702838f0aa602d484b82af01762af454180e716b50abe84583af02e2423484b82a716ce0f6453c83450af2405c87586b10a3631240d182ab810e20c205ac2a7245a1cc43d990430efa38141c785530aee164428d8523055620141ec80b5068a0d340b781830346025452042ab81762d2a05acb67155623cc5394081810202240a789868103022404080b5134a422c1d7909701120a9c1c28003054a0f643be89770e6234a42a08986854b0d1c4cb40b5933e260c4dd854112e1020604482a70aa6000c28e84a720861ec43d987b90fce1cc43ca8dbb0e22404c0408dc9211e23540b780db016a0a9431d89a7139a3dec4c342a58a96150c2a484ff09020fdc2d784c905a2455a040c4e5010225f457988f313150a664b6908912fd0a3e477908913110a36001898e850b0d1c8c04277a3d61f62125c0031611088e13b8fbc843343ec4db42178f3e272a071c575124e038c48e4213893e23c20dcc5770372085c28e8212842f22945c642138266129c26580e3166906e69758b8f0266129c2658b9c82ab00a404481b902a907e60b7818303462f4c04382d1111105561e4858f02aa07b61ad936482ab07b487d82a7093a05520f6c49d16f506e60148089054e43ec1e4813303da3724847835b02de150c0dc81f90a36060c0d18bd3010e0b4441841f9878215dc0fc84a710261b8c3f58dbb202612745c441f982a63ef20dcd0fb037107b6099857703720f040f6851d10261b8c3f58dbb20262c9c8278a9683db15dc24e81ed16462a4c13b872283db04cc25384cb01c62cca0dcc1b90a3a406a0dcc49d173622ac5c54155951a2c6c0ed8b6c82a704cc3f587310f2a427c7d284c908ca02ac1fb847c80530224566815321f615dc04482a70006163c01481af15ca2b5428e81b880530a9c09990fb02aa00a41ad816f03da146c63388a883db07b415384a709962b8a014c57703f214745678aab102600a480941f9837207b624e8ad2837304cc25380e309962ac20aac49d15c1054e04490fb028a2b34572857715aa038c557414f81120a9c87d80030b1e053c0a981af02aa26c20d7c08921f60f246e4835b02de3cf42a1854b06ee2f4c049818320f214f40648611255a09920aac9cb106a1fac6dd8edc82a70a941f387eb1b76054c4d7896f26d226ca0a9c2a507ce1fbc3af87eb1b760a9c0a9908f01b6404c4bc82ab1389054e41a87eb1b76404c24e89c4829f1ba40a04145873e3cf20a0c49d138504d60f3820b1a05047e28e88aa823b047483240e781ce0a9a05dc2a7071e02ec31d811f1b92425c46a816f0a923ffc27f80ab0b5e0fdc168812702524b140d7872f0e661f9c3cb81351f7a2d149238b4c826b2ad49238ab6823f0a9c55e8b591502039e7de87eb209e2c42071c3231f5102ee2bb82a70176423c84b816f079a036c55e80e30782195c37187eb0fda1fbc386875f026a09a494882ab055e0b145a38b41041230341a140bb8aee0a9c05d80e7211a422c06d83af01c6195c37187eb0fde1d7c08f40e781c602ec07387eb0fde1cc43af811d1f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c51283b7239e1df43988d99260a48b409480ab093a125c508809d14110bd601c827f01b625dc2bd83b525e6070a146c095234904563f5873b0f6604542c840e58762039201cc039051a32e2178c2af0e5d0a360148039051a0bc41a7810712210bc614682f1020e0ed401c894d055e4382178c28d00520c34014803912010a364bb827f027200e44764231805242ba09cc4d5104101e67f4910e807301e4784803902720a34540823105e221d45ab42f1892e2cea118c2230556155c157872f04610abe6d987e7113d0aae24b8b3c851b01e44d24223812a14e41fe840d0ace18ec3fb914e827300a450080799e1200e409c8223051a0aac48680950a720ff42318611108201e457282af09a62b52157cc4d0af6092c1a68a2e85573cec011849707da2a22146c2230272261c01189ca844704e401481e3944a277c2a089e682733c2401c80a9027215ec1da828d0aae088c398877d0f66164428d82ab012a0ff442081e908ba103471581e3057a196402b91cf15410aae111872f092e169c5b5428da72a09c624b89aa827302a4014857704fe155c1c482230e621cdc3d987e50b22146c0bf85b9012a0ff40f4845d081a38ac0f182bd0cb2015c09c8a1884970e2412540ed81da2e1a125cdbf09d60a0a0f4c09507fa14ac22e84130a15027629c8dd6807300e45a18039037202740018aef245a1cbc6d987e7113e2d620dcc029140105966d987e7022b22b4908409d934a00e61578271007202740408aa3151e0ed42bd8ea92459027601c809d055604541c485570b4e1cbc3bd81ad092602ac81e8a4a822b0aac5bf40e587120b1c0dc409d876a092c2d390e080f30ed42bd8bf480ab0d1c178403992ee33ec4d8828d070e15ec01c8db30ef61ec4479849316ce16444e5898712a2265c22a896880730a341c383b50af6040c6cb81c300aa039404e85912086148c248848b05ea1dec2498b6713961b8c3f593730dfe12a425e84bb02ca1ca439586fb0e2e07a403c803901560454049809512c90bd63f3903f139509c613882af02820e242ab88210efa1cc447181ac85570ed415542cf80064262157c28f005209fc5128a13076e0aae0998c1e8533000c577428f8052000c4f8427f80522572118c8e32655088e2ab88e32609057e4f789d71fc227d20a7cc711415013e20084df1f3e013a065d19f1c6100f60af87ea805300a4065803d21f62382014c029019600f43e3908d029e14b4255858d02e214442b3889d00ce03ec1fe914c829f14b4255858d02e214441e78e69113a019c079814e843314b4255858d02e2144476085f91c9611ac02b91f3268622748698e6706ea466201ec029007a43f480f82a0807b127c01e4205934a05e60738996807b00f40658910807b032c0bc8205129a1ba401480cb0ace23b44a58219125605bc6e4835b0a92152c24b803d1279086606580291f521fac6dd90bb0c4604d4745403d8a72398c0d1803d20e1081615080030052032c0bc93390ace18ec09a81f911da43943d98731265602ac7648dc90a96120c7518230826b14e43cd403d834600f409a41799e120f242c781ed02f107e6290893c82f3032c764414f8a1647fa09ac56b0276067a078c4af1ddd03b62908b6481d3423407680e90a1605c429687a1029d032e014800301960a9c09a817901e22b545c78b2504462a52078c029000604d407880cb054e07e410283c104323ef453a80030052032c15383910aaa159c3f58dbb25221b5c1628623231242a43c04219872215547d487eb1b761b5c36a86230d16453c8278213892e2a1a102c0290006032c153813501e207e459b83910aaa0b1c1dc8aa304d21ddc3f286d70daa188c345914f092e2daa0fccae5155e0e442aa8fa90fd636ec36b86d50c461a2c8a78f3a83730d1c13f41358ace372484788d502de20342a580e917b21a4c565801d0a16021c93f40f1805203c409a8b8d02f316340b8852d09561444758814f1ee647ca09ac0290006032c0788ae3054e2e7459a83c1058e3ea43f59291154103c6001802901960a9c07881350dd236a40bc8b49171e06e42a08a72837301dc54a4179805204d46d485770dd2000c06582a702f22d641e091130dc21fac588904f150105e609a85770c7605e40dc854114e906e600180290196039c1534179966e000c01480cb054e0e141d9834702f2155c44093230a4202ac8b28b6a82f3228c4e54135800600a406582a70b1e05e409a83c10dea43ec40987890fd62c948278a94826b032c33186f521f60e7c4098b2915321a746fd8a530ff2080409a4179800600a40658663054e163c27286c902f21bd41cf869d1bf61fe410081b91662193453a8d0d147106e67d487eb209e2a7c7d487eb209e1aec3268a2b1a5905e679480030052032c33182a716b20e7c34e8dfb0ff2080459b8aa31dae04d453040f181e2000c01480cb1b523942078c0030052211c065c567103244d407881790152032c2a5816d02ce0a7c0c585af080a013c81e902e829f12ac8c740cb903244d4054854902da059c1f94029893e00a4065893e81c743ec3794029829e00a408e82a701c6032c24f81af923222944a541558cae192c48b414f8052032c071814f117a345c09b8e150ea64234033909721f6163494c80c1053e0eac0018f090c76468c84a9245040a2b0c7388ef6829f) (ReplayFast.packedGroup 6 0x1c03f808103c60784178922c83c7001c55141e1800e25da03fc02913be001e24f8007127e127c01c81e300fe000c003892303c21a4480987df0ed209b40d7894c84db0e341ce8e7f2092411c1a2890b204624aa0f1c49f00fe000c00381e31246404c3f1870f1b8107ae3a8851483c724946cd88ee83c301fc003894a80ff00e4374849f00fd074e41c81a282232b0c3a9407fa006001e01c90250072001c28d800300fe044404a93950236054c1b28eab15f64a6c525411180fe04420a4c7ad0349044624b8b5c80ff044401c80070a3600a400185230a3a052404a93950236036c0a9834506b60d94755807f253625a451c83fb14bd054e04a87ad271101fe4c789f1160e2bf42bd807f106e070c1ad83bb15d105261368af6822300e43748039204a05240a981d3059e001c01c80030aa6148c0f5826d022238140f041118af627244e193690fb236cc088835b06ca078a088c09522f2298c0ac816b02ee055c4cb8043077641ac088426d9bc626aa0f5c0070a46054c0e982cf071a00e4135826d03d60d141ad8365093a2cc41728a5883d745e4916872f1b6605640bb81eb242245fa136c2cf03a6054c003852304d6270c4e58039073e15ec136836512d24a6c01c839f000615b4814426d871a39fc8bc898702ee20bc163899684d712745b241eb8af64cf491641538052284c0f5827f03a60b3c00380390052148c0a9826b106d07ae0148a1300720e7c13f81d3059e001c01485231442282c1358a250af207aa135c38d068a0d6c1b289f9210621920f5c38d1cfe45e44f38177105e0b1c4fc41d383a6001c01c802912a207ac5b7852116ba146c97586a302ca0d6c3978863271107ae28e8a0e83a7001c01492ec82bb256c28e895882b7420c175409d80ca1afa003c039204a00e404e80071a4e0d3c1b281d302b605dc1e2901106ee0e0c19e86b107460a2a0adc1d30af60d3c049803906ca0274693828b06aa056c2c88e0517a21ecc0ac8731245e066a0adc09d03a60a2c1aa834f1a4e4ae406d838d0d5e1b543ef87690fb236cc4cb83731046272c1dd82c70d721ad461c877302ba056c18c826b04da07ac173428b83a6027414541d3869e0274014800313e200a44ae8a231426404c3f1870f03a641e21a7c09d1a4e00e40038029069e0d6c0bb83c51e7a45e41bb8383067a1ac41b6837107470d542bd83730b2238143d88e9716fd0dce35789cb11321b521b8c029013a00e41a7800702ee0d6c8bc828b06db000c4f8849702a50d3e04e803900520d3c1b683551a4e0dc42bd81e30b2238143d98b1d159a413c5bf4371878e0e342bd81e30b2238143d88b1d23de2dfa0f1c38d0d5e265c4b481e31c221b521b6c029013a0d3c145cd2705150d3e001895d13e20e4c51189d503ce30ac175c2eb1425027601c86e901390b9616381e705c9027601c9025013a0b3c24e834f1385027601c9025005200e4003809d06b605dc8bc88d0813b000c014803913e20e341cf8a2512ba284c51089f90ada15e409982c7105e279c8248e7f20522754841809d18e5047e51290f7142d001e03c80390052000c0038d27023e15ec145835506da164470287b10f662dbc6d982e322222c741ad8cba86db15ec4d889b72026129c3ec87631b661f9c1b6835b078a3cf41bb89cb1f320f0c37080db0d6208ec61f436d936e265c24581bc851715ec0018b07131e0e5414543558af6349c4e48b7d1c4648b208fc9f11426285c4ae811f1445054e4ab86471419047e099811e800f00e43748039073e000c0a99099069e3cf4003434f8af633ec2c887b30e6248b40a440079362001c4db415399f600e41cf8029000627c45098a17144225742b68a25094e054c31c8fa913ce40ec4fc41e3871a079c0f142ab82ee373a14cc5790531050e0a18886807300e41558cb8864f03fc5ac432386ba432a155c49f055600e448842ab855604e4155803910421dec157894c85fb4dec82142ab807208c214cc3b71101088e7d4868b1f65078e1a482e683730dd4927415f9dc60d0a04ec1971a1100e601c8079a1b20de45f5813725320334873856f005201e47ca8ac1023601f47fe810080f339648be81128073057c65c803902be00a483d81b901b601e417e81c30e821fc487c4079800600e40af81e3013a00a483d81b9053201e42b3855701b603ac077850b04460f0c75390b10e76146c398836d01563c74202801d095e377c5ab422396b621d415540798aae036c31d8223064625cc077806300ce0aac03c8fc30a5a32ca191c55706122bbc1c782ab07863a9c7e190b10e761ac4889851b0e6205ac0d688911d7d0a660dc815f013a078c01c832302be078c14c8b571c0a2d0a191c0db16b215b431d855707863a9c7e190b10e761d04358851b25924b1454087310fe24cac81f80ab0c92120423f867908963b8217ec3c3077e2afa14cc15f053102760dc815f03c6155c001849d14fe2bb45aa82f126561b1c9168497015604a45a0809d167106e60af81b885eb48f400f428f8346066c29c815683c726940afc2f50072057c2bd80db076a070c6d9877b07120f6a0afc02903c6057c17a80290aae0a3c17e877d0e623664982812901560c8c04e817e86471cc4916802914250c3600f830982d21a4a17ec49316ce00a44ea89f9223e05fa0afc2f50052277c2ab80290006)) (q (ReplayFast.packedGroup 6 0xb9c1b98217199505160a2817884e32e64252894c82f3084c138829905c6001c17380e706e600f40bc892b020e12944fc868316610b8e14c800705ce09240a988948533084c05a82e7000e0a6401e82e3075e14747a38107094a284c3418b7885c7001c1b9803d075e0db214cc2e7000e02d41b9803d075e25d2138c21303be09c401e8007144a25342528683173109c65ac8107129908161b9895c816b084c10280b5007a163c00382e704e2155c87287b30e6222340558e9105ce09c487287b10fce0a647d487b305fa0b8c72d8b1085fb0b9c13890e50f621f9c14c8fa916690a66138855705ce43943d98731111a02ac003803d0b1e3a4413882e721ca1ee43888b3716ce2d62138c2e70aea0dcc0ef827105ce0dcc48342718aaa16443d887e704633ea44cb40b5877e081414c82fd05ce43943dc87110aae00f405a83b71cb641f41388feb07e20d14358864920ce297a05ac2fd053202d4102855705ce43943d98731266e04a444680ab0f721c446dd803d000e09bc184857906e637941e58393116a3734311868b1b4e236c20282310b7648ec60d4393840a2d5a17ec299040a0dcc1f3937d13910a6610281df05ce43943dc87110f662d645ce82e306d1081614c83eb040a00f400382e705fa155c87287b30e622234055839285fb001c12486c905ce0dcc3cf8cca840b0fac14c803d000e0b9c102855705f90816173837304090ebe1d48569075d0fae01e800717de001c1d480b50ad200f41d7cdf11e121a7434b85a906a90a660ef8557007a001c17390e50f661cc444680ab05320e4e3228e1a853300f42ab829885fb43943d98731053322340558af51e11077e1b989ca816b0dcc01e81df1a4e0a6405a85790b221ec43d987b90fce1cc438882fd071e0b9c446922d1f5202ac58f8007116a0b8c3118f891c362c2a14cc37303be349c05a85790b221ecc39882fd245a0e3c01e8007077e0e4c1db82991fd609c41a6864924de29321c9c37306d90bf61b989b103be0dcc05a870b13910b461e5826f0736386c1c080d501860b442dd8fb1003902d60ef837305fa0b9c05a90e485fb0dcc4da89cd05fa0b9a0efc393075e0b9c272837303bd0ebe1738393075e001c1b98cfb007a09bc1db8feb0c9249bc93a43e786e626921d7c373007a13941f3849f075d0e4e1738373072615d42c887b30e620dcc69443e7873e001c1378df10c8a425490d8ef91dda21fc35543bf807a2fbc00343bb94d20ec67f08b02874b21644fc43a38fce047a1b8c21d237d0d5631e86dd04de49bc90d42e7800e084c788403d8426127c01e8918854f192c55d403d893e00f20fccf3d03bf21643648ccb0f3e0d5458e403d807a0e94003839b04263c4479e82e6807b127c1b983bb07460a9c1d28213000e3c4499c8579070a166c4a4863f06e223b41d890eb0a3607e47de803d03bd0dc61b88f108777084c49943b1870a0f0472e43af8426001c78888eb06aa24c21d2c49f042625321aac35524590e8e10983a282bb057488d89528747127c480849f184d04562bd81148727155c2a989b4871b000c7888575125605845e28dbf03f20d2c666890a837f0e841ab8ab3037e0b2c79b871f22d1058e35e81630e010dce6ce800686e324fc1aa8dd886db26945a18007245a3c441aac73120b5086e1ae823b01a205cc10d434f8aea15542c8887503f10cf6701899686733fcc6f042f38be20cfa178cccb05d718a44a642e790b224aa172c385240d0b3e1bb9324853739b4522415382a62d620e4c4191f1e019c0e441cb853e072a147c6451ed9078693881e08517033c31f909d1ead09fe3278b5484e30e3c3d987850f71084e1098007019e2b02135c29f2199084e109849704d509b61cd8fca846328044598a228427001c31f80cf1fb6471c0f141e9870a40520f1c63f109a050485e80cf03c2394c14d8117023611b47ea41e18c7e21340a080cf1edd06fe1ab84ce836f0dfc179417f8ab21ab20a9c4e5222505065f992b6820b0e740db40cba6fe3e1a03cc0c31e0d00e62e58d74801714e41fe9337111a04a4055817f224617540654007800e002c19c4007800e013c109800b820a001c005803902821ba403c85391082054a0bfc539224647fc25686a682a7127c4a5414180f2127424f8948820b001c03c803921fa110203cc0070016013e04a93950236027c014c0950a720ff40f4845d23ca118a005ce8f009e15ec01c80790aae002c1b2809320f200a495c400b809e01e42ab8003092e002c95b81050fd61cec44f8b6a8017125c01c800b0dd22da2082c3930e6236ec99581050dad01fe09483ea80f300e400390fd04e100a605580db26561cbc3988db30f6606fc2c8815922ed002e2c786ef00f200e41b2800721fa00a4001839f202239fc005407992c200e4027800700060e7c2b4902900f2426430c807f093a296203fc1e704d632b43008b9900fe32ac2188ca9010338fc736407f8786155c2bd851b0a5a16445e28703170e1ec40b084f1166232a41ad8e3f1e9901e687e8140809f08c401c80070052000c03c80950a724e5408d815306ca013c4f8929b13a901e6014817e8017002c03c404f83fe3aac7cd804e80f3024c132825b0be238ec00a800900d20a3c34e86128017024c1cf869d040e002c00480452165001e0038a8f00f2001c19c407980f2) (ReplayFast.packedGroup 6 0x3420dbc00314a9041e8238003000e041c449811d036d05b60018a9c820f041c003811d005e00f4001816d036f04540bc8a1d02722a720d7c215248105b6001857f09ca05b492b8145035e0e1450f8dc2835f000c58682df13f905b61d38007079609bc72a85712512073c37a863d184a0d540db81f50b5102fe0018a1c800f001c05f9061154e02fc830800702da2c246ce908914d105b605f9061000e248a068d1310da902fe00380650143000c113894680cb000c57f400780ca02840038fc70e590196032816d000e02847e380d1028e02fa032c00700ca028406881290b16129c265851b201d05b600380a11f8e18146ce816d01a2051c5a28b0b03b629ea0b6c0070142181403290130287440c3ec40d18aca162c3de889b036902fe58e80e716fd02860018adb00ca1b4405083d30de50286001817909ca07e400180bf16a1019600380a10c0a3f1c0328abd070a2b941428aae8143000c56d8065800e02847e380d100ca03b65ce80e7166901960038fc709ca1b242c582d91a2e407c70a90a10dce04dc6ce881b0ea6030411e85db02da072c032806700b603b418b825b0c32359458b40ed838e345a068c0a1000e3f1c27286c90c0a085a05fcd9d211229f2050c00301da2e4c001800707a61bd41c282d909ca02fc050814524ae1f6c3bd87e7005e15fc80b40a19a2e04a470a901f07560e1416c83cd02de423c74a80650c76468c1ef868b212a02847768381067e0b141a281ae817f000c68b8129203e15c41e986f5070a0b6427286dd0d1642540a18eed165a000c1e986f50ae21b7434590a11c2a02fc14f8d17026e0344094838505b20f3482e821b0686466c16281af85d21f6a076c0ed035e000c5c980031b3a1ba47cb41af800613940fc86f481db03b40bc80071f8e2534073892a81db001c0bc86051265001e0d78213144a279c0038a131c7242244ef4007835e28942bf80ed000e27a480987d90fce43a43714213920206be138800701da0e442728581035e084c29b915115ca394482b86b100bd084e1098acd04ff404c8d587d884270b6436886a901ba16d41098b7e835f253448c81af1c72325448841af81da253436881af127d09c60018a1d000603b400383910b02251c8a88ada84271a4462d41078da21bda003c213020e1bb400341079402084c07686d105b2041c124c5370aca051c80785491d5e211410b805fa0ea0f740a383090ea605cc0ce805f13b5041e55e80ed020e24ca10bc1531995041e06e82d9020d084e08a800309ca07e6823876a82bb000c56d41458006485a003c00702ba128456f4007828a001c1098a211b3a387c05590fd01da28942bf81f91425084e500800782ba05140038d9d11ea03b46ce8e1f015643f42c081f919462dfa0fcc6910ab2084c0fc8aa2842709a4144400782ba037433180fd000e09fc62c41078da2041a0aec0ed02ba23e447b88ff21fa23f4481857f03f3220c802415d923203b449990fd1b3a25244a6893f122215647c64145860e03b60a28ae301da000c56d8145828a288c0fc894b028b0574076c6e701da051457140ed81da05141c282130afe166c5cb4213973a05160a289e71232084c07f8ade84272b84250891a840b160488a414581da057410281451a2e04dc1d58f9105b2039c51089f90c721fcc38881e913aa367411e82c10ea50816076815d144a05160fc894d0b020eac7c880ab07660e144a490050fd61fcc38887db028a367448841f981ba46120aec00301da28741c2858122a205e2076c15d01da1ba4376803c81db05740fc86eb15c605740fc86eb144607e40ae80ed0dd636742bf894b01ba2e5c4668aa083f303b40018adb0006367450e80030afe05e406e8b91119a2a720efc00316e905e6001894682bb03b400381150dce2d5a0a2c7552239001e07e8663000e31642a688f90cc624540aa9032822b000c5a740ed81da2e74375802e81db03b45ab410798521aa462d40ed80062d44373893714062afc06e8b5501fa198c3278c58816b000c5a8403d80062e4a017c0031729002e1a482de800f195c1534003807a001c001800b03fa00ba005c00705ce000c01e83a1016a002c08380ed022a380c3f590f6822b0814076c007000600f41b981070016155405a82e70742476419e8114801702d4173800b005e03b41d28107800e000c6ed803c81db155c00382e70426000c01e9035078647646ed8b110712041c1c6400b816a001c001821304920b9c01e903506e600bc076895f12aa002c98583b7210e0572076c007000600f4173821306e647646ed849f11d100be003802f007902d600382e7042600f400183a1016a1b440ef8e030f66085c87240b5800e000c01e90350b1e084c17385750492077c2ab80b500161bd498e86c915ea4bac66580ab0b22201c0a940b583be001c109803d206a253c513810716b5002e46581be800f084c24f8923042605e40a280b506e600f400382e704920e6c2908f6b04e2085c0fc800b055a380c3f587b31f520d3c252887501da282c58b863f05a1002e5b4800b0e5e1f9c7d48f3d166907e6173800707360dcc0fc421785ce14840038249042e4baa138c3730881085e5b58875173905e615081458426051405a82e702f200f400386e904de09243648271042e155c32292751c36496c055888d0e5e1f9c0b2811e842f))) (q (q (ReplayFast.packedGroup 6 0x1d8a006c001139600344ae421d85ea25a2006c98f139208f464a898704f6007c0068309247a07fc35486af062a25a2089c82b0225083e0338f308003000410e820f05110a663b2836a85132a8c7ed8b9884e315849cd4211a0f24ae405580db04223b2c88c420f8002083c10ec6690de1083e00086f3041e29a47ed8b02841f0edc000821d152a25dc550855d04e2277c7029261151e14dc2af87ff0a92377c10742719f8e039c53a421d9fb61bc2109c55d070a279c7de87eb0fe61cc46dd87111b9a07a434589d509ba3ed483c41f99c0a008c56641db870a32dc5be41c3944644cc59a400183a6076c0008b090002263c57e8b03071215fc2cd8867154d0006001812f042607e4001812f0ac62dfc5c789cb043a28941da85811a524afc3978b371b66070c06d80011cc22b9210ecb99063612645b54213800604bc10981f9043908f64cb82a505bd08761c2821d142e2e1c4db8b6f0b0e085c2cd834d068e2b545288e851649087610e80030afe0e140978867093208f429d9000847b166c562421d8afe0edc5bc8a21138648b442c872f166236cc0e180db00023e4a10bc55b1bed084e001812f0ac60c6c1098df10c8a0a3c68d8dc48427000c09781f98a6e40020edca6903a62a8c1c281db151e25dc099855b03561cbc3f39215153d076e001812f0ac614dc9b385490a96076c54f8499150d076e1fe91290db613620e9c0030dce04ba0e5c585222d06ce00388bd0a7e02c2088cfe50fe61c4487840b1816204443798007117a345c80f8195030e1d0c0d986771b5a085c10e41b38e86084c13841118de602c40888dad0cee1bd2088d01f01621d0c8508111080e001c45e86db0d5612c433f81b3107213fc28941b38162044480f90950e861aac33f86170db642842038d17026e367411e8e15000e22f40cb818b04b61d4c0368ef68223001c45e8e151a2e04dc05887430dea19dc30383df1b5a009433f81108363000c43040c1a532067478f80c1140902c63798d170362065c80f80b10bb644bc0a341b18006345c09b8d9d047a385400388bd0362425c84692570ea6016c0e541b1800638540558d9d047a0eac37a81d3036207e450f81b32345074e68b81d3026e3854041875283a7001c45e81d3000e22f46ce8d17026e02c480f85db214208f470a8571204e06c40ed843509fa028c00e806d050f090c0db41db80063ab452140b1800e22f42998d17026e38540ed8193016211820edc007117a0a2404c8286836706c434581c7194e0f640ed877b0efa36cc8d481b283f307e465342899c2a428468b81370e0e028c299857103463b342304287836232ea13fc003039e2872138cff71c1a3c32124ca4f103e111c21d8d72843b4254355867f0437106c28a42178c0e114c22c851506be493436086aa842702647f841f9800629f49538aea83b7000c2ee41cf8b0a237a0d9c0030ece1d54490890f036624220e5c2651a0e2f6c69a8241036d071e00192968363000c86b414780062d82083c69502f103b644190dc8017000c5964007800e41840504007820e002c00389230dda128458140078016001c08e80ed0362051c4f88b0703f22c220d8c1071b3a03b4373800b0776041c37381470016128458241478016248a076c00b15dd00b666e8ce71782334c6378caf084600b202fc58b0e11015611a8a588017041c00380550c0a0e7487e90491f5604a437580ed0016051c0d8805f185627e40bf8a1280bf015487e8007073a041c82480ed0c0a1bac0058fab0252051c0d88e1f01561bb41e18d9d00be071c5bc8b1d0c4e1d5a0e3c3910d22156480980d10fc22cc43ac8627050d06c61c88a39038e292a0a3cb3716fe1c9c530400b9446297c59a800b173903b6823805480bf2a7c547901320421f6202ac107000e03b402f814700aa06c408e8216836304745124055870a16041098055166e1b9c0fc8b34828f017c0038147023a28020a3cb5916223ea43f88741039e24ca02fc007020e03b47e386e703b6051c0d88a250afe072c809805f1425072e51283b7070a1f643f287e70e221b8c80b86490d620f5c1a2834d216d06c608386e7028e06c40e581f989aa4bfa0e5c1070dce017c08386e7028e06c41da8581127e30742538559039506c6373894d04fe017c5bf41479f8e001c511894b173a051c09c8aa0828f0f2c1b881b080bf14dc0a3856500bd076e08380ed0dce09247e38a0116b20f0c2bf8b571686129c2ac901303971f643f3876309121b8a02fd00f00be152493e41658d0a196c36240ed8396059408381f901da001c46b81db144a085e07389f883b70e142c081db042724ac85c894c83f30594083800716ae2c444998b5911ae3ea450087f102c21d0406f8c3883b701542508b30839f037c0de416582ca072e36886f082cb076c1c281071f8e001c2728165144228945118e15039608f40e781f883973f1c5128a21070a072c0fcc21313a905960ed810703f2059470a86f082cb076c10b821b076a0e1400383db0ef60dbc0b281971981086e5ce8aa3047a073c94d8a60842f345c37841f98b02001c1e581b1043a07e2109c34d1d9d07e61378385248636e20edcb571c2a3674540823d039e4a6c51f41cf800e139491e835d0ea6020c38f907f0ee20c8a0e5c3cb24de1f2c10d410780062bfc00184e5020e1daa0e3c6910ab2) (ReplayFast.packedGroup 6 0x35421f9c563025d0fc618e8eb687830d6c03b43b39606079c54f41f98c123f8a05ac3b303f20f0405a43b3876e0ecc0f942e5825e05e2162d05f03650a5e3be8731050b48b40ef423d871207cc14c82c507664992109c389270e2122108c23d050a084414b8213245a37ac17241e990021db40f443ef8cd21bba1f6c669069902de3269041234236bc05b87ea87d71854206861887cf28048928abc87bf0f7c6b5866f1ad10f7e335866d1acd0f761eb842d180d0f5e1df844308562ffa1dfc447088a38721ddc4511e250ec62a28f60875f3fe43a443ab9d6a3acc20343a79d7237c21cec4e709d232821c9c64b15c90e365308a5110b228e21b9cff91b8a46621b8c01918510dbe2a38f1886db3084829436b8ac21fa4807435f829a2f3a1aac3b71b850d3e097803c869b04bc37743498c9a3b5a1a3c4990649054e889815316990d0e4368596864b051c7d186690cc61f54663427784ee3772174c3b522ce44620a4c10f02910b4e0b681e700c909a62d085aa83a339047494105820a4094003c007117906a61cd91968007000c059c0a105d1000e08a80a1005e05e4058811307121bd4001806505a605b405981d102ba09a40d4875d20b107460b683b7068a074405f85870dca4382169c6f5068a0b4c0ae81d124e202fa169c3b307120fd20e8c3cb042a05bc943923f11860b4c079902b03a216a2173c2e705d20f62105c14502ba002c1058d2484674b3475b4229831a210a02cc07d012608a2028c4170f6a2b1a015c433005608cc02885c90f1e1d1c38a87130f4619940f78059064a3b1219ec4590082101a191ccef09d23392001c00323350c5e001865e825f000c09743158006205a189c0030f55014e00180528613000c57343078006287a17ec00325250bd6001925285d3000c92b42e78006451a171c0030f150b76001852685b7000c58a42d180062cba162c00316ed0b060018b84855f000c50342a7800627b2152c00314cd0a860018af8853f000c575429980062c0214bc00314650a160018a36847b000c51e422780062682111c00313810876001898c8437000c4d642178006295a109c003148d0846001896683f3000c55c41f580062e420f9c00315b907c60018b6283b7000c49c41c38786161c42987eb0e7643740e086b1081505d69668dc682cf053435084dc82b715946e981b2827713247e884c682230dd47aa410d80c21072072c003044d03761cd83651c5a4cec933837b06fa03740f89105262a0c146d2814d1d761bba06ec00324ce496c06e8b910006279400191c1005d03766ce925b267638b4933836502560df41cd810301ba19dc7ab829703e6232408686cd0d2903766ce925b24ce1ba408880ab01ca01c406e40e58006367499d83650dd204ac072811124c60434664881701862f9a086c365002a020c0ba8aad033614b40ab40dd800626fc5c98adb15fe28741c8855d01ba0432088d26724b6040c08840e5a4b6499c08180e5022303f489f40e5a4b64cec716926706ca1ba4095839b06fa0394081811101fa232434a412b80061daa088c3650dd21aa41cd933b24ce38b41be80e50e3216b40fa8e9f03e614b45568e3b04c640b4088819f01862812089c003137d044629681870435039614b8bcb0cee3dda068c019022901de1e5823b003d0066000800d800604bc3794001800200345c789b715fa006450b8fc71f462c9403b8ad480332e3c00c8b8d0dce3f845c34019971e0edc70290e101ca2dbc6d98b250612007c39e400d80020e1c0068fc71f4600640688b09166e2d9c57282691f4e1dea068c6e71f463f1c068857f01ce3e8c7e393310c5e2cc4557864d200a09a409587f301b61c4478b83f102ce3a6c51c40d18afe4cc41c38aa716062ba4134864d200a20bc8c087ef06263f1200cc00d1f463f1c0008387101600640688b09173a2b9459b8b7f04d20d1c1638fa705310346000800d1f8e006440580d10b163f1c807851b01ce2cd464b8b1c81a3162c7e38ae915f63ea43f6881b0e1a3eb457b4019870e272c4c78285132d0036000800d0032034408989f1144a0edc3738a2101ce27e417a89d5069a0442089c3870dce04ec0ad8c31166e0ed4054811307e20bd453041138b021dec3be8db30e6244640e08d2901b6056429b87ff0612044c2a4807d07e5056e42c83b51fc22cc41868b790ab648b43978db30fce41bc88c814b892a40fa09dc3b116110346000800d070e27a406889f1144a279c2bf82690dce2884802882f110a1fac3f980db0eaa1c4487883f105b60b744ea40d18002003437380d117321d8457240d180463f8456f40199396263c4ae8c95130e1b9c4e1823d076e04441a6821c801b000400681db053e0e1c13d8019144628942ae813b145a034400f89f9247a27541a6815a8277157429b855f0ffe152400f8309027627e411184dc8033052c0fc8b9d03862df410b8019245907e61da8e0521c20abc5bf414b8a6e157c3ff854902960c340e1414b8b020ed42ae90e11bbe36cc3be9119038242b406d8159068a052a0edc29f0422076c5118e051425076e0fc81db173907e60fc8e0516fd08464f485370abe1ffc2a482111446084c512421184222e7464a8ae2842315741088ddf0efa23cc2498a2e853f27c45838b0905130ed42c0855d21c236cc3f391192422437481f84ef092a)) (q (ReplayFast.packedGroup 6 0x93c198806903f614fc10891df0d7e389c33c83bf03ea12840ed421186ca0d8c05841fb83ae05ac0b8818d049e0cc4034820902b20d1410c801d03e2414c2c487ff0762158c5f681fb048e0d941b183430cf219247a18217220216c410841f182f244f477d804704920abc18981f105b60bf490882c7064108660c6821902f244f410ec09f020d086619d81d6842f0de41c18375068a085c8f182bf06ca0d8c324810720a6158c108c6951286214410842178e3638ec1b285f7020e19e42c48342842724ac49988ed129637a41de894c842324a4498893511d60fec48f41078232041a0ebce2b049e063423081d7066207ce3648ccb21aa2daa0ebc24f031a0efa03acdc500ea11ac26641af879606ba06ecd9d2676084c0eb8211017e09bc06e822f24ea0fbc0f9421383ae00bc05f802302b905261cd92370ce217340a441d7a1f6075a0f9c057005e0ab408940dd836e07cc06e8178842302840f9c12f0dde07cc6fc837d04d907ce145834c83d3234c259822883af4cec09541cba1f604aa05bc55d1f1a02da0d3c1a7020604dc61483b503961a440d989c9132a48b20e5cb7d0396075c43c41cb826e2df41c8831516fe069c61480e703962c720ebc33b0629069e3768314826f069c05681d7062a28b40f4898f03e603345f582110152046c09b88d284233e745348b09192a2a9a0f9c1d7145a07a40d9898e83af1bc40d3c1f3131e069c18a8b0703ae0cec43c41d7815a28b4583831503ae2c220f9d025034f248c18a84a1034d075e0eb8aa70656094c5748a690dda09dc58141d7960e2bec2ac83150f1a2ba499d8a691f1a069e37681c6815b0c542c580ad1f46248c40d849b15ed02b618a858b154e02b4376881b1606126457b40ad815a263c45181b2815b2c1c614838b062a3f1c57483b90b162bec347868d0ab2069c581881b068e248c1098e4f0f8a04b4098877b0efa18943ad8731035a02b432780e103ae0aa20d3c315185207a451681a70ac207cc3218e890a6200620f9c315185208445838afb020607ca108c3b7161107ce2ac838b07b61f143bd877d0c461cc42b081ad01561204232905320de23820f4cc29076a19a45838afb0d1e1a342ac838b10e207cc491873503d22ba45849191227222ec81f90bb0bc61e920f9cc29062a069c2b09053000107a66148b0707160c540e5cfc70b3228b20e3cb03172e1a445bc415182a20a7c1c4821c82a30e141c7822680af015c0fa803d0dd20f5c03980e5061209fc11e407381ca1ba4039823d0612040c0d982f502a21a0c10883690ef61f9c0ef81c7096e01920e3c2d70445054617a8309038e05b41ea877d0e62077c877811280e708f437480e50612040c0d9863b04320d9c17a87c7028a1b2467c8151038e04d494e83d51a261dec0b68147050209f46178773218a0c5c0398bf082a31ba4184868306d21dec3f381cb1f520a640f981e9042d015e01e83d703ea015c0a883cf049a22549bc8150849b422c0a2423d8dd204520e3c1c7044e0e3c14f41e58d6205140b8858d235a14520a8c2c502a1072e16b82d082a31ba4081800301ca04ac10c811502a208f4111415180060da43bd87e705ad015e1eb810303ea00f437480e5036618ec201805701b6054434581032562039408a81cb184a07940328c170015072e7509077116205b20a8c0e50dd2468c1c1811505ce1dec6d981cb017d015e37481030006015c8d1837506f20ae434a824d1975015e3748103000618ec12890db249a04ac34a867901320a6c0a88659028e015c20942518c221834792869504a20af2209c83d19e23712201c3d7020603f461e83e981be02fa162c1030dd20b121eec09924950f5e172803c85af3ef40ae429b8b6e106a129c39b04de37f414d80cf04a60a5214dc26f01da0f1c81a8fed239a021c0878c6a82933b6468840ef878e1bb40a4826f1c5a1bac1cd903501da1fd429b855f07020b5c746927901d603bc6d0428d99d210bc5e141499d6a0f1c0a4837907ca09d41bf86ed206a14dc82483b1051a08a603e8228851b0fa408c80ef05620a3456c861905360efe1eb83bf07ba2ff2200cb991f762cc20a4d0350802157c37683c70dd614dc00f83b109ba104c20186a70e9249ac70483e302920afa209ce351dde13842c990d288030f1c0548401178e142a200c0a9023203bc28543df99f219ac6ad43b3876629621e0c265200e096a1a7c20704b90cce7228e46861b2ec42178ca8843f011c08d42018b4a4d62076c40101da3cf433484131f0a0f041e3834f0dd6103419583790736230410f83330d8a1694427861504021f2c1ef830d05c2354c3378d5888270f041e3821520220de4460430d9e72342a076c32b07820d3c7d186b1061a1bb47df8b99144203b45bc440d863a3bb2205c9d314ba29240768a5a88030cec1a7432b9f0a0cac812898e86570d3c7d18f8513e20f043588f85069e1bac1958b0921ba1fac6dd86ed16063774583432b9f0a0cac1378a6886570d3c37683c108020ccc1e382b901b60aec2f9832b0d623e147e18a6d0cba0e6c8c94401869e1bac7d183c10d623e146fe86ed160610045348b0916061ac486e87c9160d101629d8ac1012a052408c440193e6275c4fa8ddd0fb21f9c6ff434f9f0a01949bf80bf07821ac41a7802f21ba1fac6dd9013061a077a1facd4f0cd6) (ReplayFast.packedGroup 6 0x5f42a4813d03b6081c1488ec683b70b34180904a82fb11cc237854f096218cc75183010341025e06b8f5b048e013471f85fd0bbe1f3c0be81db03ca11bc7788505012e16347a0854f19fa081a04bc1e501fa11dc7ad80971c7d07962ef8f5b1c7e035c0be81db089217f476887cf0bfa07942ca8fff0902144c2358f3483cb01b404f822d0201076e2b0847503b505f63e785fd03ca05f476841e5809a035c71f8f5b0bfa01b400e809f03ca3bf42838ed083cb15840edc09702f104f6036801d1f2a029c0bc81dd0a9d035e2fe85e1227a040c02685fd00da177c0ed809f003a035c8a2813d1db61bf4717413d896612d410788dc81af076c23a806d013e035c09e8ea283c319b43378d5683bb17f403685891c5d076e2fe85e10d2905560aa864f1235075e19f81d5854639420e4ca3b12c604cc51841c38d921004665418b80322d4a0bdcc8d007103be0778cc2828f07747f741459fda04bc80083a7051d049684a8e46815b1164056411d8712368a07acff506920e4a079c3eb01a9038e22e876f0071005600d80150201031e0638e4901150356124846300710146789805081a704bc05040b387e6158c05040ad84ae1862048ca810dd62a82039ce2b1da20ae2037c409007100de19e8036805b2dfc3488b08804f0bac4a24021804e11e40108e89005a0782010c02d004200e4334853b03b500b637681ca804f4de4364802d0b16009a016c02d004200e43c38f3118ae38ba016c02d26f2017c095402da6f200b4010803901120f3c00483ff01a600ec06a909309fe01bc0c88539103605e403988770d520c540e5808900063352016c02100721844016809102f500b601080390c221b2404c81710a76009e0a28cca80430f3c01080270ac2162c8d68e88804f03cc01083cf03ca49b466540218112038c01081cb016500861e7808901c6422c08e80f303ae162c2b086ed1d12017c67685370f8e07340c786e7004e008489e80d50059008635482eb0c860082016c6a9227a4514664830d05c202b2013c5610b161b9c74483cf039a063c044908b0dda1f1c29b8ced00be03cc210802705e244f402391ed046605aa013c2d90ac2162c74483cf039a062c0c7808921161bb43e3853719da017c07981d7045e4aa454d81f7056a0494132846b0cee07e433d82f1004e44f40238ccb061a00b414681d50b8e18742f1859f03dd03ce21083cf03e1038e21086690392015c36880f301c62b62079c1470386075c07a8421011203cc8c68f4f00762e7a079c1c3081e047433481c900ae1b440eb80f301ea108404483cf011a095c306801d03e646242038b9f1a3209bc0d486f283e70dfc16a89b883e3422c56c41c98ac2162c0e183cf25063a220e1c42103ae03d40e4874b0385072607a8421079e2edc78081c9066619e42c683790c7607341f2935b201e1bca0ebc3cf0f82075c0f0c66903b7462c02b41d7a1fe072a0e1cbdb085e34c20b8c461077e00e20b5c45f1aca00e20a5c0e501ba05ac0a582a482d706dc16c80dd05a5052e13d82d3036d051e667842d19a103be3368cc6816f186c7934039816e2da40a381c301de2a1c5b580391fc22cea05bc0390da21bc405b893d16d600e459d816b029503be05b893d01de282c5b58023158a05c44338b6882e32dac01c8b3b016e24f40778a0b028e3e744d5817104de380c1ba83a11c8607820b8c7eb0e761df481f90dd1d4e48447c4864901b60c6471983cb162d03be05b893d0072075c59d40b796d600e459d80ef13560e2405b8da316c902de01c8b3b01de26ac1c48b6b028e05c4505858722a22b140ed8a870dce18fc5b4855d016e4dc4055873b1b663dbc0f0c77b116e2bda0edc03902722cea0b8c0ef13562dac01c8b3b076e051c0b88a870e6a15743738b6882e300e459d8b6b028e1b9c5b481db02e22b120edc1470c7e07f468d805e81df051c081815b0073051c01c81da816f2dac50581ad1d964dc201cc14700721bac5b4403996d61b4405b8103028e03bc505858b079204149a689ab22122a1c2b0900f00721f643f381e1158a457c31c84fb053907860a3934d16d60ca49128b168073051c0778a0b0b1602dc08289ab201e15848848a87269a42ec31181e10652386c0f980d5007107860a380b7020603bc505858b201e15849a683c922be13ec7e381f281df02dc07f8b6a816f2dac0a3893d03c20c9450586eb16d202dc56283c704a603bc0768a8716ba2c5c1ca86270ab247bc88340b7828e1bac5b4893d03c20c945058b6b114202dc81289aa83c3051c0edc6ed16c905ae19d8146829705ac5ae85591ea22a1c1c381d714162d7c2538587076a0f6c174877b0fce052c3b1416ba1ce26ac5b5816b16d2075c505814700462b144338a871fc2070e3738b6482d7075c505814703862d7c8ec8023162e05ac562828916ca078454341d7828e15841928fa316ca2b143738b6b16d23ef42a087eb150e18fc6ce8f51019e3bf44d588531c0220540f941a789d233aa0c4cf83265d05c677a8fbc82d71b4433483d30de1030603481d7031a05ac79f81d702e206341278331068a076c31180c10312414c2c487ff0762158c5f6836506c60d0c10986a9227a11dc12484631052069c664418983ae05c40c6824f066208240ac834502f207c489e821d140903060c4818d0182075a0edc18d03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x664000808501720d5c038801f031a08a40dac7c7029f3c4c364843e80e3007c2b08193033200040428095003e01bc373807107623cbc05c83570cd2063475987c70d92332c21f84530b8102e635480a5814a284a038c199003e01bc1d886e7012a0214000818d032611340f187c7087e1b242b08357108a45040384085803e06649bb406f803e06340cc8193010a02e478b806f036e463205cc085036a000400f818d0332064c0a78c6d19de02e403a8a1701d6093c1a08cca8173053c50984c3098233dc6708cda814b12fc2624085803e21f404a81b5000202e400f818d0332064c3e38085087e11341d88ccb068a0d0c2a1858b09b63c140528357212a2574509930713e102960a9836907461dea042c01f010a3f1c364408583320a0c36481e7065e0d5c2848095036a007c0c6819903263d641d881eb010a1f2c0dd80fd014a0aea0f3c199036a116a0ddc2c3055a30f20dac01f031a066430c809508a60ec473981a78f8e10fc1008ee280e328b467981a719150006038829f0c320004020829f00e206d49aa8199031a01c40f38f13053e06d43e3843f037637bc05c834503fa079c14f85e483fb198c07782a315762b844c28ad303fa3302000c00103ce01c40cc8f1302b5079e038801f031a0664054415b83ce056a156c2a31cda025c482429f853e0006038829b031a06640008f13016e10fa14fc07105363c4c00f818d0332064c00080eb087e079c020900f0a921b24105c20106ae101c373840d1ddd000614d80011691079e0f3824d051a335a0f3cce3045a3362000c07105363c4c0f380b9068a000435886c906ae085c10588ec800306ec0c68199087e00043e3429b803e066428641e7803e066428681e6845315146108fa11ce5079e08187c700e206ec0c681991e2637bc06f8c45188613a461a40718172007c0c6819903260d14038809503ce1f1c11486e7076207ac042829b039e25344a58581071616746df835523f61dec3be88ed09de36cc2ae86ff092a445a14dc6e70f8e2694499829b16ae037c0dd8fc31b5e1ac48898649087e0f9c7158bd50796383c540429b96b6037c5ea8a85018618fc3a44229812a02e4114829b13860a7c07f89a8853f02e404a8229068a073a14dc29b01720254114834509aa42b214dcb53017202541938228850711342298826849f33bc2758c88845323b44998949044b04744a6420b850625320f3c87d003d078e2c4844d076214420a1c1e715dd045e5aa8b47160627fc16f8b0e815316241d8886b0431000600f8199201e16242a4807d010e02542b080b9031a064c0da81d303c607ac46985af01523bf4105862309ba045c34580a5044a0d5c00085b116ae050c369422586ce0f4417782f9070106d600f819900fa021c04a818d032606d2105c3af06d506d680785490de206d42d781eba5b23c841b341b5a01e15242b0836b0e921b6c26e8ff880eb162403a8fd882b734f46a282271a9502e600f815b032615940da83770f7a066405c83b1045106de0c98199031a007c037858b039a0f3c8ed8f1680df162c0e6837b1e2e021c41883b1024d007e0c681990326007c1ab835b00de023c04a81b3036e07ac6e485491e4215ac05a811300ca045425b91ff03bd07ae00f835706b601bc04a81b302f20d140a8811501e302fc1da84d507a903ae1918c8880df01bc1458178816f0804793406f825e007c1ad86f2803f06640db829f02f20254097806f01ba0d847a980b7003e1aa418a82d30582077c1278d14803f02dc14f817900de0d8406e8095036e06640c980eb09be03c411281eb218e3bbc257801f0415089604a8f1281e3064c0cc807d044a477c1e3885701e2234a0f5cf531a3e07a610d82471a8903ae0db806f01ba0d847a9829f02f204bc18e91cb012a0fc473640b7853e05e404a80eb016e06340cc81ea81d70a7c0bc818d033201f428c806f06c206dc06e8f531cd902be006817880df0a7c0bc82ad06ce03ac0c68089012a002c05f80af0582058414d806e815f3da405740eb831a01f40438095033203ac7ca8e7903d23cac16081df049e3302156c1b700e20574896800a853f0a7c1b080dd1ea60aa60db82d319490a7e072836685333e8460c429188420fe2147c42105b900e63008038851b10f401c428b893600e2140c499007109fe251803884fb10ec01c426d887200e2128c4450071093e28f8038849b10c401c424b885e00e2124c42d0071091e2158038847b10a401c422d884e00e2113c4250071088e2118038843b111c01c421b888600e20f0c3d3000104f60f0813c818f031c95840739c8a01ca10cc53106d9085e1e9801882cf15a40b3410f821e3462109c10302b5084608181b28413174419e420781664c5a0fec57f049504d64258134800b002400241fb831e32420fccf130c6203520fbc535076247fa03ac55f0b121dd42558dbd0bf2136c723800900e907ce21b803883e315642ae821a83cb3e0c0b541e1873a327c2788d8e82ab09bc1cd83c7070104f664e8d7d09d6361a070c5610a9e162c73a40d782aa252204bc0df01c2273a036c09701ae17f42f0806d023205e204bc04d1b6e025c15a813d0cf2076c0fa806d8bbe013403685fd02fa38ba0edc1e107e905f62b083aa827b17f476884731eb6025c15882b301ae013471f8449048e177c2fe85e10a0e) (ReplayFast.packedGroup 6 0x2a2059c17701663ccc068c35d000102ce0bb8e3f01660cfc1ad89db0432007c90c86f281671b0c72380b3061e041a059c1770a7e414c75a819d01664af2065c6190562383202cc04106e5007e19d801f025e01643548f850de5016609781770a5a1bcc7c280ed06b63a040d1831d00b1007e0bb80a1027e14b406580031976007c07c40cb82f2032c13f81f48197028409f835b078a05dc37480d11e6638fc7fd80ca81a314b40bb80d10a2904fe35485b3212a1b6c09a86e903ea371c32e81da826b02d4126401f86ba007a07cc19d09ae0582068c52d0d820d7c74e921f02b5032e90f871904c20a1a058c6c905b5022605880d101120414089817901961ba401e88750515034606880b1805e0454044817901420844058808902f2000c0898f890ef61f9c37a80cb0c7603e409a828a81f31a0c16b40b1811202841db81790dea19a400180b1022605447c4877b0efa07643988dbb007a21742c18851044e0d52058c089014202c2044d0970112032c09f82848113022406583cd11aa1c92065c0f901961bd207cc0cb01a30f340f640cb879a422c06582d501a1032e0658fe70169034608980f903e205bc36880d11b923cf41ad87050ae60ddc1678e2b0d520c542fd8dcd0fb21f8c3878297053a351c64c84ed090e1d8a14bc0f903e2044c0b7808900b220440cd81a3025214f48b088d881a3034405a40f9852e040c07c80b4852f05e40e9803c850b032c06840b5822a02840bc821102a20a140328003016a044c14b83d4850b00bc08a82a7014205e41088151022619a41db82df00060f543be87310d060a1415090ef05490b7e1db8113007a07c497792ff0ef61df42c187e703b21cc46dd90170dc6089e33e8226854f028416f8151022605e40018115060e0f543bd877d1b661cc48d48a13245a0a9a16fc2670de500de08d8119033a2094033803685bb1f741588f2485b7009c66542d5820a228c169cf4b03650b462b08efc859b18641588612858f11d45b942c58cf2076c0fa42c3858609b41118d82858735e41248d6c85830f1c1f287d31be502162f3867d01090ace1b1821685631834158860f05660afe145894885732ee41258cd6856b09f45e042b38ba2173423f85d30c1e16849a593411cf60acc66b824b1772123c0878c408567088c65f42b18c1e0a02157c2af0cd634fc13e8be4855f0abc111824b17ed0abe6b6827d18010ab66608247197d0a7e29d91e508b9003e5f580cd001d00de22e81710ba200da007c11b15820654007429b85362ee41368bbe8537087413e8cda846b30a43548235147d0a66902830b259a185a0ddc1bb1ade092c5fc41bb84fa06ea114c6c919962cac0c9c19314a105860b08d3b04fa2f82059c0b30a6205dc1ab8229034502ce7c280b30de50a0e2a1854505050a4616586f30c2e0e641a992f8851f0a3c66d822319c90a3e136824919ad0a0e19a850e84cf05e406982670dd20842133c1f502f2093e05f80ff005d09360fa84a102f1089e2f186510417373485d910b0c5507f61ba8ede83d733042738cbe81f31ba401e4021813e03ec01080f883cf102c58141e581be28020bacdf907320dec98a8305029a05d20f1c0fd0cc60ce41518c4707262b7a0f0ce07080d06ee1118c0282cb098c13287b503c902ee0d780bb02ca43ca05cceff017106de0db824d044e35ea0dbcd8f045a35da0dac3630001064e9af8a3881cf1b4400180a1022a002c089802f00ca0edc42e80e70b064984370831524aa1f1a0b0c25103e62f7209ec24704a22f7a099c28f1c320a4205cc7b5067d021600b831f09c501d6004840680e33c4c38e8118805b14c40f04001853600b404a800106c2064c00f818d06b606641a286eb11c234dc0388b0910b22ba2038cfab269a01d44ae8a2513f2288c35d82c72456353464d8a1309d201c46a440759f5601d40b08c8480eb265c59a8e05087e2c74038c44d1ec500b6000801f00e2186404280a5017200e43758361032606640c681b70d523eac09e81b500ea272c0168b7f026631fa09ec6a9026e33da03ac199031a1bac1b08193036e3eac9a6835b036a0e4403a895d1362265c1e19013058e04f43ec83e107c6487434341b5836a27220dbc55f1b7a12ac4228774836b2df40998c6c80eb1bac1b0835b031a06640c980750d5206d458e81330d2231fa0dac38f06c20d6c1de82c7027a0f841f1868704ce1ddc3f99224827b06640c685890532144205cc199031a007c00080850dd616241b081931f560d6c1a28a3512d228e452f82c7017248ac7d08ebf149502e62c48fd92456292a052c001003e0214375858900e20d840c98fab06b606340cc83451606270c5988b97058e02947d08fd924562de2052cfab13860d8458186eb0b123afc35481c716f204cc63d408580e200040c681991e2634dc052843f0109029600081991a6e3c4c0388619031a04f40388281170d02165c3803914a101c600086ed003d000600f81990a1a01c40008041010a026c030806f003e06340cc81930f8e10fc8078549041606d2042c07100de007c0c68199032601f41d881eb0ac216bc8298f130e9219dc0bd400180e202140378001003e06340cc81931ec602e40e980a91e26056c11980a48173064c0cc801f00de3d8c3738071010a000400f818d0332064c05c8357036e414c0da41b78326)) (q (ReplayFast.packedGroup 6 0x85c1f28ca5147e050c540401981e2041c038801901e2019613e8223177500660788107012601c400c826d044618646724019832a2fac078810700e2021c049818f033209b4111863b0c6e18fc072903719ca042c08380f101f208cc793829900320dc40a98d88802f005c33781db17c6092c6a280651e1d00c6078803100fe076c08c8f0102d603c403f81db0cd200f40f0406582323c04032407f81e200c433487d3059a17bc05082ae8063021403f80f100620b0c78181da806319a40788030810b08240ed80f100fe3c0c12d407f810a082403f408581e202140ed866f1a7a088c7818d44810b19a4018c0930c31005e00b824b1781005e67382b5002e00c466e808500ea09446c5408599ba18c43a58009026a4bda018c01717ee302c2f7830f174e430c0a84017843a2fdc00b821b1811005e14381131f062f342e18503175e140467c84f9022a13942ff8edb174238fc0188bd71a02005c3a787a303de0b640428c131ce20492143c71d174e3c3c0a8c491182101d6083810b02a210642d08074850b06dc6c04283849231f2140c249043a301213fc21b04a2303a138c107028d0986108826084cf19dc0bb4263822a02fa130c0c5015e034c08a807084bb17bc166425b99ea0924673424f80e205aa0a3c071051d031e0638146849b3af43d7811880974bdc104804b0349091e6e592cc847b03f407a83391866317c625835118c108b60e581ec8007180c0618002806700cc66f422780820184226809a8147036405181ec843f0ce486840538672314c62e80531749086614082be8427098c036826483ef03140a5409f9582027c08c41d5857a04540ea40b5816a07da108c0bf022a025403e8419055907ee07a81fb043609246bf41fb9b1a091c6c241f79a86088c69d400385a2000a007c00f000507d614f8002805b00b400141dd83ba000a0f9c1f7000507c643e800281c3038400141ed9e5a000a048c0910005077e202800283b30ec400141cb86de000a0ddc343000506ce9bb800280bf017c00141b18426000a0d7c2710005067e40d800282fb202c001417983f6000a0bbc749000505be18d800282db33b400141639b7a000a0aed0ff0005054686080028297414c001413f9f8e000a09ecf17000504d675a8002825f3a24001412b9c52000a08ac5890005044e2948002821714dc00141078a62000a082c52f000503c629d800281d31b9c00140e78b16000a072c6ed00050376375800281a7165c00140d18ac6000a062c561000502fe8078002816b091c0f98cd68167067c0ce8093000101fe662866f1985019600185890236032408c866902d605f423b84710b42168c0ed8661058d015e001811b023205c480780d500ce162423b8f3103b5014684d8002805f00bc13e826d181d00be6bd821d17f5003641d800280170f146d540038016000c17286ee801700bc02880bf016600343348057016a0314089812b00ca0374005802302ba0f1c702855d072e47bc0b681df0e5e1f6429684ab0e7e01fc99640c5801a000c8128178816b02cc00683990cd2015c001817906c204ac6fc80c51ed20dec0898fd70e763a9c06d8c3e81670144001800d017e05e4076815d004600ba057c13d17c2092c6a140899eb21d1406a405180a20224001817901d204aa050c03d25ed0146044812b000605e41f681f521f602d201ec041043d00360578003801a02240e58002801b028408980b3000619a406e80d106ca32ec0068057017e00bc005816d217e4832006c003016603441b28cbb0142037407286e903620f74089800d00a23294032803d01a605b2028cea3197a014465f823d045a2ed412b8cc281a70b8480e40d18166000c07280dd0dd206c494e82a881430284001c0e50422040c05986690006022402b808901cd000e08a821102a2040c00180f081671bd405983c503d902ce37a81f50396093a054c57d059213d40b184f28093096c131804920c5028605090fd1e9606c2050c6eb02060414133401f8c320d7415880d0801b007c05485310a5a02cc0508195001a41540068f3d073e06c2059c35b0019028605485310a5a0284006c00d0269028605980a90a5a05dc050810b020e034a085c0a1015214c406e80b30a5a05dc08581079c7e05ac7618406814302a429880dd016614b40bb80a1020e042e9c18261067e3a8c280816a820f38fc0b58f8304c902860548531016614b400f80d31c7e05ac7c185d7058a168c2d08e070cce1ba407680a102f20c540a58d0e81a714c42968177067e14040b58f83050d02ce054852d0a62007c0bb80d30c3202d41ad86e9016603e42d08291062a06ec5788ef281f3185c79382f281a702a42968531003e05dc1ae82b10166034405a80d31d0238fc0dd40d3878a1ba46fc831481a3032c1798612816713440cd40a981a205dc0598515015205c4361801f09563f642a184d90ba20aac30b40d182ee02cc28a80a902e2032c0d1835b0506414c05ac00d016902a60bb80a901a6024c0bc808901a202cc0bb801f0d1203e408380fd07d2314c1238c54820f06bc10a86750b5209742ef815a81f3022412781f481a705dc059851501f2034c068810700fa03b470b8e80820f03740bc80a11ea6052c65240d381f20224068801f0de61bd409780d302f2000c05a81b31bde2f3c2b4810b208a1b7456b40f982ee) (ReplayFast.packedGroup 6 0x54c86e8b58811742b411889ca810f36cc3f3811f010b06f47539117162501fe56080f10422027c8548181007a424a00ac075004203940ef8367027e03c40e986a915824e5410881f7002a03347ed8141042e0dc41d68a3f065a22fa00ac0f10422027c045810104d600548d7803702ad01f6027802080eb008456080f104224e540fb861100ea03541079360804725340fb800711da03942bf8085004624cc1cb80210c2203c404c80d500ea07dc109834506ba009c1aa402381ca24cc4a68021018a05bc03f8901010a01f48ec892b004624641448ddb12210216074894a80fb03a44a5802100fa03c4420807f83ee001c476407d81ca24cc07481f7000e190c485827912860edc03f4075804203c404c89c680cb06dc1428d71051a361a025c25104fe086c2758bac8067180c1b18ea28043012c01980210cd2019403a826702e101d6052825902f501960fb8f1303ee1ed4019826100421c7420c84171e1e0884084808c809701d4032804b03ee18c47898212809700cc0bd804b00cb07dc01981f900c901d601981f700ea07e4032807580ea00cc025817a80eb00cc13081f70f6a3b54113807504863e0c7ac814d1f1e068203ac2610516242a032c0330169012e01981cb0042012c33b8e52808b09840d28041230d00ce00b81f7008a02c402281f7000e23b4085893f0ab6251425380330a36008409f890101d2252c4a68e0512460d5c0328b9f051d019616583f71f06062409d83751d2e1e4a022c10303ee03943e380330042042c89e818f00aa32fc100822308ae32f2019c1f70c620112010c085002e021408580332612019400c8085033200cc01d8f23031e01f403a833f004101d60c7819903ee0b7403e82bd03ad0196019804783ee18c2019c033010a01160fb807500c900ce042810b03ee0a3c0238dc5080e3e0c1008ccb010e33ac6728ca9003e06640c78195199e011463483190065021e042828f03ee042c02384070402332c04388e109e201140c7801e810f005c042c08502f6021c01d80a125ee021405a40a182fa021c01d826105ba47dc1308f23057a0a2c046c2a31231021e057808583ee0984003808504c22b5c20c408583ee3c3c3188f4481070e5c06f855907864dc46d7873b0caa19443988dbb26e61b54346820a80ff252c42e88ec80ab0154665402180b6008203ec10b020e080422b86c9027e063c0cc800701e219dc05b85ed017603f423f808d010605e460d80a280ef03c408380750c620a6a00fc01f04960874672406587760a6a02ac77f1909003e00787c6808b321c1248c88806348c472b8361048d00be06b86431b21004e01780fd019e004a017c0130736094c1e3826f242600bc0188671246d00c613783c7137a19c4890402f84a60f1c009826f2426055473a8dfd04aa0d640d48e0880270e6c00982531c3609bc9588677052a0bb47c587bf1a21004e1cd80fd002a3f3408d8013014e031c07280ad035d00b606285f503a1007e5df82491775006603282b8802f03c4083810b0032015400f80170142093401680e5005e063c0498e5f1996054c16e81930062357c2468d6280630d2c5928d3909e2324a017c0f1020e011400b402d81e2041c00b824d0216028400c861901260ae200bc01f00aa042c08380f1002e01f40ca8093010e00b47c18dc50a2e3fe422b8beb061616843658217006208ac3dd8a5917d603940e4815305063202016c0f104e1005e0788107049e03c4083810b0032015400f802d02ca046401e8ff900e2005c2d09143196a2962016c16502321b24016803d1ff219e47808f43196a064c03f402d8d9205ac01787b5046e064a00fc055021603c4016801f012609947c18112803f00b402a810b020e03c400f808500e300f4203401f805a007c02a810701e201c408d81190402093c2eb85e9201219e2038c5a30b4200b400f805501e2041c086828f0bae19e4333820100ed00b602a801f01ca0064085810701e202840388195031e024c07c85cf240a03a405c802d090a02dc16740b998523502038c0f1020e0116126810b0142006415c401f80aa03c40388619003e0ac4049817302d20f0408d8119008a4522038c05501723cf41e280ed06ee02f4038807d031e024c13940bd9e7a042c08380f1007a101c10082cf031e17a408d40b980aa042c07880b91f0600f46e28ff90192046c08c8017019a02f42f4812503364c5496b91728193042c078803d1ff237147c18107032a2fac185821700622d4a05cc055020e03c4042c071031e02e41474071820e03c408d811902d61ed4033841d0bf217a419f40558332046c08c810b01e2033c064808506ca0d841ad81ff00e211dc97b88c5080e037401885a1228603940e38054810b042c07880851f0601c2042c08501e2066408d84770032041c093824d0571049e0cc811381e2041c12740858332046c064819717d60464085810701e201c497b8407002e021410b811306ba049433c80e90f6e08d2092c1070315044e1b386cb04be3d0c3da8679080201fa042c0f10332046c064810b080e168497b8119020e0d8c1ab9143045101fe1408d5480e306640788019020e01c415c4019820e03c4111827d00e200640cc8bba80330fdc00c847f019202f420a8f6d269603c4083807104fa088c5dd8107032a063c04988d3024e4b641bb837b03fe))) (q (q (ReplayFast.packedGroup 6 0x46403180c1158200440ac83450206000400781bb0de21b240738d1703ea38bc1598477022e054c1ef8e090d5632946a68d5d17d234940158d488017002c078800f0c320ac400a81910042042c0068f830781003600780f10042003200ac00f021603c4010800b0c320ac400f80cb04ba041c00a401f80e20032005c0f10042002a009c00f002608bc00f80f100721864661401f802608bc00b81a3033a007c17d8088805f38ac986401f84c6005c00980010f8e007c5958e2b190603ac1208bab177613a45de401f802608bc007801f0bde3b4c0e5852503d9007e009822f001e00040d340138002004c00cc1f70f8d004e00b800f0026068c0cd80f1001a01dc268801e8027139473b834506ba00b405881cf0025005e000801903ee1f1c00b800105a6003c016802f129228844e18389040900be250822511d900b6000800f16a624cc1938a00804f10fc3e34021803203c40078218802f00040078021042202540498107002d008609e805b01ce07341ba936f0002003c0fb819f000e0084087802702161bc402c87d10255009e073800103ee1f1c0cf813f029d008600780e7027a016c0e6936f000203ec061811100371914378401983ee00040078211012a024c00bc1990c3203240a34015800201543e34013942e0e94512400d8032097414d400b80ee007a000c00b001e000407882188017005c0004005801e003491885cf005a1a92000c0050422003c0058001002a04fc06b86630025005600281f70422002c058400180160014000821103ee003c1e383e506f2006c09f815d02da017c0138e6b011e010400a80648037001400083c707ca0de4108800b1bfa24444de800f004207f415d801b2562381c04c82c1069d00860028211001600046fe8911137a07dc06e800f04222524003801b042a24ac476894b04ee253200dcf5312164a6c491400b818a002c0694015859a0b742f89050802703f4034400b801e002c33180208017001400081f70422238406e800f078e37f41f2837900e6002c0bb884f04d21b1421f8005000203746fe800f137a002c0bb854b02560f1c1f283790bae384c82887d7109e07dc13486c50a92084489f80e11d46039c4169067194a03bc1d9400b83ee0f1c002800107ca0de40398dfd137a039c2a580c504222384003800f0076043c0dc80d9255a07f465287cb003610fc416821509420eca002c0150016004c00281f7005e3f247ac8228805f07dc0028e2b02e100561b0802e801700140fb835b034605c420f8e2b0015004e00280d4801b16946e8400583ee003c023804900260f141ad823b004606940038f85001617c4166800d000a055a009c04700260d94024800f002a0b343e985f10582008607a8cc6802b0d940d281a3024207dc0118007001a00140108f6502ad004e023804901ba07dc1e9800f0c3200c403d8e6f1db201f46fc819f001a039c0798f590026077c5608fed068a11dc03a8193117e4b9c09b929b151e01ac04840139bf2003c30c80f31eb207dc002819f01ce18542d68ed91cde03740188007002609a40bb80751d42064c2f5821e802707dc00781490026005407a821f012e316203ec1f7078e0f8401081a280f7003c02386190ba21172024c1f70d9217b40fb800f06b63cf40d281a307360cdc02482010c2901267c28048808f17bc0fb80471c6e068a023c04708960d940e585ef216a07b203ac3df038e22fc0f3406b94ea130c0bf400186ca000202ec0f5188d00be4de836100460174017800f0cc60574034c339188d017600780f4805b05340f9802c808b33046328cc305c632f2017cfe701f900b6016814d021601a402e81b5008a003c0fb8f13005e1bc47b2866303f501a608581d902cd01760a6810b034a0d84027c00f0de100be017800f06c61862017c02d029a042c0078dcb008a095c18586a102ea1bc2016c10b029a0764718402383be0982010c0f103be00bc01181df000e03c40ae8021034a04840c2806b00d20394078845d034a05740ef83fd257a0b64331833901ea2ea462f8c6300f6313a011c0f10396077c07283d3004601ac027815d030a04840d28d95089a00b409581ed052608f2027c1df01e200ba011c1df01e205c40c380992256008c017c1b3219d008e072815d03c500860ef80f100ba20b400d80f70132061c89580e51d32075405f4015804e00ba007c04f00460084072800f002a06c4078866914022d644d283c301d22d5c1cb855d00ea06ac0d681290156375c0418b4280eb03940118a01001e00543978db303ca4462027c0e9001e005407281b119fe013c00782050029013e01180e5001e00540d88669144a15fc1db895d107e288c027855d25fe415c13d87c51baa1dec35b86b30b8a1f9c3d286e2809f2574511913713bd008e01080f10365003e01080e503ee1f1c03a81df001e04fc0b7807f06cd003e01081f701ca1f1c56080ab03be0d140078a1700462dbc4db855b048a2d22011c1f70042039402787c6802b008407880e503ee008c9ca81d303be2b0406d8345015601f400a8f4b06ae03140b780d30ae6021c397877b0fb2022c3f587ed0e1a021450984a712ba20fc4fc8a230aba373446c915b0d1e1a342618131025a119c23480a8810b07dc01080e503be0d1403e80151e960d5c9ca80db010e1dec04587f10e820212045c11f0116) (ReplayFast.packedGroup 5 0x77473640158022112c2f780c5045e00540128d930c5a185200cc1dd017d0056227844b0b9a08b2006c22f001a0044010801500da4c32006c22f00220084006801d0046006406a40238bfa1144986401d845e007406280250bb213fc00580d2803b031400e4021818a17bc22585d3004a00762358d93052604aa006c011003a1134006401d803a03540368cb4803b004422881051c5632d200bc025041a080a008ce3f002208bc00e930d00c200fc00b401d81020046008875100160582008c22f1daa001411780151c7e2cac71f822f002a32d40268f831a4636c4085816300223f047c7804b11c100460088d4a802f001404d4015800a089a008c21b043a2f82004c01d0132005400580170022002404781f70832056a00bc04100230054008800b008a005c00c80151eb232949b18001000a07dc3e38019002a00446328cc3197608fc42c8a60802f002c0ec8019000a00448c38017002a0b640118cbb008a113465f80211c7a32c43a6831103ee0e32010c0050016000402880208047005c00c8015000a002c000800d089a330c65d8239196238f40fb8021803e1f1a00ec00b198200540fb8f1303d100660c68016802b001400080190042007400a402188b202642728ebd0016003c0e581ed0b9a3b8c00fc1eb19950076005800f08b20974156401580161d4405a400d80160004007822f01aa116c037801103ee00540068c7718f208e47158c74802b00040fb800f045e01bc0058e2b1a6500360058001001e08bc06a806f00220034005845b002a34f401a84c1026500560fb82e3047238ac68e4011830e005a006cd2f1a6a0b8c63b40058002003c378800b000a08440b880d5004603440a2814b006638ac12f800d06ae08a2006c00b042209845608005019a03440a5800f0002015c0c5400580160844130809f023200a4005821104c2027c08c80231582000400780050166003417f917305ee019c22e847723321bc2006c00b04c22b0400a800d0422046400f8010802b002c0d9401180160014059821104c200dc560804302ae048c0068217257a000408c809f039607b408091e50ba20044364843f16910046005800f03060f2c76c815e801b002c0f88260800b002c13081f1001609845608211023200440ac80db00460d14007800d002a001436d8ee51dd245d40688d17028a0d5c0b780d30ae600744fd92f107b227ec3bd8db30fce071408f401d8002003c5a9815307bd00560058211023209845608015003a081c00fc47703e90076000804e802b003400582110232018c0118261013e00041b38169003a00f40fa400d8016008c12a82b104c2182c1b1835d0422)) (q (ReplayFast.packedGroup 4 0x34007811503860f2c09c8a9f04de0ea49388e55000500361e191271b661dec97f800f172d002678d866301fa0172001ca59001a002c001800901c5000e0018015002208bc3018f59009a177c062800b025e0004006801b001205c400c83d10016003c1ab8663002e3c542f8833f02d205cc60d4019802a002c006822f0022177c007801b001205c47ac804d0cc6006400b82cb06ae3c549ae4019803608bc0058015001a00442ef80050002003c00481710c06000c03c804d0032198c50280170f8e3c5400f401b8016003400d800902e1006e008822f1eb2180c6ed8003009a177c0058015000a0004007800d08b200647be85bc803300643e386cf087d0066771851480070054008822f0c063d6402685df018a002c09780050002003473a80fd037e09bc0048171013a00640018ded00360adc00b8f150822009a00dc00b001e08bc7c082ba8033004411786030002003c00d40118012003400a80110016038c2e8800f045e3b8c007800b01c617441178ed90c2a3e04062812f000a4b9c00c80fd00a50066002800b00020af473a801903ee1f1c21f83030309006615e83cb05760dfc13a8ded10bd0056008822f001e1862008c00d0012002c0b8400d802a0034008801d00320414017401980220054006801d00322caa00ec451017e) (q (ReplayFast.packedGroup 2 0x2802002c00501ce000c08a800712b9000e00280090006003c073833901ea36ba004c0050006039c007800880070014073802d000a000c4a6800d071215cc88a400d800a045400389cb00070014001800f12920f0c00687410fe23f92006c0050006003c4a483c301ce15cc0e081590025000e07f800f16a6) (ReplayFast.packedGroup 1 0x400580be800300040738003144a0024002811d000d0026001800f01ce2882003c0e70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28985 : (runProg 6 (evenMask 217) (s28985,get4 s28985 0) p28985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s28985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R Z5265 u60 60) u124 124),Z931,Z931⟩,⟨Z1753,Z6851,Z1753,Z1753⟩,Z2647⟩,⟨⟨Z174,Z4498,Z174,Z174⟩,⟨Z1114,(R (R Z5461 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R u102 Z1974 102) u104 104),Z7281,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4781 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,(R Z5646 u127 127),Z1350,Z1350⟩,⟨Z2223,Z7496,Z2223,Z2223⟩,Z3325⟩,⟨⟨Z556,Z5108,Z556,Z556⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5852 u127 127),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2395 45),Z7780,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R (R Z5307 u60 60) u124 124),Z981,Z981⟩,⟨Z1818,(R (R Z6935 u16 16) u80 80),Z1818,Z1818⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z226 65),(R (R Z4577 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z5506 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u40 (R u39 Z2040 39) 40),Z7386,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2991⟩,⟨⟨(R u65 Z434 65),Z4833,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5692 u127 127),Z1381,Z1381⟩,⟨Z2247,(R (R Z7572 u24 24) u88 88),Z2247,Z2247⟩,Z3412⟩,⟨⟨(R u76 Z615 76),Z5143,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1531 93),Z6726,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2506 113),Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4242 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5376,Z1005,Z1005⟩,⟨Z1834,(R (R Z7072 u16 16) u80 80),Z1834,Z1834⟩,(R u102 Z2777 102)⟩,⟨⟨(R u102 Z282 102),Z4687,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1199 u88 88),Z5545,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2151,Z2151⟩,Z3041⟩,⟨⟨Z495,Z4887,Z495,Z495⟩,⟨Z1411,Z5734,Z1411,Z1411⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7649 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3465⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5186 u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2525 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1039,Z1039⟩,⟨(R Z1869 u104 104),Z7159,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u39 Z310 39),(R Z4730 u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1322,(R Z5583 u127 127),Z1322,Z1322⟩,⟨Z2187,(R (R Z7450 u16 16) u80 80),Z2187,Z2187⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z531,(R Z5072 u127 127),Z531,Z531⟩,⟨(R u76 Z1451 76),(R (R Z5780 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7691,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5221 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1639 128),(R (R Z6822 u24 24) u88 88),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2577 49),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4039 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5273,Z936,Z936⟩,⟨(R u39 Z1770 39),Z6864,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2661⟩,⟨⟨Z179,(R Z4510 u127 127),Z179,Z179⟩,⟨(R Z1119 u24 24),(R Z5472 u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z7301 u16 16) u80 80),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u40 Z360 40),Z4794,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1356,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1356,Z1356⟩,⟨Z2232,(R (R Z7505 u24 24) u88 88),Z2232,Z2232⟩,Z3330⟩,⟨⟨(R u76 Z594 76),Z5113,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1503 29),Z5858,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z7794,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4180 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z5320,Z985,Z985⟩,⟨Z1822,(R (R Z6941 u16 16) u80 80),Z1822,Z1822⟩,Z2752⟩,⟨⟨(R Z244 u77 77),Z4584,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1171 u24 24),Z5525,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2090 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2995 u124 124)⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨Z1389,(R Z5697 u127 127),Z1389,Z1389⟩,⟨Z2269,Z7618,Z2269,Z2269⟩,Z3424⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5147 u127 127),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z6744,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2510 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z5399,Z1018,Z1018⟩,⟨Z1846,(R (R Z7083 u24 24) u88 88),Z1846,Z1846⟩,Z2787⟩,⟨⟨(R u102 Z286 102),(R (R Z4700 u60 60) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1278,Z5566,Z1278,Z1278⟩,⟨Z2158,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2158,Z2158⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z4898 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1415,(R (R Z5740 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2318 109),(R (R Z7658 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3495⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5190 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z6795,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2531 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4410 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7193 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2840⟩,⟨⟨Z328,Z4756,Z328,Z328⟩,⟨Z1330,(R (R Z5595 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2198,(R (R Z7457 u16 16) u80 80),Z2198,Z2198⟩,(R u128 Z3305 128)⟩,⟨⟨(R u76 Z541 76),(R (R Z5085 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1468 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),Z7719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩,⟨⟨Z900,(R Z5234 u127 127),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6827 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z5294,Z959,Z959⟩,⟨Z1799,Z6874,Z1799,Z1799⟩,Z2673⟩,⟨⟨Z183,Z4531,Z183,Z183⟩,⟨Z1139,(R Z5493 u127 127),Z1139,Z1139⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7332 u24 24) u88 88),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2965⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4810 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R (R Z5660 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2237,Z7516,Z2237,Z2237⟩,Z3339⟩,⟨⟨(R u76 Z601 76),Z5127,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1507 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7849,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z5341,Z991,Z991⟩,⟨Z1826,(R (R Z7041 u24 24) u88 88),Z1826,Z1826⟩,(R u102 Z2768 102)⟩,⟨⟨Z259,(R (R Z4662 u60 60) u124 124),Z259,Z259⟩,⟨Z1186,Z5530,Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨Z477,Z4852,Z477,Z477⟩,⟨Z1394,(R (R Z5702 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R (R Z7634 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3452⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5175 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2514 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4303 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z5405 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1853,(R (R Z7107 u24 24) u88 88),Z1853,Z1853⟩,(R u39 Z2801 39)⟩,⟨⟨Z290,Z4716,Z290,Z290⟩,⟨(R u93 Z1292 93),(R Z5571 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R (R Z7438 u16 16) u80 80),Z2177,Z2177⟩,Z3158⟩,⟨⟨Z503,Z5058,Z503,Z503⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5746 u127 127),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2329,(R (R Z7674 u24 24) u88 88),Z2329,Z2329⟩,Z3506⟩,⟨⟨(R Z776 u77 77),Z5203,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1604 u127 127),(R (R Z6806 u24 24) u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2551 113),Z3857⟩⟩,⟨⟨⟨Z141,(R (R Z4457 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1076 93),Z5447,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1957 102),(R (R Z7199 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2867⟩,⟨⟨Z334,(R Z4767 u127 127),Z334,Z334⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨Z2209,(R (R Z7470 u16 16) u80 80),Z2209,Z2209⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u76 Z545 76),Z5096,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),(R Z5842 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z7739,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3582⟩,⟨⟨Z920,(R (R Z5244 u60 60) u124 124),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6837,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z5301,Z969,Z969⟩,⟨(R Z1813 u103 103),Z6907,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u76 Z187 76),(R (R Z4544 u60 60) u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1144 u88 88),(R Z5498 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z7340 u24 24) u88 88),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2979⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4823 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5687,Z1370,Z1370⟩,⟨Z2241,Z7554,Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u76 Z611 76),Z5136,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2492 49),Z3716⟩⟩,⟨⟨⟨Z61,Z4227,Z61,Z61⟩,⟨Z998,(R (R Z5360 u60 60) u124 124),Z998,Z998⟩,⟨(R u40 Z1830 40),(R (R Z7068 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2773⟩,⟨⟨Z275,(R (R Z4681 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1195 u88 88),Z5537,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R (R Z7420 u16 16) u80 80),Z2136,Z2136⟩,Z3017⟩,⟨⟨(R u76 Z488 76),Z4863,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1407,Z5713,Z1407,Z1407⟩,⟨(R u76 Z2283 76),(R (R Z7643 u24 24) u88 88),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3460⟩,⟨⟨(R Z722 u77 77),Z5181,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2518 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4359 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,(R (R Z5412 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1860,(R (R Z7114 u24 24) u88 88),Z1860,Z1860⟩,Z2817⟩,⟨⟨Z294,(R (R Z4724 u60 60) u124 124),Z294,Z294⟩,⟨Z1307,(R Z5576 u127 127),Z1307,Z1307⟩,⟨Z2183,(R (R Z7446 u16 16) u80 80),Z2183,Z2183⟩,(R Z3183 u61 61)⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨Z1444,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2335 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5211,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6815,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3873⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4466 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1091,(R Z5453 u127 127),Z1091,Z1091⟩,⟨(R u102 Z1970 102),(R (R Z7232 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z348 u103 103),Z4773,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1346,Z5633,Z1346,Z1346⟩,⟨Z2217,(R (R Z7481 u16 16) u80 80),Z2217,Z2217⟩,Z3317⟩,⟨⟨Z550,Z5100,Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z7754,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613⟩,⟨⟨Z924,(R (R Z5255 u60 60) u124 124),Z924,Z924⟩,⟨(R Z1734 u38 38),Z6845,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2615 113),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4011,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,(R Z5267 u127 127),Z932,Z932⟩,⟨(R u102 Z1755 102),Z6853,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u76 Z175 76),(R (R Z4502 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1116 u24 24),Z5462,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1975 102),(R (R Z7293 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z353,(R Z4783 u127 127),Z353,Z353⟩,⟨Z1353,(R (R Z5647 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2224,Z7497,Z2224,Z2224⟩,Z3326⟩,⟨⟨Z557,Z5109,Z557,Z557⟩,⟨Z1500,Z5853,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7782,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4177 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5310 u60 60) u124 124),Z982,Z982⟩,⟨(R u40 Z1819 40),(R (R Z6936 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2734⟩,⟨⟨(R u65 Z227 65),(R (R Z4579 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1167,Z1167⟩,⟨(R u40 Z2049 40),(R (R Z7398 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2992⟩,⟨⟨(R u65 Z440 65),(R (R Z4835 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5694,Z1382,Z1382⟩,⟨Z2253,(R (R Z7575 u24 24) u88 88),Z2253,Z2253⟩,Z3417⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5144,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2507 113),Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4243 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,Z5377,Z1009,Z1009⟩,⟨(R u40 Z1835 40),(R (R Z7073 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z283 102),(R (R Z4697 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1200,Z5547,Z1200,Z1200⟩,⟨Z2152,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2152,Z2152⟩,Z3045⟩,⟨⟨(R u76 Z496 76),(R Z4888 u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,(R (R Z5735 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z7653 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5187 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2526 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4379,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),(R (R Z5428 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1870 u104 104),Z7168,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z314,(R Z4732 u127 127),Z314,Z314⟩,⟨Z1323,(R (R Z5584 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2188,(R (R Z7454 u16 16) u80 80),Z2188,Z2188⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z532,Z5077,Z532,Z532⟩,⟨(R u76 Z1453 76),(R Z5782 u127 127),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2358 109),Z7693,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5224,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1645 128),(R (R Z6823 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2586 49),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5274 u60 60) u124 124),Z941,Z941⟩,⟨(R u39 Z1782 39),Z6869,(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2664⟩,⟨⟨Z180,Z4515,Z180,Z180⟩,⟨(R Z1121 u24 24),Z5488,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 (R u39 Z1981 39) 40),(R (R Z7304 u16 16) u80 80),(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,Z2946⟩,⟨⟨(R u40 Z366 40),(R (R Z4796 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1357,Z5656,Z1357,Z1357⟩,⟨Z2233,(R (R Z7506 u24 24) u88 88),Z2233,Z2233⟩,Z3331⟩,⟨⟨(R u76 Z595 76),(R Z5114 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1504 29),(R Z5859 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z7818,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4186 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R Z5324 u60 60) u124 124),Z986,Z986⟩,⟨(R u40 Z1823 40),(R (R Z6947 u24 24) u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2757 u38 38)⟩,⟨⟨Z247,(R Z4588 u127 127),Z247,Z247⟩,⟨(R Z1172 u24 24),Z5526,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z465,(R (R Z4846 u60 60) u124 124),Z465,Z465⟩,⟨Z1390,Z5698,Z1390,Z1390⟩,⟨Z2270,Z7620,Z2270,Z2270⟩,Z3427⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5154 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2511 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,(R (R Z5400 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1847,Z7091,Z1847,Z1847⟩,(R u39 Z2795 39)⟩,⟨⟨Z287,(R (R Z4710 u60 60) u124 124),Z287,Z287⟩,⟨(R u93 Z1281 93),Z5567,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2159,Z2159⟩,(R Z3049 u124 124)⟩,⟨⟨(R u76 Z500 76),(R (R Z4901 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1418,Z5741,Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R (R Z7667 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3496⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z5191 u60 60) u124 124) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z6800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2532 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4412 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),Z5441,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u40 Z2843 40)⟩,⟨⟨Z329,Z4757,Z329,Z329⟩,⟨Z1333,Z5603,Z1333,Z1333⟩,⟨Z2199,(R (R Z7458 u16 16) u80 80),Z2199,Z2199⟩,(R u128 Z3306 128)⟩,⟨⟨(R u76 Z542 76),Z5090,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z7723,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3574⟩,⟨⟨Z901,Z5237,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5295 u60 60) u124 124),Z960,Z960⟩,⟨Z1800,Z6875,Z1800,Z1800⟩,(R Z2675 u124 124)⟩,⟨⟨(R u76 Z184 76),Z4538,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1140,Z5495,Z1140,Z1140⟩,⟨(R u39 Z1989 39),(R (R Z7333 u24 24) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2969 u60 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4811,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1362,(R Z5662 u127 127),Z1362,Z1362⟩,⟨Z2238,Z7520,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u76 Z605 76),Z5131,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1508 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u128 Z2467 128),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5347,Z992,Z992⟩,⟨Z1827,Z7049,Z1827,Z1827⟩,(R u102 Z2770 102)⟩,⟨⟨Z261,(R (R Z4663 u60 60) u124 124),Z261,Z261⟩,⟨Z1191,(R Z5531 u127 127),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3011⟩,⟨⟨Z478,(R (R Z4856 u60 60) u124 124),Z478,Z478⟩,⟨Z1395,Z5703,Z1395,Z1395⟩,⟨(R u76 Z2277 76),(R (R Z7636 u24 24) u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3454⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5176,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2515 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4310 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,(R Z5407 u127 127),Z1029,Z1029⟩,⟨Z1854,(R (R Z7109 u24 24) u88 88),Z1854,Z1854⟩,Z2802⟩,⟨⟨(R u102 Z291 102),(R Z4718 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1293 93),Z5573,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R (R Z7439 u16 16) u80 80),Z2178,Z2178⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z504,Z5061,Z504,Z504⟩,⟨Z1440,(R (R Z5747 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3509⟩,⟨⟨Z830,Z5204,Z830,Z830⟩,⟨Z1606,Z6807,Z1606,Z1606⟩,(R u113 Z2552 113),Z3861⟩⟩,⟨⟨⟨Z160,(R (R Z4458 u60 60) u124 124),Z160,Z160⟩,⟨(R u93 Z1077 93),Z5448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),(R (R Z7203 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u128 Z2868 128)⟩,⟨⟨Z340,Z4768,Z340,Z340⟩,⟨Z1342,(R Z5607 u127 127),Z1342,Z1342⟩,⟨Z2210,(R (R Z7471 u16 16) u80 80),Z2210,Z2210⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u76 Z546 76),Z5097,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5843,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2382,Z7748,Z2382,Z2382⟩,Z3589⟩,⟨⟨Z921,Z5245,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6841,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z5302 u127 127),Z970,Z970⟩,⟨(R Z1814 u103 103),(R (R Z6932 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2680 u124 124)⟩,⟨⟨Z190,(R Z4550 u127 127),Z190,Z190⟩,⟨(R Z1145 u88 88),Z5499,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z7341 u24 24) u88 88),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2982⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4825 u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1374,Z5689,Z1374,Z1374⟩,⟨Z2242,(R (R Z7567 u24 24) u88 88),Z2242,Z2242⟩,Z3372⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5137 u127 127),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5871 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2497 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5366,Z999,Z999⟩,⟨(R u40 Z1831 40),(R (R Z7069 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u102 Z2774 102)⟩,⟨⟨Z276,(R (R Z4682 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1196 u88 88),Z5538,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2138,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2138,Z2138⟩,Z3018⟩,⟨⟨(R u76 Z489 76),Z4864,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1408,(R (R Z5714 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u76 Z2286 76),(R (R Z7645 u24 24) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3462⟩,⟨⟨Z724,(R Z5182 u127 127),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2519 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4366 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),Z5413,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z7115 u24 24) u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2820⟩,⟨⟨Z300,(R (R (R Z4726 u60 60) u124 124) u127 127),Z300,Z300⟩,⟨Z1309,(R (R Z5578 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2184,(R (R Z7447 u16 16) u80 80),Z2184,Z2184⟩,(R u128 Z3195 128)⟩,⟨⟨Z524,Z5067,Z524,Z524⟩,⟨(R u76 Z1445 76),(R Z5752 u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2336 45),(R (R Z7683 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5217,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6818 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2556 113),Z3874⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4469,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1095,Z5457,Z1095,Z1095⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7235 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2893⟩,⟨⟨(R Z349 u103 103),Z4774,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1347,(R (R Z5635 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2219,(R (R Z7489 u24 24) u88 88),Z2219,Z2219⟩,Z3319⟩,⟨⟨Z551,(R Z5101 u127 127),Z551,Z551⟩,⟨(R u93 Z1489 93),(R Z5849 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z7757,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3614⟩,⟨⟨Z926,(R Z5257 u127 127),Z926,Z926⟩,⟨Z1736,Z6846,Z1736,Z1736⟩,(R u113 Z2616 113),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z5270,Z933,Z933⟩,⟨(R u102 Z1756 102),Z6854,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2650 u60 60)⟩,⟨⟨(R u76 Z176 76),(R (R Z4503 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1117 u24 24),(R Z5463 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z354,Z4785,Z354,Z354⟩,⟨Z1354,(R Z5649 u127 127),Z1354,Z1354⟩,⟨Z2229,Z7498,Z2229,Z2229⟩,Z3327⟩,⟨⟨Z564,Z5111,Z564,Z564⟩,⟨(R u29 Z1501 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7783,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4178 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R (R (R Z5311 u60 60) u124 124) u127 127),Z983,Z983⟩,⟨Z1820,(R (R Z6937 u16 16) u80 80),Z1820,Z1820⟩,Z2736⟩,⟨⟨(R u65 Z232 65),(R (R Z4580 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),(R Z5508 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2050 40),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4836,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5695 u60 60) u124 124),Z1383,Z1383⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7576 u24 24) u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3418⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5145 u60 60) u124 124),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2508 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4244 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1010 u24 24),(R (R Z5379 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 Z1836 40),(R (R Z7075 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u102 Z2780 102)⟩,⟨⟨Z284,(R (R Z4698 u60 60) u124 124),Z284,Z284⟩,⟨Z1254,(R (R Z5548 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2156,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2156,Z2156⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u76 Z497 76),(R (R Z4891 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1413,(R Z5737 u127 127),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7654 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨(R Z750 u13 13),Z5188,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1580 93),Z6793,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2527 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4401,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),Z5432,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1871,Z1871⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u39 Z315 39),Z4753,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1328,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1328,Z1328⟩,⟨Z2189,(R (R Z7455 u16 16) u80 80),Z2189,Z2189⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z536 u12 12),Z5078,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1456 76),(R (R Z5783 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2359 109),Z7699,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3563⟩,⟨⟨Z883,Z5230,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6825 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2589 49),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z5275,Z953,Z953⟩,⟨(R u39 Z1783 39),Z6871,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2667⟩,⟨⟨(R u76 Z181 76),Z4527,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1127,Z5490,Z1127,Z1127⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z7305 u16 16) u80 80),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2952⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4798 u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨Z2235,(R (R Z7508 u24 24) u88 88),Z2235,Z2235⟩,Z3333⟩,⟨⟨(R u76 Z599 76),Z5122,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1505 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z7819,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4187 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5335,Z988,Z988⟩,⟨(R u40 Z1824 40),(R (R Z6979 u24 24) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u102 Z2763 102)⟩,⟨⟨Z249,Z4651,Z249,Z249⟩,⟨(R Z1173 u24 24),Z5527,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2997⟩,⟨⟨Z466,(R Z4848 u127 127),Z466,Z466⟩,⟨Z1391,(R (R Z5699 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u76 Z2272 76),Z7628,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3430⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5173,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1552,Z6773,Z1552,Z1552⟩,(R u113 Z2512 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z1848,(R (R Z7095 u24 24) u88 88),Z1848,Z1848⟩,Z2796⟩,⟨⟨(R u102 Z288 102),(R (R Z4711 u60 60) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1286 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R (R Z7434 u16 16) u80 80),Z2170,Z2170⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,(R Z5742 u127 127),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R (R Z7671 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5192 u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z6801,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2549 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4414,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),(R Z5442 u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u40 Z2846 40)⟩,⟨⟨Z331,(R (R Z4765 u60 60) u124 124),Z331,Z331⟩,⟨Z1335,Z5604,Z1335,Z1335⟩,⟨Z2204,(R (R Z7459 u16 16) u80 80),Z2204,Z2204⟩,(R u128 Z3310 128)⟩,⟨⟨(R u76 Z543 76),Z5091,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1470 29),Z5839,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7736,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3575⟩,⟨⟨Z906,Z5242,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6830,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z5296,Z967,Z967⟩,⟨Z1811,(R (R Z6886 u16 16) u80 80),Z1811,Z1811⟩,(R Z2676 u124 124)⟩,⟨⟨(R u76 Z185 76),(R (R Z4542 u60 60) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1142 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z7334 u24 24) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2972 u60 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4815,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1368,Z5667,Z1368,Z1368⟩,⟨Z2239,Z7549,Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u76 Z606 76),Z5133,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u128 Z2473 128),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z5349 u60 60) u124 124),Z993,Z993⟩,⟨Z1828,(R (R Z7053 u16 16) u80 80),Z1828,Z1828⟩,Z2771⟩,⟨⟨Z264,(R (R Z4664 u60 60) u124 124),Z264,Z264⟩,⟨Z1193,Z5535,Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3012⟩,⟨⟨(R Z483 u12 12),Z4857,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1396,(R (R Z5705 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2279,(R (R Z7637 u24 24) u88 88),Z2279,Z2279⟩,Z3456⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5177 u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2516 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4357 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1030,(R (R Z5409 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1858,(R (R Z7111 u24 24) u88 88),Z1858,Z1858⟩,(R u39 Z2804 39)⟩,⟨⟨(R u102 Z292 102),(R (R Z4722 u60 60) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1299 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R (R Z7441 u16 16) u80 80),Z2179,Z2179⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z505,Z5062,Z505,Z505⟩,⟨Z1441,(R Z5749 u127 127),Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R (R Z7676 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5205 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6812,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2553 113),Z3866⟩⟩,⟨⟨⟨Z164,(R (R Z4459 u60 60) u124 124),Z164,Z164⟩,⟨(R u93 Z1082 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),(R (R Z7215 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u128 Z2871 128)⟩,⟨⟨Z343,Z4769,Z343,Z343⟩,⟨Z1344,Z5612,Z1344,Z1344⟩,⟨Z2211,(R (R Z7474 u16 16) u80 80),Z2211,Z2211⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u76 Z547 76),Z5098,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z7750,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨Z922,(R Z5246 u127 127),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6842,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113),(R (R Z3963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R Z5304 u60 60) u124 124),Z979,Z979⟩,⟨Z1815,(R (R Z6933 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z195 1),Z4567,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z5500 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u40 (R u39 Z2038 39) 40),Z7364,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2989⟩,⟨⟨(R u1 Z408 1),Z4826,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5690 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2243,(R (R Z7568 u24 24) u88 88),Z2243,Z2243⟩,Z3393⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5141,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2502 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4238,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z5368,Z1003,Z1003⟩,⟨Z1832,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1832,Z1832⟩,Z2775⟩,⟨⟨(R u102 Z277 102),(R (R Z4683 u60 60) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1197 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2140,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2140,Z2140⟩,Z3019⟩,⟨⟨Z491,(R (R Z4865 u60 60) u124 124),Z491,Z491⟩,⟨Z1409,(R Z5716 u127 127),Z1409,Z1409⟩,⟨(R Z2289 u124 124),(R (R Z7646 u24 24) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3463⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5183,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2521 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4370,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R Z5414 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z7116 u24 24) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z308,(R (R (R Z4727 u60 60) u124 124) u127 127),Z308,Z308⟩,⟨Z1315,(R Z5580 u127 127),Z1315,Z1315⟩,⟨Z2185,(R (R Z7448 u16 16) u80 80),Z2185,Z2185⟩,(R Z3209 u125 125)⟩,⟨⟨Z529,(R (R Z5070 u60 60) u124 124),Z529,Z529⟩,⟨(R u76 Z1447 76),(R (R Z5771 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2339 45),(R (R Z7685 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5218,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6819 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2557 113),Z3875⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4470,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1102,Z5459,Z1102,Z1102⟩,⟨(R (R u102 Z1972 102) u104 104),Z7263,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z350 u103 103),Z4777,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1348,(R (R Z5640 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2220,Z7490,Z2220,Z2220⟩,Z3320⟩,⟨⟨Z554,Z5103,Z554,Z554⟩,⟨(R u93 Z1490 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7776,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3615⟩,⟨⟨Z927,Z5263,Z927,Z927⟩,⟨(R u102 Z1749 102),Z6849,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2617 113),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4038 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z5272,Z934,Z934⟩,⟨Z1762,Z6863,Z1762,Z1762⟩,Z2660⟩,⟨⟨(R u76 Z178 76),(R (R Z4504 u60 60) u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1118 u24 24),(R (R Z5470 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R Z7298 u16 16) u80 80),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u40 Z357 40),Z4789,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1355,(R (R Z5650 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2230,(R (R Z7501 u24 24) u88 88),Z2230,Z2230⟩,Z3328⟩,⟨⟨(R u76 Z593 76),(R (R Z5112 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z7785,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R (R Z4179 u60 60) u124 124),Z35,Z35⟩,⟨Z984,(R Z5312 u127 127),Z984,Z984⟩,⟨Z1821,(R (R Z6939 u16 16) u80 80),Z1821,Z1821⟩,Z2749⟩,⟨⟨(R u65 Z233 65),Z4583,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),(R (R Z5518 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z455 u77 77),(R Z4837 u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u60 60),Z7582,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3422⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R u93 Z1534 93),Z6743,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2509 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1017,Z5398,Z1017,Z1017⟩,⟨(R u40 Z1837 40),(R (R Z7078 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2782⟩,⟨⟨Z285,(R (R Z4699 u60 60) u124 124),Z285,Z285⟩,⟨(R u29 Z1255 29),(R Z5550 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2157,Z2157⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u76 Z498 76),(R (R Z4895 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1414,Z5739,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z7657 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨Z767,(R Z5189 u127 127),Z767,Z767⟩,⟨(R u93 Z1581 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2529 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4406,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z5438,Z1042,Z1042⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7192 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u39 Z320 39),Z4754,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1329,Z5593,Z1329,Z1329⟩,⟨Z2197,(R (R Z7456 u16 16) u80 80),Z2197,Z2197⟩,(R u128 Z3304 128)⟩,⟨⟨(R u76 Z539 76),Z5083,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1461 u124 124),(R Z5785 u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7718,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3564⟩,⟨⟨Z894,(R (R Z5232 u60 60) u124 124),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6826 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2590 49),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z5276 u127 127),Z954,Z954⟩,⟨Z1789,Z6872,Z1789,Z1789⟩,Z2670⟩,⟨⟨(R u76 Z182 76),Z4529,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1128,(R (R Z5491 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z7320 u24 24) u88 88),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2963⟩,⟨⟨Z380,Z4808,Z380,Z380⟩,⟨Z1359,Z5659,Z1359,Z1359⟩,⟨Z2236,(R (R Z7509 u24 24) u88 88),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u76 Z600 76),(R (R Z5124 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z7821,Z2435,Z2435⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4188 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5337 u60 60) u124 124),Z989,Z989⟩,⟨(R u40 Z1825 40),Z6990,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2764⟩,⟨⟨Z255,(R (R Z4661 u60 60) u124 124),Z255,Z255⟩,⟨Z1174,(R (R Z5529 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u109 Z2116 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z476,Z4849,Z476,Z476⟩,⟨Z1393,(R Z5701 u127 127),Z1393,Z1393⟩,⟨Z2273,(R (R Z7633 u24 24) u88 88),Z2273,Z2273⟩,Z3451⟩,⟨⟨(R Z696 u13 13),Z5174,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1553,Z6774,Z1553,Z1553⟩,(R u113 Z2513 113),Z3756⟩⟩,⟨⟨⟨Z87,(R (R Z4302 u60 60) u124 124),Z87,Z87⟩,⟨Z1024,Z5403,Z1024,Z1024⟩,⟨Z1852,Z7103,Z1852,Z1852⟩,(R u39 Z2797 39)⟩,⟨⟨(R u102 Z289 102),(R (R Z4712 u60 60) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1287 93),Z5570,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R (R Z7435 u16 16) u80 80),Z2176,Z2176⟩,(R Z3051 u127 127)⟩,⟨⟨Z502,(R Z4903 u127 127),Z502,Z502⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5744 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7673 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3500⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5194,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z6803,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2550 113),Z3854⟩⟩,⟨⟨⟨Z139,(R Z4418 u127 127),Z139,Z139⟩,⟨(R u93 Z1070 93),Z5443,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1956 102),(R (R Z7197 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u40 Z2852 40)⟩,⟨⟨Z332,Z4766,Z332,Z332⟩,⟨Z1337,(R (R Z5605 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2205,(R (R Z7468 u16 16) u80 80),Z2205,Z2205⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u76 Z544 76),Z5095,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7738,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3581⟩,⟨⟨Z907,Z5243,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6833,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,(R (R Z5300 u60 60) u124 124),Z968,Z968⟩,⟨(R Z1812 u103 103),(R (R Z6902 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2678 u124 124)⟩,⟨⟨Z186,(R (R Z4543 u60 60) u124 124),Z186,Z186⟩,⟨(R Z1143 u88 88),Z5497,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R Z7336 u24 24) u88 88),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2978⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4822,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1369,(R (R Z5669 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2240,Z7552,Z2240,Z2240⟩,Z3355⟩,⟨⟨(R u76 Z607 76),(R (R Z5135 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1510 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2483 u80 80) u104 104),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z5358,Z997,Z997⟩,⟨(R u40 Z1829 40),(R (R Z7056 u24 24) u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u102 Z2772 102)⟩,⟨⟨(R Z270 u38 38),Z4667,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1194,Z5536,Z1194,Z1194⟩,⟨Z2133,(R (R Z7419 u16 16) u80 80),Z2133,Z2133⟩,Z3016⟩,⟨⟨(R u76 Z486 76),(R Z4858 u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1406,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1406,Z1406⟩,⟨(R u76 Z2281 76),(R (R Z7641 u24 24) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3458⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5180 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2517 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4358 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,(R Z5411 u127 127),Z1031,Z1031⟩,⟨Z1859,(R (R Z7112 u24 24) u88 88),Z1859,Z1859⟩,(R u39 Z2807 39)⟩,⟨⟨(R u102 Z293 102),(R (R Z4723 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1304,Z5575,Z1304,Z1304⟩,⟨Z2182,(R (R Z7444 u16 16) u80 80),Z2182,Z2182⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z510,Z5063,Z510,Z510⟩,⟨(R u76 Z1442 76),(R (R Z5750 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2333 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3530⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5209,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6813,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2554 113),Z3868⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4460 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1083 93),Z5452,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R (R Z7227 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u128 Z2877 128)⟩,⟨⟨Z347,Z4770,Z347,Z347⟩,⟨Z1345,(R (R Z5614 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2212,(R (R Z7476 u16 16) u80 80),Z2212,Z2212⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u76 Z548 76),(R (R Z5099 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),(R Z5846 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7752,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3596⟩,⟨⟨Z923,Z5253,Z923,Z923⟩,⟨Z1712,Z6843,Z1712,Z1712⟩,(R u113 Z2614 113),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5306 u127 127),Z980,Z980⟩,⟨(R Z1817 u103 103),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z221 65),Z4576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7377,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2990⟩,⟨⟨(R u1 Z414 1),Z4827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,Z5691,Z1380,Z1380⟩,⟨Z2244,(R (R Z7571 u24 24) u88 88),Z2244,Z2244⟩,Z3395⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5142,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2505 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4241 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R (R Z5370 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1833,(R (R Z7071 u16 16) u80 80),Z1833,Z1833⟩,(R u102 Z2776 102)⟩,⟨⟨Z281,(R (R Z4684 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1198 u88 88),(R Z5541 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2150,Z2150⟩,(R Z3023 u60 60)⟩,⟨⟨Z492,(R (R Z4886 u60 60) u124 124),Z492,Z492⟩,⟨Z1410,Z5732,Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R Z7648 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5184 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2524 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1867 u104 104),Z7124,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1321,(R (R Z5581 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2186,(R (R Z7449 u16 16) u80 80),Z2186,Z2186⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z530,Z5071,Z530,Z530⟩,⟨Z1450,(R (R Z5776 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z7688,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6820 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113),Z3876⟩⟩,⟨⟨⟨Z173,Z4475,Z173,Z173⟩,⟨Z1105,Z5460,Z1105,Z1105⟩,⟨(R (R u102 Z1973 102) u104 104),Z7280,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z351 u103 103),Z4780,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1349,(R (R Z5644 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2222,Z7495,Z2222,Z2222⟩,Z3323⟩,⟨⟨Z555,Z5104,Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z7778,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3616⟩,⟨⟨Z930,Z5264,Z930,Z930⟩,⟨(R u102 Z1751 102),Z6850,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2628,Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28985 ok28985)
