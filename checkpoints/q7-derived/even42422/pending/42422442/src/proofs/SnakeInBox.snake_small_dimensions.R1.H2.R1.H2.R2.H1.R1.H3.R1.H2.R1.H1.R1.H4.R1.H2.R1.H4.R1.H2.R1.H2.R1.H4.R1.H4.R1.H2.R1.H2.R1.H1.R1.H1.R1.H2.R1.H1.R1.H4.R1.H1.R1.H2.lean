import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s25889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495001272336) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 1008918473160097820) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 10403020812) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144046262788341934) (lf 129752439291926) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11476770955) (lf 1144001175226966046) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 7379481350381815316524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 15838576688) (lf 2072827) (lf 2072827))) (node (node (lf 5704687637) (lf 1080980466318344259) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 8265105211006091182126) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 1130534362850115672) (lf 140752589668568) (lf 140752589668568)) (node (lf 3449251) (lf 129757942218856) (lf 3449251) (lf 3449251))) (node (node (lf 794653) (lf 7896071233846752313360) (lf 794653) (lf 794653)) (node (lf 8486466154191170060422) (lf 9298239982621621616704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 130851414065166) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440975))) (node (node (node (lf 1335435) (lf 1144003925214478352) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1144037459110920220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 8707691955289546227748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515577) (lf 900814488709169196) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 138005084799024) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 9445615772429915291704) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543153) (lf 109963242962996) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 9445399575458545303564) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 9445840970003470270552) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927598900822020) (lf 139647641436176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012101) (lf 116561923440716) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 6789149498030877360148) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 116561319460892) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 783713201815928862) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 738675561106538518) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798484) (lf 9445777891021384646692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 81604190059559036492267526) (lf 107215269249088) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548443) (lf 138550008840236) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 972885282054144068) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841393) (lf 108864805060676) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 5973155863) (lf 864770297587531792) (lf 5973155863) (lf 5973155863)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (lf 3178801)) (node (node (lf 12416508069) (lf 819750793317302300) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 16107044942) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 7969885233938512265236) (lf 139104396091621) (lf 139104396091621)) (lf 3375473))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 11006861348) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390070) (lf 8781623047872106397734) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 26939175854093) (lf 1080976073842098252) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1130538759688732742) (lf 6375989279) (lf 6375989279)) (node (lf 141304358772929) (lf 130855172161606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 855771350710796430) (lf 6641602564839673528336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 9002677718788222386190) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 11745452171) (lf 954863182198259740) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339913230) (lf 139653010145376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826572574767) (lf 9003074038853966594068) (lf 69826572574767) (lf 69826572574767)) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 864780748316999696) (lf 548871) (lf 548871)) (node (lf 34637904994343) (lf 123151745400860) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007239381) (lf 1062934733606715404) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084202605) (lf 140747555733526) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13624500363) (lf 918828892922937388) (lf 13624500363) (lf 13624500363)) (node (lf 135802505339063) (lf 8855220876281263800364) (lf 135802505339063) (lf 135802505339063)) (node (lf 614427) (lf 1130538757541249062) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 17180917808) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 1135023667417153620) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 1130534363923857512) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 140753058660456) (lf 3383707) (lf 3383707))) (node (node (lf 532497) (lf 900799095546380304) (lf 532497) (lf 532497)) (node (lf 57729259987013) (lf 9372081002112122585152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 9003056021156922195982) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 107213926793244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622097) (lf 16912449564) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426781003847) (lf 85222083657748) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507124990184) (lf 7969885242734605287460) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 112711552835717) (lf 954862087988478004) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 16845832248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634616894) (lf 118759604551736) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118209782145159) (lf 1135039060579942512) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197744825) (lf 112162266251316) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 7305649320498383061004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 9445840982098098176110) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 819741997224149020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 9932505108) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 131952334995484) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 7822230222052832739358) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 1130511268676403222) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 7305793449980110340134) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96216999387275) (lf 12885450816) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564827) (lf 7379517380278345973806) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (node (lf 70927023743041) (lf 9076689904751377694788) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 729145) (lf 1080943082922541072) (lf 729145) (lf 729145)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 15637880999) (lf 1008901980485435420) (lf 15637880999) (lf 15637880999)) (node (lf 130306960629901) (lf 123159530176596) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 127553281785876) (lf 139104396091565) (lf 139104396091565)) (lf 3195253))) (node (node (node (lf 13355901063) (lf 86866653634590) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 10603839518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 1130533259848810532) (lf 5973385289) (lf 5973385289)) (node (lf 140204310323415) (lf 12348489776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9731948684) (lf 1135019269370642508) (lf 9731948684) (lf 9731948684)) (node (lf 8389107741) (lf 8265060175009817395246) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 15570526312) (lf 15101321375) (lf 15101321375)) (node (lf 141303419248833) (lf 8560262136579375169606) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 47834058006599) (lf 1080969471202017344) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 7969741115451901263886) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 26941055131661) (lf 918839882200645660) (lf 26941055131661) (lf 26941055131661)) (node (lf 16309199059) (lf 9372081028500401651824) (lf 16309199059) (lf 16309199059)) (node (lf 69826438094895) (lf 91269531746326) (lf 69826438094895) (lf 69826438094895)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 107212048023568) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 1008922871206674460) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 747682759824424974) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202545) (lf 91270471270436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 24740957921293) (lf 1008913530458210348) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418967) (lf 7379517379178834346028) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 138001997414448) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 1153049056546455600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116560313360516) (lf 1135024764781297750) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114341567) (lf 139649654702126) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 140753327095916) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 9298077826646756917264) (lf 319523) (lf 319523)) (node (lf 1477237858288345156) (lf 9298122893429356281928) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 15638241481) (lf 6124994653782087483412) (lf 15638241481) (lf 15638241481)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 105564055535644) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 6641602572536254922782) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828891648401546) (lf 13087703092) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953526455) (lf 11543363628) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 1130534360702631992) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953183) (lf 134152767569976) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 963870385950048390) (lf 17046986878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 116560312827956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 828739301008605196) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 10847144907794593103878) (lf 1080950779503951900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053954476615417994) (lf 14227767374) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 7305739396888977145876) (lf 62129722466349) (lf 62129722466349)) (lf 3211625))) (node (node (node (lf 4764852231) (lf 1597468) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1130531059885998102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 9445624769733565399078) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6420178585566483398790) (lf 963880277192015939) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 70926889394241) (lf 130855037943876) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1269907) (lf 6420178585559972954128) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 134149814779916) (lf 15369543845) (lf 15369543845)) (lf 3473719)) (node (node (lf 1908901) (lf 1144009971319816220) (lf 1908901) (lf 1908901)) (node (lf 1062970472097464460) (lf 131955757547606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 135249863294996) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619))) (node (node (node (lf 1187973) (lf 1008913529518686238) (lf 1187973) (lf 1187973)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 91269867372582) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280365782) (lf 13153894448) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12013707411) (lf 131948912164931) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 15973179502) (lf 1843297) (lf 1843297)) (node (lf 9482770506746634698944) (lf 9445831952908610863174) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6509813789) (lf 783705505234534416) (lf 6509813789) (lf 6509813789)) (node (lf 98531217821735768226848834) (lf 8265105220901695832128) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 101164599672846) (lf 16577847527) (lf 16577847527)) (lf 3342663)) (node (node (lf 59926672416781) (lf 1008911876090232860) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 1130485979237498892) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735783) (lf 8781478923887937257494) (lf 140203907735783) (lf 140203907735783)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 1008923970718318620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1130512367651176462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084153393) (lf 972867685371478052) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 81000834017446539126980612) (lf 1135014320024813612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 138004279394352) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 1108016358136594480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 12819226783) (lf 7822284277342989189172) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 7231790286609372577804) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 135256305746036) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 14564270279) (lf 131954818023496) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939)) (lf 3359067))) (node (node (node (lf 1155205) (lf 112163272884252) (lf 1155205) (lf 1155205)) (node (lf 11216124835161333678124) (lf 8264916051025648255006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215052822) (lf 1130531059751780372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603766799) (lf 900827140743299136) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558540946620442) (lf 123156845821996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 891820488761327684) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 9445777902016500924472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825393685) (lf 1144052852273938499) (lf 3825393685) (lf 3825393685)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062926485121531916) (lf 7852564549) (lf 7852564549)) (lf 3506477)) (node (node (lf 15503581351) (lf 864785690750451740) (lf 15503581351) (lf 15503581351)) (node (lf 12249052438445024641036) (lf 1144031961552699470) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873101) (lf 107762072190996) (lf 132507057873101) (lf 132507057873101)) (lf 3195245))) (node (node (node (lf 1171591) (lf 139646432993308) (lf 1171591) (lf 1171591)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 891802896575283236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 130853024677926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 783713206245908614) (lf 112155421147203) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9224227824150015983770) (lf 7527136368864564609070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 1044943975603830854) (lf 6376054863) (lf 6376054863)) (node (lf 141304359002337) (lf 9445795923012080205892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 3154485291) (lf 98961281417244) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339946054) (lf 131956428636256) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298226494919463764140) (lf 9445705824631253565460) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 109960827551876) (lf 13087522846) (lf 109960827551876) (lf 109960827551876)) (node (lf 65424767508503) (lf 9372026940224896368670) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374647496) (lf 11141341222) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050110474928310) (lf 1062958370958917680) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7748434236364146507923) (lf 139646433083459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 17181925504) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847))) (node (node (lf 4362330129) (lf 810727102998806544) (lf 4362330129) (lf 4362330129)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9445624756539425865742) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 130303739076749) (lf 1144019866924613660) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 85221546786828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374758) (lf 7969885235038023893014) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 89619861569552))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 1080976068271767580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 16845471756) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144045712696983726) (lf 130851950936086) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624254603) (lf 1144021518340046878) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 7527055302971760164908) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 1071947981182058534) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 15972810800) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 8855401021365870575662) (lf 8523341879) (lf 8523341879)) (node (lf 140752589652184) (lf 1130537661385048152) (lf 140752589652184) (lf 140752589652184)) (node (lf 3482023) (lf 130857453863016) (lf 3482023) (lf 3482023))) (node (node (lf 4362313745) (lf 8265006115321614434320) (lf 4362313745) (lf 4362313745)) (node (lf 1035945575395639430) (lf 9372026958916594040896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 135249460641806) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3457359))) (node (node (node (lf 1597579) (lf 1144021517400522768) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 16107044892) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 738675560972320788) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 7305793448880598712356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743109) (lf 1135002771931029550) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953558581) (lf 7896107278036934131756) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1130511270958104632) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 108863999754296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 70922862534705) (lf 9371846808334429126708) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 82472767504396) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9445831971600308535400) (lf 3227941) (lf 3227941))) (node (node (lf 12148121765) (lf 774706000279355420) (lf 12148121765) (lf 12148121765)) (node (lf 15638143177) (lf 117661435084876) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 91269397528596) (lf 16040943787) (lf 16040943787)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 117653516083228) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 8855220868584682405918) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1130493676490096662) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 11140464678) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 81605370723237347941498886) (lf 954870336271843392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2056381) (lf 139649520484396) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130522266879852612) (lf 15101305037) (lf 15101305037)) (node (lf 70927023841377) (lf 8560181070686570725444) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 466965) (lf 900799095143366672) (lf 466965) (lf 466965)) (node (lf 1630403) (lf 9371810780636921724982) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9445615748240659480588) (lf 15638241477) (lf 15638241477)) (lf 3211569)) (node (node (lf 1368229) (lf 864786790262095900) (lf 1368229) (lf 1368229)) (node (lf 130306960629957) (lf 16912449614) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 9076689878363098628116) (lf 132507057823949) (lf 132507057823949)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 8855355976573503766558) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 16845668388) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 9445777892120896274470) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3288473615) (lf 13690830915) (lf 3288473615) (lf 3288473615)) (node (lf 8389107765) (lf 9371810776238875213870) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 14496784472) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686305) (lf 134153707094086) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999886538786652302) (lf 7084324422609508073488) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 8265060184905422045248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 675618012652552206) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 15772016811) (lf 1008906378532012060) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 9372081019704308629600) (lf 1728595) (lf 1728595)) (node (lf 62129856700463) (lf 9445795896623801139220) (lf 62129856700463) (lf 62129856700463)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 131948912164892) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 1130533258238197772) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 8781623039076013375510) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 138001057775664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 1044953867785797680) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 116558232961156) (lf 1144030862041055299) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575607) (lf 9371954891426951331886) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 130857722298476) (lf 3195149) (lf 3195149))) (node (node (lf 794641) (lf 109960827043856) (lf 794641) (lf 794641)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551784008) (lf 9445777878926756741134) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3424597))) (node (node (node (lf 1089541) (lf 95668450738204) (lf 1089541) (lf 1089541)) (node (lf 62126769446959) (lf 17046683676) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 137998641790996) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753663541484) (lf 8707755005684329529380) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 774698310208405636) (lf 1008905283517022260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1405158271937331252) (lf 112161729380396) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 1130522266074546232) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 127555697705016) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197728441) (lf 1008905279020580916) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1368103) (lf 864777994168942620) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 131955086458956) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478797) (lf 972858889278455828) (lf 68726792478797) (lf 68726792478797)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 131954482479132) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 98966650126366) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 10403102742) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 107763280150566) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056383) (lf 819750794927980590) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (node (lf 70927023611969) (lf 118760409858116) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 237595) (lf 9663905808) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 1908903) (lf 1080959575597105180) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464516) (lf 131955623329876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 129752305074196) (lf 132507057627309) (lf 132507057627309)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 107212987547678) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1144001175227056158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 1130534359360454692) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323383) (lf 972878680487821360) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1204243) (lf 1144026463994478659) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 112161863598126) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 16846225512) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124345056) (lf 9076770970644182138950) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 253981) (lf 9297933711458680799248) (lf 253981) (lf 253981)) (node (lf 56630151028807) (lf 12885540928) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577798375) (lf 9529851918) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 26941055082509) (lf 105558351282204) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 139654889193596) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 882787994900496406) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 954870333050617872) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 1080980466318344220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 1130494775464869902) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186217) (lf 828752495148138532) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143965709) (lf 1080971124496269356) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1269808) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1071986461069115440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 1135024762163740739) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 7379517383576880857140) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1130538762373087342) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 134156391448686) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 9664315408) (lf 1351843) (lf 1351843)) (node (lf 119310502125765) (lf 9371909869724328706120) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145161) (lf 675621311187435540) (lf 16175145161) (lf 16175145161)) (lf 3473751))) (node (node (node (lf 2483200005) (lf 105557613084700) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672337) (lf 6715389548831227346974) (lf 62125695672337) (lf 62125695672337)) (node (lf 103366625961301253300994070) (lf 10403086356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 129753378816036) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 1135006073083625524) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953526453) (lf 8265105209906579554348) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1130537659237564472) (lf 6510321693) (lf 6510321693)) (node (lf 141304358887647) (lf 135252279214136) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 963870386419851398) (lf 17046683715) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750441922748) (lf 117659824472116) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 891789696731316236) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 10847144912192639614982) (lf 10603446300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 1008923970718318670) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 101165002326036) (lf 68726792233005) (lf 68726792233005)) (lf 3228009))) (node (node (node (lf 2617434119) (lf 138549404860444) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1130537656955863062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 118758396592166) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 711647915559436422) (lf 1080973874818842696) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1400987) (lf 8855256906177794457646) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 16845946950) (lf 6510338127) (lf 6510338127)) (node (lf 70926084087873) (lf 134153572876356) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1269899) (lf 6715326490739862650896) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 123157516910646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 135249326424076) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 1908921) (lf 819754091852234780) (lf 1908921) (lf 1908921)) (node (lf 8707854107422429315212) (lf 9372026971011221946454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 140747421515796) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342711))) (node (node (node (lf 13490069637) (lf 1080971123556745246) (lf 13490069637) (lf 13490069637)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130504672680280102) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365750) (lf 972885277557686320) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 1008901980485697582) (lf 16980091061) (lf 16980091061)) (node (lf 12987084341976450695256) (lf 16846274670) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1157564758318907584) (lf 9445840960107865620550) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 253969) (lf 7895990169053459496976) (lf 253969) (lf 253969)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 9002839848374808018958) (lf 16040911047) (lf 16040911047)) (lf 3375433)) (node (node (lf 59926403915789) (lf 1080969471201902620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 738675560435449868) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 107762206408726) (lf 132507192058031) (lf 132507192058031)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260774) (lf 14362001436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 10403037198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323242088) (lf 1062939679261065252) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136398098442) (lf 864786796906020910) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 130849266073627) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 7305793459875714990136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 7305577262904345001996) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 140753863966836) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 131951059927056) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 138551887888456) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 1220741) (lf 5235040284) (lf 1220741) (lf 1220741)) (node (lf 11216124826914795126800) (lf 8855211861385427648542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 1130533258775068692) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 140748495257636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43432789811215) (lf 918839882200670272) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 9298167914032467279916) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130512371275055172) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 9003074058645175894072) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972877333) (lf 1144052856904466556) (lf 5972877333) (lf 5972877333)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1098955282677366796) (lf 7852564517) (lf 7852564517)) (lf 3408175)) (node (node (lf 15503646887) (lf 918828887084204060) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285601153036) (lf 15033172046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873069) (lf 9002893894868871446548) (lf 132507057873069) (lf 132507057873069)) (lf 3244397))) (node (node (node (lf 1237127) (lf 139651063988252) (lf 1237127) (lf 1237127)) (node (lf 64324987297813) (lf 8855301933377975222302) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1130512369127571492) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 783713206178758790) (lf 954875276826345539) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548349) (lf 864786791201767470) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1130531063107223622) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002305) (lf 118760544075846) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2080563215) (lf 8264852992934283558928) (lf 2080563215) (lf 2080563215)) (node (lf 117111747289221) (lf 138550679928886) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 9445795892225754628108) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 11745468587) (lf 1008905279020367900) (lf 11745468587) (lf 11745468587)) (node (lf 12322848423038629232654) (lf 9298240000213807661152) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007367613317292) (lf 9003056024455457079316) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 138549069316126) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687688) (lf 16845684774) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372058511608756486326) (lf 1153030364848504880) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220629) (lf 139651063988302) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 8855392014166615818286) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 1044953871208480856) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 134154915053656) (lf 3285391) (lf 3285391))) (node (node (lf 6510092319) (lf 98965710602256) (lf 6510092319) (lf 6510092319)) (node (lf 1035945575462789314) (lf 9298167925027583557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 118756785979406) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 846771849111306380) (lf 13422362652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 137998104920076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017710) (lf 9076689879462610255894) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107212047613968))))) (node (node (node (node (node (lf 286725) (lf 878297594512916496) (lf 286725) (lf 286725)) (node (lf 1062952877763625100) (lf 13690830876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 972862741059141644) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 134150485868566) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 810742501865848876) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 783720898397323308) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007711) (lf 1130534359494672422) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 16375513136) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840616371454885892) (lf 14227767363) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1130538760896692312) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 134155988795496) (lf 3514795) (lf 3514795))) (node (node (lf 6509797393) (lf 8855301925681393827856) (lf 6509797393) (lf 6509797393)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 140747018862606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539279))) (node (node (node (lf 1335443) (lf 107212987154460) (lf 1335443) (lf 1335443)) (node (lf 26941189365777) (lf 1135039055815114780) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 107763145932836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112709673787525) (lf 1144021519413788718) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825655861) (lf 109962706092076) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9076689898154307928120) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (node (lf 8657575993) (lf 7822338320538517733428) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 9002686724887965515788) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 9445840978799563292776) (lf 3260709) (lf 3260709))) (node (node (lf 11611185285) (lf 783713199668314140) (lf 11611185285) (lf 11611185285)) (node (lf 1044953874296258756) (lf 123158993305676) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 9002758786880050085908) (lf 15772246187) (lf 15772246187)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 117660831105052) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 95668115193886) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 85222217875478) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 972868784883105830) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81605370723245044590043142) (lf 1008913531800387648) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1564851) (lf 98967723868206) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1044942876092203076) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841345) (lf 8781541999571487998020) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 729109) (lf 79170071920656) (lf 729109) (lf 729109)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 108861046964236) (lf 15638241445) (lf 15638241445)) (lf 3244337)) (node (node (lf 15637733541) (lf 95662746484764) (lf 15637733541) (lf 15637733541)) (node (lf 121509793800333) (lf 17046683726) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 9445624759837960749076) (lf 132507057823917) (lf 132507057823917)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 878307491057238046) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1130522264732368932) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 9445840942515679576102) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3288473613) (lf 13691805772) (lf 3288473613) (lf 3288473613)) (node (lf 4094009373) (lf 7896107279136445759534) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 16846094424) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686273) (lf 135253218738246) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552459926) (lf 7527046280379342618640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 90169483231246) (lf 7986798631) (lf 7986798631)) (lf 3195205)) (node (node (lf 8633859947400709554314) (lf 12214255644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 138554572243056) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324303) (lf 9445831925420820168724) (lf 69826438324303) (lf 69826438324303)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 918841536031588368) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 639004) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 1130534357749841932) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202601) (lf 9445795897723312766998) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1155085) (lf 954870334929666092) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 8264952087519248678956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 138001863180336) (lf 1827037) (lf 1827037)) (node (lf 70926889558077) (lf 1062968266563715120) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 116560313360530) (lf 14362001475) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575599) (lf 131953073193006) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 134156257230956) (lf 3244301) (lf 3244301))) (node (node (lf 794689) (lf 8855355968876922372112) (lf 794689) (lf 794689)) (node (lf 57730333745221) (lf 116561655005256) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 9445831922122285285390) (lf 16175145191) (lf 16175145191)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 98966985670684) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688721) (lf 1144052852273938460) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232641372183) (lf 1130504671472320532) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663541480) (lf 9445624768634053771300) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 918813498284261508) (lf 1080962877555081268) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106115288719541) (lf 1008900880974069804) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 129754720993336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963857191810515078) (lf 16912449603) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115624304824) (lf 12080234548) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 7969732107153134878732) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 10846928735012479320070) (lf 918821190502694940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 138552156323916) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1062930883168043028) (lf 68727060930637) (lf 68727060930637)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1335324) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 9371756724247253647390) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 108862791794726) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387271) (lf 1135014321366990912) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466539) (lf 7822239238048180518958) (lf 1466539) (lf 1466539)) (node (lf 1135030266232471756) (lf 1130538759554515012) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889525345) (lf 127556503011396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 253979) (lf 1134986279256293392) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 1008906378532208694) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 1515685) (lf 11677319196) (lf 1515685) (lf 1515685)) (node (lf 990904631520952460) (lf 123159664394326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590573) (lf 130851816718356) (lf 139104127590573) (lf 139104127590573)) (lf 3342709))) (node (node (node (lf 1187975) (lf 954870333990141982) (lf 1187975) (lf 1187975)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438565960) (lf 1130537657895387172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 1062950674377408560) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675923) (lf 116553870327875) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 9298077843139431333934) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 15838961772) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124345024) (lf 9003056051943247773766) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 2080612369) (lf 7084333429808762830864) (lf 2080612369) (lf 2080612369)) (node (lf 43435608825863) (lf 1144019866924728384) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257863) (lf 972855590743572494) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 59926672416805) (lf 954868679756480540) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 698136016963354636) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 10066722838) (lf 140203907735787) (lf 140203907735787)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 1597573) (lf 1597573)) (node (lf 131403384971407) (lf 14227767324) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 85221681004558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 891802890870849572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217707533) (lf 11544059948) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 2056240) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1099008059235991600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691241495) (lf 1144031961552699459) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 8264961099116549947444) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 78074720927756) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 135255903092846) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 8855446071655795523656) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 82473304375316) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 107215269134364) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446929) (lf 7084324430306089467934) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 16845537300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 130852890460196) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105565532897460) (lf 8855401020266358947884) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 1130538758749208632) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 140749837434936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026205551422750854) (lf 17047249022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140750441922744) (lf 123157382692916) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 9395634188) (lf 7315693637) (lf 7315693637)) (lf 3375405)) (node (node (lf 12282355879) (lf 1134993975837704220) (lf 12282355879) (lf 12282355879)) (node (lf 59928551661581) (lf 1080981565829988430) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8707691946493453205524) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260777))) (node (node (node (lf 4764917767) (lf 138546787147804) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 7527136360068471586846) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 137999715532836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 127554489745446) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 783705509597364358) (lf 13422362691) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 972886381565771846) (lf 8523620447) (lf 8523620447)) (node (lf 14167680482237615964224) (lf 135253084520516) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 1946329101) (lf 7084261372214724771856) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 9298167919530025418806) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 8707836057283482812428) (lf 7449944167) (lf 7449944167)) (lf 3522871)) (node (node (lf 127555698213028) (lf 864790088797028380) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062970472097415308) (lf 138552827412566) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 8707836061681529323540) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 1646725) (lf 10940039198) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 131951999451166) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 1130511269750145062) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280234678) (lf 13288128560) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12013723795) (lf 138546787237955) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 11677581358) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490649) (lf 16846323828) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075))) (node (node (lf 532511) (lf 8855220860888101011472) (lf 532511) (lf 532511)) (node (lf 98531217821732469624815622) (lf 9371909865326282195008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015)) (lf 3408201)) (node (node (lf 90673421238059478307651596) (lf 12885426204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610181) (lf 1130493675819008012) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 9076680872263355498518) (lf 140203907735727) (lf 140203907735727)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 1134996725959720976) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 15033171996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 16845488142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577380161132323242032) (lf 1098968476816900132) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 81000834017453136398098436) (lf 878307492130979886) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 130852286480432) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 107764488110136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488019) (lf 1135030262339436640) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 105565196386356) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 8707529812508821061644) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 140753998184566) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927599370608674) (lf 9298239956233342550032) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906181) (lf 139651399532616) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 9002749779680795328532) (lf 15906726091) (lf 15906726091)) (lf 3473755))) (node (node (node (lf 1351813) (lf 13086867484) (lf 1351813) (lf 1351813)) (node (lf 11216124835161333678096) (lf 94568603549726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441748119) (lf 1130537656821645332) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 8707836070477622345764) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 918841539252813888) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548467) (lf 9371954890327439704108) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 13154607172) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 9445831945212029468728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 466967) (lf 711647907975233552) (lf 466967) (lf 466967)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 101164465455116) (lf 6778560549) (lf 6778560549)) (lf 3457327)) (node (node (lf 100617059360903) (lf 1080958476085461020) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871749) (lf 1135030259721961550) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 9076680871163843870740) (lf 139104127639725) (lf 139104127639725)) (lf 3162479))) (node (node (node (lf 1368199) (lf 774708756708950046) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337364) (lf 105563719991326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 11006148635) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975031351) (lf 135251071254566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 954875284275494988) (lf 1187857) (lf 1187857)) (node (lf 8389140541) (lf 7822284274044454305838) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1130534361642156102) (lf 6376054815) (lf 6376054815)) (node (lf 141304358904033) (lf 127556637229126) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 86441664369572064459407374) (lf 86871082516496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 139650191573046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 5534689832924518449166) (lf 7986864231) (lf 7986864231)) (lf 3391803)) (node (node (lf 11611234443) (lf 12080021532) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 9372026976508780085344) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 9076843000750429503508) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 1134993975838007326) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 139648580960286) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671304) (lf 1130522264866586662) (lf 123159866671304) (lf 123159866671304)) (node (lf 1024123) (lf 14496235568) (lf 1024123) (lf 1024123))) (node (node (lf 3557007381) (lf 963886874261880899) (lf 3557007381) (lf 3557007381)) (node (lf 8523358271) (lf 116559910174766) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 1130531064315183192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 135254426697816) (lf 3350935) (lf 3350935))) (node (node (lf 237585) (lf 100065222246416) (lf 237585) (lf 237585)) (node (lf 963880284776317062) (lf 9371954901322555981888) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 127552879132686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 1062952877763674276) (lf 1144024264971190300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762089264516544363790356) (lf 1130504670935449612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 118757322850326) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878288798419763216))))) (node (node (node (node (node (lf 90119) (lf 878300893047848976) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 1135019264605519900) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 1130522263121756172) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946281) (lf 135249997512726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 900814494413422636) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 8264925065921484406828) (lf 135802102669491) (lf 135802102669491)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 16509747248) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 1135023662652096579) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130533264412213352) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 135255500439656) (lf 3547567) (lf 3547567))) (node (node (lf 6510092317) (lf 105562780467216) (lf 6510092317) (lf 6510092317)) (node (lf 48933166964805) (lf 139650862661696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 8781623034677966864398) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375445))) (node (node (node (lf 1597587) (lf 94568939094044) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 1144046255204073500) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426915254295) (lf 1130494775867523092) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837160) (lf 108862657576996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112711552868493) (lf 918833290969448500) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 9371846803936382615596) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 12349300792) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 9445624779629170049080) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118209782210711) (lf 1135039058432458864) (lf 118209782210711) (lf 118209782210711)) (node (lf 8657575985) (lf 8265060178308352278580) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 6789140486433576091660) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 9445804952201567518828) (lf 3309861) (lf 3309861))) (node (node (lf 12148056197) (lf 810734797835190300) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 9298167931624653324364) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 828743699055116308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 123158389325852) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1130504671606538262) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 101166210285606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130531062973005892) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 9002902928456405270596) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 5973155861) (lf 1008885487810871312) (lf 5973155861) (lf 5973155861)) (node (lf 1728707) (lf 7896125297933001785398) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 8707754992490189996044) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 1515687) (lf 954858784151683100) (lf 1515687) (lf 1515687)) (node (lf 130305886822541) (lf 117661971955796) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 118757188632596) (lf 139104396091597) (lf 139104396091597)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 918821190502998046) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 1080950779504345118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 1062939682415673380) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421687) (lf 882806686598234160) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9731956877) (lf 1135019264605519939) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 15570108443) (lf 17114603743) (lf 17114603743)) (node (lf 141304224555201) (lf 140750776959046) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552459918) (lf 8855211853688846254096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 1008911876090347584) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 91268994875406) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 1417261) (lf 1135007169977434140) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 139654083887216) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291535) (lf 90170020102166) (lf 69826438291535) (lf 69826438291535)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 89619861979152) (lf 1138821) (lf 1138821)) (node (lf 61026184060943) (lf 139646433083420) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 1130537656284774412) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 9445840933719586553878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932939) (lf 1008900885470511148) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 108862053597232) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 1071975465952673840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954862087049461892) (lf 14362894422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 138550143057966) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 135255768875116) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 12101532535098123534404) (lf 117661166649416) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175145189) (lf 9445840929321540042766) (lf 16175145189) (lf 16175145189)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 107214463729692) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 6420241643651337650206) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426780905495) (lf 1130511268542185492) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663525096) (lf 118758262374436) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 1080958476085739564) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 130854232637496) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870386419851410) (lf 16913031292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1153027620231151800) (lf 8265096207105371308084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 10847144912193109418018) (lf 86866653331484) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 1098959680723877908) (lf 68727060930605) (lf 68727060930605)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 548892) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 7527091324072197799966) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 972862741730230294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 7969885243834116915238) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96217938927759) (lf 1144021520621748288) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 13288128539) (lf 1826911) (lf 1826911)) (node (lf 70926889525313) (lf 129755526299716) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1302683) (lf 6346391609265000529936) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 12214452278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 130851279847436) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 15637880997) (lf 1135002771930857500) (lf 15637880997) (lf 15637880997)) (node (lf 1062962225558880396) (lf 9298167937122211463254) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 134150351650836) (lf 139104127393965) (lf 139104127393965)) (lf 3162487))) (node (node (node (lf 1646727) (lf 963857187447791646) (lf 1646727) (lf 1646727)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1130538757407031332) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805189939383) (lf 891820483057057840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659219) (lf 117653516173379) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 9371864819434403758126) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 16846258284) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124213952) (lf 9445777909713082318918) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 4362330141) (lf 7379481334988652527632) (lf 4362330141) (lf 4362330141)) (node (lf 47834057990151) (lf 116561118134336) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1098956382188994574) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 33538393350157) (lf 963875879145439260) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 101165136543766) (lf 132507192090799) (lf 132507192090799)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 1144030862041055260) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 1130504671069667342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084186161) (lf 11006246948) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 138003205521456) (lf 1827027) (lf 1827027)) (node (lf 141304224653533) (lf 1153051255569743920) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838725143) (lf 15033720928) (lf 5838725143) (lf 5838725143)) (node (lf 17114325175) (lf 100067638165556) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 6124985642184786214924) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 140753461313646) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 123158724870216) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 8559964871516177481748) (lf 1925227) (lf 1925227)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 112155286855708) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 7527046288075924013086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 1130522263658627092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 516123) (lf 117659287601196) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 1153022670079524920) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 8781623057767711047736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 188437) (lf 1144052854756982908) (lf 188437) (lf 188437)) (node (lf 140750441906360) (lf 9298167918430513791028) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 972854491231944716) (lf 7315693605) (lf 7315693605)) (lf 3391789)) (node (node (lf 11745419399) (lf 810742494416699420) (lf 11745419399) (lf 11745419399)) (node (lf 12249124504285601153092) (lf 14362001486) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091627) (lf 8781478922788425629716) (lf 139104396091627) (lf 139104396091627)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 138551552344092) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 864777995108745246) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 129753513033766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 783713206245908618) (lf 13423370312) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056347) (lf 9371765740242601426990) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130522267014070342) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002353) (lf 140750642741316) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 85837127663780156267462668) (lf 7379409277394614468624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 8707908114877520871436) (lf 7986815079) (lf 7986815079)) (lf 3178809)) (node (node (lf 1400875) (lf 918833285130780700) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 139652339056726) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 9002983966861419020308) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075))) (node (node (node (lf 1646737) (lf 10603749406) (lf 1646737) (lf 1646737)) (node (lf 65424767508519) (lf 9298239963929923944478) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687700) (lf 1130512369261789222) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 972886377069330480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 138551552344142) (lf 14161207443) (lf 14161207443)) (node (lf 1135012671898681516) (lf 1135002771931119662) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 141302345474265) (lf 16846340214) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195139) (lf 129756868477016) (lf 3195139) (lf 3195139))) (node (node (lf 794655) (lf 95667175669776) (lf 794655) (lf 794655)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 130303739125901) (lf 1135012667535654940) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 108861718052886) (lf 140203773452463) (lf 140203773452463)) (lf 3277185)))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260750) (lf 1135030259721961500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 1071941932995690510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 101166076067876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743115) (lf 107214061289518) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653868811560468630) (lf 9371810775139363586092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 130850138996784) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 9076680890955053170744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532435) (lf 1135030264486920288) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9445831962804215513176) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 138548129792016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 13690847308) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 9076536755975767752724) (lf 15906726059) (lf 15906726059)) (lf 3490139))) (node (node (node (lf 1613957) (lf 116559171977244) (lf 1613957) (lf 1613957)) (node (lf 11216124835161333661712) (lf 7084333437505344225310) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610110881991) (lf 1130538756333289492) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 9445705833427346587684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863667727) (lf 105558351306816) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 16845930564) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 9445840952411284226104) (lf 2105473) (lf 2105473))) (node (node (lf 729111) (lf 810727101253779472) (lf 729111) (lf 729111)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8707691942095406694412) (lf 15906709733) (lf 15906709733)) (lf 3522863)) (node (node (lf 8486322024707295297670) (lf 11543085084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1144037459110920270) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 108861583835156) (lf 130307900154029) (lf 130307900154029)) (lf 3285391))) (node (node (node (lf 1630343) (lf 878296495940796446) (lf 1630343) (lf 1630343)) (node (lf 101716973740197) (lf 109961766567966) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 11007123492) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086116386390102) (lf 140748629475366) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1140973581) (lf 1008918479804039244) (lf 1140973581) (lf 1140973581)) (node (lf 4094074925) (lf 8855301942174068244526) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1130537660177088582) (lf 8523604047) (lf 8523604047)) (node (lf 141304358904001) (lf 129755660517446) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122606218043535) (lf 6420241635954756255760) (lf 122606218043535) (lf 122606218043535)) (node (lf 7822338331541218279556) (lf 109964048269376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 81373390077966) (lf 7449927751) (lf 7449927751)) (lf 3473723)) (node (node (lf 15772000427) (lf 100060793061404) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826572574799) (lf 9445777882225291624468) (lf 69826572574799) (lf 69826572574799)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 7084333445201925619756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 15570108464) (lf 1040507) (lf 1040507))) (node (node (lf 5704491029) (lf 1008922877850550356) (lf 5704491029) (lf 5704491029)) (node (lf 4228309039) (lf 9371900848231422787630) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1130533263338471512) (lf 140752589668572) (lf 140752589668572)) (node (lf 3416479) (lf 140751984918616) (lf 3416479) (lf 3416479))) (node (node (lf 532509) (lf 864770298527350800) (lf 532509) (lf 532509)) (node (lf 1035937878814244998) (lf 131954281152576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 1062944631225090188) (lf 954875276826345500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 1130511268005314572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374702) (lf 127553416003606) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 774708755769425936))))))
set_option maxRecDepth 524288 in
private def p25889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x419e2778fb6a09341243995065801a00742a6840d06c5418e131810ea0c319d433b85711f65417e3d08730a0bb12641e5505b8a5a161a82cc5710cf6415e28f86028883110421e84a8a0ab161c7e887aea0a708340d850518322156c2854fd38a3e193a7c5c3390a720fd41a8445786860e5c7e9445588aa125c22b406b80d63e2a827c3f706a141362a6840d1fa91cfe1a0873ea09709f481e50498ec21edc2c1429d8ac610bc1ba429b85360b1414e50478072039c80d4fc7831e3f1a81ec191207941160c8820b0362030439790438fa21c3a820c011001a04aa81fc00d025940f62ad805303650dee1a1837a84e301941bf426d84e20af4136503b898240e627284faa06f110c1bd41338926123418b86b8825f04cc00c812ea06b03bc08446598c7e2852329c4c108ea13ea2edc6590a22194a2ebc5db0a1e175a819c4c50dc613fa818c4fb09ce1bb4280502f8ab2161a816c55103511f76119847e8e77084c3ee87df0e7540ae03f80aaa05318cc32850278c661534328428985820aec0b3c4e902cd0a1e144828705b140961898294a04703bc09650179d563abc3038eac9e8b084c33f8f448e6f405c39b50218a923d920cfc18f005e07cc0cf4165829e0c3c79881651ffb03bc0874d159ffa34540728d6aa03f166c2ec501d80fe035280dc07f015d19e634186810ddd19d633a85190cf140667408e830c0e39fa80bc7df0fd91f0e0a787c3095140562bc81be97bb05f45ee5013861a3e02808ca750bbe29a2807c17302fa26ca281c2bf058e0cca280c503091a1402806c27f0fab1fbc3a7c7d50e9d402e2b886af0ce54026339867105261142803c17d031227d2802c4e909f5400e0c4817302fa26aa800c18b1fff05f450e4ffd81c6037c69a4faf83163eba7fdc07f01593fe60a980ac87d30fa431d4ff780fe034a7fac6af0bf13fce0cb81dd00513fc679881089fdf09dc0d94fed861a0cb27f5c33b00ae0dd23e5c7250f7e1f2a7f4c1950aea14a27f3c05901d13f962008fd49fc71f443a24fe183623f7e2ff87ae9fbb1f5c3a04fdb8032007c0694fd983b60862659ccb304aa30f27ebc7e10f171f543c54f3b8cfa3cea7eac341073e3f4e01f83628c6b14a4342863509510d3e19c834e9a3300bc01b8d189fa31f5c3b54fcf831e067a7e6c05b00f13f2e10c85fc9f9315a42ca4fc784aa14cc01981a09f8b14c41c685869f87193434f4fc181de042a7dfcfb7063a0c6406c40b589de0c7435d40b18162003c05a4fbd898e0d541e6466d8d0613ac33686b89f77192432285289f730b9c2d986909f6f053c0b246a18d060c4427386e10d7215c417784c50d42166c0884fb389ce3eca7dac4bb0b5a3cea7d9c6830dc23ec618886ba97bb05cc4d84bdb8d822f825bbcbdb16fa2ddc3608b7a97b73ec45ee86c517b53ec636486cf17c53ebe0be818913e11be626586a0866f1b1c2ef8f1682231a0434f86a10c66151c294410d821a00440884335866e0aec19a46f780920d7a005c00b0df21bda7d6c5a107610e0e03483829f573cdc3d14383868611342bb83829f53150c1ae47578c1e15542c446fb8a66067a37ac3170d6d141e3ab87590dea1bec3e787b50cc6141c2c34f998c660a3c33b4009801200047cc424d849a0b627d3c4c707a13e9600f812c9f473cb45028095137d3e8607781308d7b1a0c35e4f9f8682064c02580289f3b076c0fd47bd8fae1ef260fcc21183e12a27cdc55100960d823b3c7a10ecd1c863ec87208e5318cc33b42658ada3e52023c0ef008e099408746fd8dfa1ca2045c15301153e6629885871ed20d423cbc7bf0f2d3e5e1a1837c9f2b0d0c1bf4f938ae615ec10d4f8b86863e2a38ec7030e393d1e7a387829f23166c2fc4f8f87b63e367bc87da9f1715ec1bf4f89832a06fa7c3c0f502553e16077812a8efb1df43f587a29f07147c3284f8183b6087a7bfc34307051c363e8870c9efb0bbc1994f7b8e6a3de63f5877c8e231efc38847bb8fa21eea7bbc6330c9d3dd626183cc9ee713141798f718d021a823cac7d90ec91e363f5878c8e071c0c3c147918f521e52380c7010f213dbe3b387a10e4d3db61768f508d6f1a0c35b4f6b80120004298834f0b0e3da63b287d90f613d9e0a7815301a53d962cd85d28f831f0430e47498e921f543f04f6383b6086a7b0c56b0b293d7e28686729ebb146428f85f89eb7143428785f88fd315c433947c18fd21fac3e047c58e061f12240c2e509013d6679b87da9eaf19fc26f85df0d4d3d56176832c9ea7065c0cc82d89ea3076c1004f4f875e12a27a6c2bf04353d2e34082f50b9e1a8a4c4c1a305e207ea3e1c0f702c91d1e3ef87468e130d141a384a88dff0f9421a4481897e16bc348447f8cfa0b9c2d7861d0f821f0c38486ff0efa1f74348847f0901255e4c480bf12ad3d262a085948e7f15341b146018e3e17fe3eb872a81b317fc28b860081af035c00b80d88e0f1c1c39f47ab8dea1eac2854f459e8a1aaa7a3c7c70fe13d163f8873d8f8e1cf27a1cb4505462c827a0c0ef00513cfe0a781669e7b0f9c20c4f3b8c3a1a443e18f398fbe1f7279bc7eb0fd13cd619682bd052d3cce3f487f10e121c0c3ed87830d22120624083de9e630acc38bc2eb06591c1638287169e5f353469a860b1a9d3cb67968aab012625a2796c091012e263a795c3ad0795) (q (ReplayFast.packedGroup 6 0x38e4103820d201638d431785fc86e7385c2858de70186389c2ac90f9000a40bc3d787d703221cac0d8820b1aca0dcc6cc805b21ea007c10380d501ce34ac0aa807713f5142e1b990a8836706442ac833b205e1ebc3eb872b0ed642f40d943739c2e43e400281910186389c2ac833b205e1ebc3eb872b0ed641d40d8837504e6082c21081191aca379c02c8fa0800b030c7138e11000a0e2c1c48e2f1c4a071c70f90a1069b00fc2078fc1218d001670890c9038e387c0029042853b0bc47f981fa800b387c70b8d9920fa01740618e270ab20cec81787af0fae1dac1ba8421000a43cc71c40058186389c2ac833b20fa40bc3d787d70ed60dcc1ba84210f6a1efc3ac87cf0f621f643e487650f5a00ec02e829d1bce03bc0988273000a38ec19182ab04a640d2002c05d01de04c4139907d00760c841558253021e0fcc2078411216e389471b8005069a18c428586610c82165c2f285ab0d4a38d471985750c4217e2879d0c701de43ca87fc2ab21fb094c08750c99c22071c86450fb826e379a87cc0c30a5e14c471b904d1c49402e061903d04e6402a87bc7610e6543d60c8833b0e561dac0d9837504e6108409850f3852604c2878c03b1f8143be1d783d0a0fb030c295853120f93f860c88757041a3f82805c1910362081c1068e350ae21abc82b900aa1db359410581b10e661d843db85830c2a38cc2a4908301d1437e2b890dea1d7021c06a50e9806a3f147b4904e9fbf3fbc7ef858692873664695815501ca250a81bc577206d1e263ef8788a09f0ce4298904e84c7098c71250dd86764372873c191042206c2872c33906a1438e2978586a1c306440d95095808a425286fc6af0ce1405603381950526405284ac34101861564817905b0a56425471950dd884a0dd286dc6190b11414e0c89052a1b3103c23c50d78ab641b286ac0651efd434e29885550c1e1612868c52f205d098e319854d04c53fd62cd8ff4a18b01247e050bb8d162f9285cc6150b09429e20284a89c630d0c034844d0701059e26384188187030c718856d02ce0e1484ec34300be0dfa061d09d1c3e030c02d90c6a147429c69547b98fb21ee2061ce3103a6030a84ec1d31c6142660f88535076a423a83fcfdd0475030e06187cd9c5e1c3e0a48e1e873b064484c40c38186389a062c5430739030e85d8e110ace015c0c88e1f0676059c1c28e311c2e42e406285130a2a1434287853f1c661f346b2820b21a206c4396872b0e5e1f643eb87d10eca1d0438790c5213a41fc6cc80ef007600a403d9045018605641eb8f851c6a3d6c2fe831703c2086283fc5431c4a14ac83f803506a5427619082370b6208f23e6ce31018a14fc71985431c4a145428990bb2172384470f8e1702ce0e1486580ef0076427c84e802901ba039c396807b1a561f6401881f1076a1c2c04c47718e66190c3b087cc818b42ec85c8e111c3e385c2b3805703220cec0b383851c62428c6b2820b03621ccc395872f0ec21f5c3e887710e821c3c86890c50b2a15a471a83d706ee0314210815920464282868c0dd01c201e401c8d2aa14742ec85c8e111c3e385c0b383851c62318c62f90cb01de00ec84f80dd0642427439587d70e82428c2ca851b0a3a15a40148e35010e031c1069023047a1104308840b1c7613dc23e509d80ae4272867c6dd219b139c27f50cb9b3243260a18e1ea18f04f46f350c58c0a430e190823ca147181406e80e71a560c8411e823f041a07c48518e34a1831a2c5c250bb839638c21cec40f07391d6e3f5875b05710e562b6839482cf059c71881d3217542fe18886df066541f683e8fd51c4941b60c8906ca17b04641ba507f8a86150483f8e24a177016c85ccde7027a387a85bd07d20e542d628f85fca16309d483a509f807601e20b3c1671c62074c70f80dd1c2e42c484f8078a1670c4479850b18072039469541679c62059c20fc3430ada0e6c1bf441b8836123c20f505f80ae417a857c2ed03f5059e71881d302cd42b60a28d98a15704fc71750a9826e3662853c1f11c6542961a0836282cf059c71350a38c3e38ca850c1431b31059e70f81cb1c22385c0b3909f8746410e0a48e2e82cf387c4c58071027a059c6f3814302923664717907d1f81059e02b813d1bce059c69581430292366471780ef2086427683a8fef04e6420471c50438ace015c19d872d0e661f643b087650ee20dd4210847920e6103c0188e2482cf159c02b81910676317c0738d65028605241058d991c5e06c407787330ec21dc41ba842108f6408c098831502cd1db6821876ca137143c2fe5099836208f47eecfdd0e55425e2888670852b0c2c14a82bd065942561e38364a1070d040229082a0fb103c208907d1c49424e223828f025d417e835905f1fdd424631886609fdf06447f7508f8b3216d2846c0dd01a9422e1f584a8a113146c28e8028a10f081c06a5085867609f414e907520bf417c3b75083878e0d821e2c3c5077e12a21cac543072942062238130a0ff0fe471b507d8a7238da83dc5e317cd41e63eb87ce84c7104c1318654a0ef007c0594fef8aca3fba1cac3950b2907be2cd85fc83d307bc0f482b8873b0d041ce4fd39fa617421cec049073941d60c88567036541ce1f9840f06a238921cec39d06c541c62078fc0a0df03bc6cc506d841606c2835c33b0ac6108c1ba5069863a) (ReplayFast.packedGroup 6 0x3d6c7e4476f8dd20cd23b5c3150ecb13a479f47638ada0a2a3b0c67d1e651d7e2bc90088ebb013c82247598cfa3ed23aac52d21711d2e2ad8fde8e8b182c84c473380ae42c237dc18f0df51cae33e8fb88e331a047e146a18d423eca349c67d0d2506760c7819c8343063c0d041578296055a1a9c33906a505760a6815c835b06440d6437586760dd20d8c191036106be0c881ae8d5b19fc35646a98cfe1aa2353c67f0d4d120633e84808d1f19f4347437786760dda348c67d0d211aae33f86aa853b0e3414e470f8ec61d52385c7630e311a6e3d4869a8df31ea43d346f78f521dea35dc7a10edd1ae63e387788cdb1f7c33646418fbe190235ac7df0eed1a763f5869c8d471fac3a5469f8f7e1fda245c79d09151a763cc848a8d371e7c245466d8f36122a15cc75f057119063ae82b88c7711bc81d45e580ae41d2138c34304e1169e0c9902c87d31a141f4419f8a6e067a2cbc0331a3115ee1a28fac8a171a0437c450786821bda22bc30d1ea9101e3418fb087630d047d440f982a203e21d5c6850c7507960cb81e487031a0c35a437f8d061ae21bec6830d750dc61a283b08353064c0d4435f86820d7a1b2c34106c90d8634385a686bb1a0434f434d8d021a72155c6810d350a2e1a1838084a306641284163829e058a0b4c14f02d105860a7816084f71a04351420586820d820dfc34106b905962bb8e3082bf0c5c33640b58d0602d2061c3411f3501d62658f4a801303940aa894a800b0814713800500ae38440288d6504f6016c0e38e171c3e0024061807500ee06fc14583211b323e140af82ab08e211cc0b28faf130d0aae1028e27000a015c70881c70f990a2e1028e27000a015c86441bf824e06d406b40c3840a389c00280571c2206540288d6504f6016c145807101860aac0778f85018e033c014851b037d0aae1028e27000a015c70881c72195030e1028e27000a015c70881c7051601c41a68e171c3e01446b283210012108413d80c30ab2016c62f8c6304e60a4c0908127036a38e406d85070292050c04382ab1c5e366422082530816043a1a6c2051c4e09ec061838b071238bc712907121950a2e1028e271c2e09ec02d80c300f200fc01d80391c4a0e244a14009840a389c00280571c22071c70f827b00b6002409880ef214100261028e27000a002403880571c22385c0e38e1f04f60c84000833b018609cc1458e2f21f20d3481781430f621ed46cc87d90f7e03bc3b2875920e643fa1a6c2051c4e001402b8e11038e387c061838921960d347124009840a389c00280571c22385c0e38e1f04f601446b283210186156402d837d00f20e141b88e2f21f20e7c8178e250f661ed40048f6b0fa21efc1f983b30e8a1d641bf8131003e035410382171c6a183c11e823901ca079c8238d2a86ff0814713800500ae384470b81c71c3e0c8413d80511aca016c13981b5055603541298143003e043c6cc437d801e004406a81b502610dc61028e27000a015c70881c70e1d0d8e2ac833b20aa0dc2145c27b040a389c00280571c220a2c3874205840a071c70f837d00d50d4630285f8840b030c1b183971c4a0e6471783851c22156c0c8827b00b643a47e28d990f621ebc3ec87d70eca1cac1be8e1f040a000401881b11a56081c70b820b1aca039c1a880d486fb0e6482143639c220d0c13d805b06fa0dfc22284490896147428685731c5e38d40a48e1f0186156c1a1827b00b60d8c6b283ab1c4a0e347e290e90f6236643ec803b01de1d941a8802887570d0c13d805b18be318c01f836108ae131c25483af028a41bc0144373818e00a21b1c27b0186156c0c8834300b6317c631804f042206c4399872b0ec21f5c3db87411f8a389401f845706c201e426380dd0952385c1df83bd0c1e428c11d427d871a43a2102c27b01de00ec0618531067209f20ffc1ff057e081213dc3ab06c638bc13d805d1bce01541b98e2687570d8c717827b00ba00141b9c57b07323e521b1c13f1bcd09ee6f38e1104f642aa1a8c03b018614c419c801f00fe34ac018827d86a23e2c1f990631c6d09ee02980050186156c0f48e3904fa385c81e87330ec21edc87c80c30b06183c13d8e34853b00d4827427b8732098e02f82098ae63e520f4c39903670d0c81b413b8b361742002c1e91c5e42b400280c31c2e04ec6f3805b1c4e15640f48e2f07163f8471a803b01de43d43eb87af21b6161c2c4905b1f8a434471d852b0c0a38cc7128e370d2a166c1a084130ba6043c84a829c8277030c71381e91c5e0e2c002813b028206cc8428d991c3e14bc2988e3904c638da0f4c0c31c4e0dcc1c48e25007e0d041c290f90ab2318c62f8e170a16366487d81e90b06186430a8e3b1c6615247f2836306c2101c1de84a9088213d423d41e99c2e142c6cc8373070a030c71383891c4a00fc87d805b00f2156400290f90bca039c6958155005a02dc06e904d1c6e0d040c8833b18c231743d887af0fb21f5c3d6870b0e561dac3e790750362081c104820d1c6a19041bb8a1b088e38e4318827b20a2197c2cb83ab0d4a137c1ef86030f0614343e383610ebe0ecc0f4809c8c830da450645e58186385c0c890ec8b571524841450b800a030c70b8e2706e60e24712803f06820e1487c81910ab215fc20783630a1a143c2a48e3321e218546f385830f5e1f5c395904b0362))) (q (q (ReplayFast.packedGroup 6 0x125401f803d07a62fcc633514d870a01f2633d14d1555307e3908742981305544dd4bf3983e2fcc6044c1f83d607c46334c119822083c1058c829823129c24e8495094630441068c1e9113054c0a780da8fff324c67687ff03e230023ffcced05820b4c10084a7092a1ffc1e9914d02a2054c444888b005145368a68c0090bf4544014885f02d620a28a8c14f10ba05ac41347ff85820b4c10084a702a212540a983410052209c8a883d1111201dc3ff8093180145460a98151068200a428a84a7092a4542447c171111d45461e882048b0b161437d514f8e421ec42c1514d876a32f25f9c1ed17e5452e807914992ba05ac4a5471989920bcc38c45b98b72170c29451478d0e16842545145823e0494014514386820d141e551418b8216dc294513f8c8e192c2944127862a13b40938fb6a27b1464286865487b70f6c3c9c7030f2544ee18385e91e893f5e18a812302c10ffe25b863f0d263f5c1ff51398b3a0dc21ffc3e508be0ffa86ec57b095106de15f82bb036e4372110c54f0351087611082c704391cae25790ab0e5544de2e383caa26b0f9434e51338dba17d489947c18b5e08c43e0513386360df2898c4c509ce1b6427f5129898a44a2897c6bf066944b6188832ca2570fbc07c47e185de1b9c199478b8f161f8288bc31106631b6c19847e789d6101a3b0c5df0ec2436a3c2c3050bc613841d480bf0f091c1e05f82130e0e0f7a385c2e5020618fc38587e7222d44a63738f70a24f12ec34850b5844e42d2892c2eb0661448e37090cca243130c867505b8982416a88fc1b50435447615f82bb057a06d410d86af052d446e3828156a233076411381f4a22f16cc25d8692a22b12ec395511387520eea3e0c6c90f81444627284fe8f830bf42ef84df0f81443e27386bc8f171e2c1ff45bb8cce19ac2e285bb0a51436e26f90daa1530b8c31f868e94bf42a452f510da0a210d2885c2b1065942b617a90aca213130c27d510581464412883c56f0b291aae2f086aaa20b027c0145103814e173c85c510189320f4287fc549214943f624f83d0a1f741141db47d58faa1aa287cc3a9076d43d636e8500a1e7139c36c84fca1e3090c876c2e30e921a3a856c4c5215943a605383d0a1bf0fac07c50dd819a0862856c6e32159436e2ef86aa82bb138405f815ca1af0bb484150d186220bb436d8332a197068c864869503f943260d18268a18f0bb483e50c387ce114285ec3a907bd42e628283d0a16f018c01450b58bc21f02811c511204542c602c80daa15b17247b850ab8fca1be427950a982d627ea853c0a704011f063e086aa8e3b1c741ef50a385de41f2837c31920dd428626f90998752169284ac5e90d552f4632e8bd08f0b1e141ef50878a2e16523a4c74904b916963558f4707bd022610080890b4a0dc2842c32d058e07f2841c3110dc20cca830d0610ae242d2512c5b314491fce37b87f2a0fb0c341994403880612a283ac65d0d5141ce24b84148eb7090c3ad505b89ca416a081c2df096a025c0818156a0df033c3b25063898213f2829c3bb20a6055a82dc46f09f94156067821e8f0b1c740ae47078e0e1e12829c6b90e2941463c887f2a09f15dc84e50458dee1f92821c371095140f63f186b9077540ee511903782d629d2816c1fb03be1742811c51f0ba1407618582ad0e2d402e20885daa01306d410c4fe18b66356a7efc0691f2d3f1629e8e3087370e6c3b14fc3806e38ec7b78f8a9e8301847a04fb98ace06c262fc06318bd3ed62768fb68573084c39e82b89f63139c1bf4fad80ca0822245c70309151cd63ad873503e93ea628c90b49ed315447b443d58a7a0f527bfc4ed1e7d112e2258f7e9f3714cc71843658aa2012c1b2457b810615ea2d1c5a303c93dae29985550c1e16147184f698096429221fc43f087612a2283c40f0a0d104e02484129e970eec35c848a9e671584829429f853e0ad271dc2570a76068271cc0e7203938de027860120d916062c0834e9c6b0164719c0e700f138c601781eb1f9d38be01a82550341389e029827521c1389622287a69b3300dc1c48d990341387e7f190c29c2f0bc47a84e11814e0f3a6f3c30d1e61161639087b10b09366639087b1205d359624b84fa87ef00dc29e83f704aa1da437e81a087ef0fdc8724d2b809e082c2ad839c9a3300e403c458b8ad2162a631c03d03fd3186176832d058e080220fc05f083d0f5601b90e503420fcc87e43cf879e12441ea47cd8bfe31842f2801f0f9931862b380570bfe421c0d84c5f842e31762ba8f8886e703bc1b990228b3f0fc431b80f88817102c85341f780aa4372040c1f70b3e020262dc30b065d078e0f1852898b3145c2e84081810207922c0cf690b012b2e188833292870c3c19947798ae21de23fbc4c309f11fae18b82d88fbf131415547d980b6408a142c28502611f5e18e84ef1e7d1f4629885868f9f130c1e547cd84e604c23e4c10701f11f1e31990de8f7f00fc3dbc54304091eb624c84fe8f530c3c0b0458b8c46165208dcaf102362b2a2c4c4c3079a141624c84fa81db08141af854d083101f62c585050b1100b62748162801703b4016807d0015104e209873e8f4f017c7cb476380be1d8a3d0c4ef02d11e7e62c8c5b09511e7604183bf0af51e6e02790d68f3314c42c247838a5e162a3bdc54904091de67ae86708eef) (ReplayFast.packedGroup 6 0x199c2944d99812a444a671c31505b1336624f83ca8be716b489345ef8bde17cc2944cd1860e42d265cc4c52205327629e8d988d570c1c355480b82e6202a402c53b100925d611489748323064467443ff85c60ffa649c2f121910a1607a82849867013c83644e389c630ca60ac3031829323e02b8fb8990712dc8544c7985de445a225c573089531c626290f28bd70c3c3b2455f87ae182c2af820f0b3217aa0fcc54b03f11efe17791288b4f0e843df404b8096169a625c0c30b5607ea619c3090d51306e0da9024982b136c83a4c0789ce0c5c1bf4c05980e30142544c11858e0aec0fe4c098dca3df2600c4e90dd213fa4c2c313201125ce277831d06fd25be79f8a5e92c70b3415e81a303f91e8610d821f00fe42da1e1c31d0f4107e602181f903510ef61de83c309510f6e26c83e507b610ca1eac7950e420f524b0c05b1f41255e08b811914a522760a8815322cd22262a38fd2901705ac0bb8946900b096c0d045bf80c2036a037c3d715e9013602c907e801733b4005804d00de01b41c28f2d059e42242d58f9519a232f41c38ce280df01340a78f9e809b01bc1678f2d19da305402683851ff20f1c0a980ab03ce0ecc65e849d869e0012037c06f009b002c02682cf12c60b2402e82d300b20864444805f093a128c02d8451029e25bc4b98c0912a10136796800b19da054c0558c150b56079c2df9089009a017c02e8005101620142b489849017054c05581e71ff20ecc1a78cbc8b7f33b479685ab0b7e01e21a7c53d069d16fe7968ff919da054c05585bf03ce3f9c026805d00b23f2c4c2439fa2ae202a005c00b00be0e647968cd886ef029c2e8400b86ee0e7c676814f00160b3c2d58a5f032333441c48cbc8017334402c8c1b073e0ddc64982c900ba0b4c02c821900b601347968ced02a6053c005889d00da258c2d580ab015a305465e81e707662582005c33b19da0e2465e8c79189615247ea85ab03221e6c2078c010e5a002c619489d80da255c4b7437786ee33a21cfc377073e3cb46748c1100ee227260ac153182922766768153113a30560fc80aa982322741c2807702a602b41d980ab03ce32f44b0c531000a0d3e01b834e913b01bc1674889a2be324a1bbc3a319da14fc4449107111233b429f8fc9111233b429f82d30592086c1bb889d00b2304460a896100da258c16982c112be07440fd496192c60b0416481e700da074c4b04c15913a00340a98c1503ce01b40554c1599da2274006804d0b5601b44c2cced02a602ac0fc8005197a25c465c871e92e300dc29e8fce913b0b3c01c8ced111214fc44e437785a60b2410d8c8f18e2320c1bb82cf00722276844859486ef323c02b8c9d029e016402d8c1522c631141eb82110e62290435d811706ed2226676861f0c4a25c40e58c9311120b4c164821b059e05441608153182200e419981d3130a226c44e802892e333b4006897100da3f9e0a980ab19e3172c056497199da187c16482d312c6016402e8219192630447f38cf1029e035c4b88c1b07ae33427e5c2d305923f2a8b4c5cf0155320e2af856719050d3e1a78f6f1f9d32e62ff8cb89c5f14f471751678326010c0144f67801a3d9a8b2c531069d458e2b08f330362084460a515f98f2082c60d515da2ba05bc0bd8846a2bb457441a5157829e455a438c865104a061c4385157a2ae21940c18824a2af05b40bc8834a0ff039c167411b84220f5c08d8a409e5b003401c82ce99f715c42fe40b185a60b040a980ad0162010c0fe44a7894e12540a980b1015601141e54cd9a1123e5266accc5135f27ac0ba89ae998b05fc0b58a569983003406d495b92b605ac4a34cb9992633c47998c78994f12fc1748690989f3cb44a54c0988ca045c6274bf98ab6455a5f9cf9b17db307c11d49b7841a41fc7994963859e258c5fc80df00b230524b1c0e501c601645f6480b829e1fec3fe816f101525861968962900b25844028389071a33524b0ccb9198a0e2c660480599b20e1c67d42cf900a0b3c0e58ce8859f20140ca915b197a14c46008bf322be166c2538495079a324c16981510582054c0e381c303f6458c0028e310e421ec416780290686144c66885d5071215643028798859f001465382c1059e00ec0388c3304ce302412a89b7012625828afc805032a456c649915f0386300465e8cf119d200147e285550c1e14c48a75163980245860f58004a2bf072c402515d82e223121ffc10107fd456e0a88153068200fc014488985a60b244444f9f80ee297a42fc84702d621c2402c15102a63e7c6688343100a064c01e8028900b217c6008c931ece306c07088049f3f300464980e522b605440a9885f1f3e32f40a7915c90bf300464982d302a20b040a9814f03f600140f5807110bd45760e8807719d20e2452f515b9ece201663c8c0119260b4c0a882c10592054c10c8c1b041620144018029007a07ec00281eb12bd32de0fd85d69113086c444498586420c9c65b496d85820b24196496392da25d44b18227130925d6111822b12cd25b64af896d12e93e0e7c185d292db08c44b650878a7e421c2ea51598a7e3f2243cc85102e221e28abd14f1f35455628f85d89feb18842b88ff49fd3166c7f451538aae161a8a8c2730bc942260a881532111319e28b85d897e71ffc64946078c0e160a3ffcced05820b4c10087ff094e)) (q (ReplayFast.packedGroup 6 0x48a62988389205d489e7db8a5ea44b13a4911c30f1f6d486e90d8ee69fbb015c1068f331fba08e290dceff06ce486a910c057136d487e02c80789fd7159c7f5521d9d460e1c74e521b9dae0e1c7734f6f806e3dba758c2571da536ce0028eb104b636ca90cd06f0bf9485626383d2a38f3bdc78683f51d9d46760028f1b04ae3ad28c9c0192339425605381fe9edf3dbc1a94f3d892e13f2508c30f14213cd6373835c9cc313042378f3c9c8b090c8e34c838b8e1b5c15546e585de1b94285478b990618fc3c54bb385623cd2402c4d51765112e183909487e300cc402424f849e0fc2034c06908953866169800b0b520b0410047618d821d823e6c0610f991e868c987a086e701841b94ac786062b1a6c3c44524290bee90c80b285f30bf417d82f915ad35b60c089b29ad338646b48d87041a35b270cce611c323912347c2e70d1d486600f810a85330aec14c5217802e0034059521580d20a2a909c017001a02aa908c49f09221062907c2f304f5483616282bb04d1482e079810aa403064c90052099b9205546a5480b89e2202a3e4c3eb0f91481e0c087fa8def053c37b51fb841a47ea902c3470a4a146c901c67308b148060cb81fca0373da41e740438086406a8ffc5a9001528d651a8e80a3fb07b40f58d4ca3f715841ce51f98a8642928fbc2b30ddd1f5632e8b7285031f54140480b901613c48008181127945562889154a3eb024c4d151f3814a00a23e4c2470f9147c628a85230bb1319e2868c66881304bc07c417b82e205ec4fa44038812100a883d1071d593a3e16280f892ab15240df4941812a02444d647eb8d0609143f5446b89e206347d78181128108a6114895488cf119c2358b8c946b34d41da8e7092ab28d451f822512a93986107820b1cc138661088e8e92a31464286864e845325445178229129d2546111822f12a134de69b81f31c3147be2318467178d3f9e00b8fe6a3db149428986548e6f446439b86aaa3d705ac50e4f5989923eec1ae4a6f8d563d642f9474784861d1a141c2d905060862528ca6f14a138be7b78e2e8bef17dc33b51e9840a106a128c2b1056609428f3c54b0351479614882d8a33704e46e942918522466a8c4c00f2311478e007800d01a5466e07a91258c6e094284cc4df0bbe4262854c2b32249284627690a88d5b0c0c356474981fa284216ec2dd0d211a4e3a48692a2bf466c68c46358aee18d23a3c1d905be190238dc243054a457a349c2e30d251226286854b0911097638d874704b9478606c857ca3bf0bd416c51738b1e45ca068c021003603428eec01f003203528edc31123854766152827e877f131c25483bf08391d6e17f875a8c7318e41f78250a3af06d48eac3131ec50fc61f883aaa01b0c0c356865d023240328e9c3190a3a148c2fc9192a34346845a951d18a3a148c2fc50ed8c7e12dc08090ec9767136c26f8bb2a2170c2c88546ad89b61ab2508c1011421473e17185f2834b064c0ca81d48153069405481fea39b177c57951cb807202b28e4c50d0bf5471e08c91baa38b0c3c8e1c2ed066547062ff8c8ea37f164c317432f86160ac41974c1b861e30222d1c985059a306a10ac2150b4546f615883349e6b06d41878f34a3770c0c32e900d182946e61528b52a36f1b7c2fa4f838a8e3e0a8dac24b05b146ce01d8108a363143432851af8606436a8d6c0f504a146ae2a08650a3530c3419751a78042004c05651a58dae17d28d1cb5317c2468632e8bcca33f0c34604519d801a042a7fbc04904cd018e10f821b00c63fda8cdc017001a02ba8ccc6751d7d465e011801501554656179864d099209ea85ad0b516f129be08c811514dd147e28f85170ced464e0cb81950435464627586bc9c2739b470981f31a61463e2a585d28d5b1974356518d8a2e174a091c123023a00a283ac68520e9010e020804304d91f2e3e58b78a3170bac85f5189801a03522d1c0850b45461e5ef8be10d8a2de2671c3e7083a106423885aa8e730fbc254473589b6197460a845f07ca046488646f7848a338a244c1d500ba3e221ddc03b021507d60fa87350e72122437b83ba886b0f7c243843484270c1c2f08212a30b0c3c79f4717861e1c5a8c1c2ff060e2d5a8c0c4ef0e1145c62b491708b4b137c2d2517f80b2017410c517d8a3614842fc517b802a009c085517983aa189419a4cf199e207ea8bbcfb700c23cfa812d02503f545d602d812aa2e7163429451718ad61af28b7c2cd03f52efe2f18bbea2db016c098516b861e3cc262ec05d18b9459e01d826ca2c7136c355426184c207ea37fc45f0dfd457e08a827ea2532e5c2348bc89f7304940b147cb9f722f7a321c7cb0c8509be166826ea24f172c0ff50cb85e6432a285c5c70a15445e2e581fca12b137c84a45f58bea02d2883c3b51d39440e2469100a1e70b141335045888e11da6ccd115208a3662864cf3f00fe402285bcbcd08be2f2285ac2a716a53f4e2638fd29b3312ec2d98d98a15345147db509b8a1a426a0f1c2cd057e0b4c0f1507f859a0afc1344b519f6e1f0c0984a5196a2045c528424984920eaa796c66b1e59078e7a981e305b141d612482d8874b0d041a183a4a0db14442868676a04b077406a50099f6e3cfc03080d49fcf007c0984fd386aa0f2a7e5c08503c93f264b98cfb01693ee63678bd89f3f13bc18e86bc9e5b) (ReplayFast.packedGroup 6 0x11ac4c1817f128d1cc61b78cea8d77083c54442938d0a1a0c2bc82930cf515de34286830aed18d634386830c0515de2bb84430ce1160e30785828c0f33cc6698fad1839154630589b68a9f3d0c5af452d8a5a181a226c6c516b90fd616182cb0d021a0c19686ec84eb09d467243838822193a13ac38d197d011e02381cd189a04f46544239a3d629ca06acb59054e2dfa023c047070a08e47128047070a08e40b2805b0eae07340e1827507ea181406a8c7d0ab608241c140d585a20b2c14b82c3071a333463a8ca3191a09dc06a43f5870a11341c6820907e9113616882cb052e0e1463e8c971956341413b8b590c1e098c68043f585aa0b2c10d82d1052e333463a8ca3191a332413b860f041a2b4a1c1cc7d192e32ac6828d01198609dc1068531209206ba13ac1c3047215442b98047070a07340b2827485af2afc586822316fd09d616a82cb04360b4414b8cf7192a31ec6548cf304ee083456a42398eae011c0e681c305ae0e1413a836f1ed2111c207823884eb0b2c1688275052e258416b823906df334c1c48cbe847348dc1c28f69209a0fcc67b823919520de463d8c3519ea09dc31890e104b21dc213ac27505af334c1c58ce484eb48dc1c2803d0d063f3406e8275194a324463b87d10ae23374307820d0cea09cc0d78e1f0e5d09d61c286850d060e24338803d1f9a037416182d10a1a15c423c8c9506f231ec6798cbf0c1e413420789b704d6079c0d442398a5e33d206ac32d06422d02023c1cd0386074416582d1159217fc0238cad18fe326406a8c510472336c13a81e90732343414b874b1b0d08e602381d1159217fc0e68cad038631fc64c80d518a23f4434180570ace323c2f28feb1e6630cc10382730472108482c8d0884eb07440e181cd008e32643988343159217fc6568c7f01aa314434382d5094a0b5c24d82cb0926064c567821b1a12158410681af04ea09dc31a8d0c84eb34246638cfd1932124c250854b0a9e341c685841507ea182c3148afa81ab1a1c34180531c4e09d47998553035a1d546844047959217fc0e686870d06325402380d50ab631340298e27209606c47998cb1196a081c3c1429d9f6e035a023c0470ab60352023cac9192a17fc3428683008e03543cd90e104e608e414e8577089a19ea14ecfd10bfe3ccc87082730362081c34186750d0e1a0c210837506dd08e61398ac90bfe3ccc7e881cd05860b2c3418239196a305c6588acf065a32947f584210cba1f3403b8b6102fe27f211ccac90bfe3ccc7e88fef1a262b3c6708feb084225840a18c3e81ab070c63d404781aa0e0c06a8001038607345648c950d761ec43ca85ff0d0e1a0c11c8057008e0a74106836f8f06337214ec057187206bc13981490286335c618844712c1011e16a868505961a0c103821b035e15c413985510cf632ec223853121ca335c1f9829d1f1630c40238cde8473070c0e68c3901aa000464a86bb0f663f8c3d88795007a1a1c16a82cb0d06064c63b805118260dbc103821b0ae2154463a916507660c841a8823d047203940f3904717ed0dbe60c8c7700a2304c61c805b05860b2c196832106de297c45c8079018e048a1b7c051182601dc06b8321024e126c16590c917ee03944c0836f12fd306663b8051182630e416182cb065a0c8461340d5838607345648c950bfe00f40c980d518e6306463b8051182530663cd8057183131ce61c82d105960a5c161832d064231cc613c05b0292050c63e8c2712c23e1464088b900f2031c8a24c8188e23f02639c05719c209dc5a04c39994a015c639437998f6015c66940d58386073406a837918f52b3e16581cd159e0d0c0e886870d0a0b0c24d84930d06064c2b985f90a52152c317832d184313ec33c4379995209dc67b40d58596070c5648c950bfe1a1c16a868301aa08641bc8c810f36083461c8c2099031a1c3418c13041e30e46424379835e31ea06ac1c3039a2b242ff80d5035e0de206ac1c3192a1a1c341820701aa32241068d13187315cc30140d58386073406a837998e62b3c0a48c7c81ab070c0e68ac9192a083410382d105960a5c02d9079187201dc1a186870d0a1a0c0c980d51fce10841bc86630a52180c318854f1a2130e60e181cd05a20b2c14b8b44959f0e647124ac9992a07440e181cd0f5e1aec67547d18d0a1a0c33847998a1a19c23c1c5710c051546343868503260d042a885288eaf07446754755840e180a3a5cc7f04ee0b541658573043634241068ac906f20e645678cfd084e051c628896118711cc61a18c7f195a1a1c16a84a50d0a0b5c24d82cb09260b440c98551072e18d42948d0d052e15cc13b821b1a12083456446bb8d0e1a140c986bb06861cc42a885290ae648c2398c3430d0e1a140c987310a52154c2b987d10eae3322398c54b0a9e1cc42ad8c81190e18543c147318eaa438c68746bba46248cc91b9235040e32a49148cd3191e1cc435d8feb084232fc02b86830a621e643a586050ef233da91bc5590ab631da91ac68300fa181406c522998ee48a463a52338d0e1a140c983410aa214a42a9857118f648cc6548cf720be334a919d0e319ca413467a52318eae33ca917c567186618044b84f3585de3cd2916c1ed1f9d48ae0718d2a9a5b07b46964e6183da25c44cecc1f047d26462a68e60931b26444ce85b3131926462d885af1321)))) (q (q (ReplayFast.packedGroup 6 0x420c8ab48e1808e07f246fc8e1125d23761a1834111a73b5c77383891e11233e61081c708ad216e1a28341068e102c201885a919b011c16a82c303f90cc617783309047148428d88230bf1231626585d2904702bc48d8879015e246c3eb88231187062c90348238a42146c41148c191961b4c49248bd86221b6c7be48a58bfa210606787d6896721cc0b8884a895b12cc2568840903f061440f487f829e21fa435c1d30c5d135e26984d710d5227e1a08347098e1072448c31709de3edc4b9828f066922360c08850907312cc257883891170ea481e487f8d0646022e4c2f50b920d32403c4cb100d21b61598334855b0ab462d424585d60912432c027003a0a3c840485b89921072422c963192509ae422885b105d091612282ad04d5216e22d84c10992131c2498495068a102c423c5210a260054011887f10b6211c0aa8865016617646ad8181123e16cc4484847908e215c436882918321caa42dc87f0a42144c42d885710da176441485b31bc5216e432818110b521fe46f8181107121b642f8865238a21b4423482f905e2112432c85f030205fc8e288c4905f20bc01380150216374a42dc891002a008c46f80b3012e3482417c5210a2600540118865105e055442d83f9111a060447f84c50986176448488dd01663f8242dc82f02aa00541a080231a8602cc261818110b520be29085130682210441483f902860404750882f056620d40c68847098a130c42b85d9107216cc76c486590ca2142436c18d1069219607f884102fe05ac46191c510d9216e07f88fe908b33e442d8708904b211408b882490b7053c27f885e907b06344654823819e17f2408cfab09e5203649a86c5125d201e1a28341226d02be05785010dd2232c0bf88508307206c0c188508e0b1c14432817f10491c160ba88ca8d6307440ff43a58d9e232a057c0af074a146c28980770b290e7e2628681068a0d1c411410380460074069883d11f621ac2f08179113e431c46040af8206131400a83450682008c0578c1322d20f32057c5210a36040c63885f9098a1a041d28345068e140437381d303961d54254900509ca1ac449280af118221ac0bc8810815f31c40578343073e1c123aac01d002a3fe4167439f873e3b8477c8f1520be3962382ceaf073f131434085df073d040e1d285210a36144c00a852500461c14273880d0a0213ec4bf86bf0dc2130c2ca864f0ba201dc0e981d1015a07fc8bd826d0eaa216c403888b0205216e42b818311991d5635f881f0ff61d54081480d815e234c406817d1095203603b88148e0b2494382880d11ca24ea406c7050d8224ba382c5210a260d141a08705101a130c60983cd200a174c053885710fe05b440f480d8e0a24ec47b85df0682233c290851b0bf2144c00a80230ba223a47858ed1076a353c03b80ac8e0b148428d85f9074a15fc289801d068a0d040118705200a13ec24d880d18260f342d485d3014e034c4098ca70fc61f1442d881102da21aa42dc61b107b177c2f1839f20262292409c023003a034c42d883d104a22f43fd480d8e0a40144678077003a008c8e580d31a2a206a382c8cf0a020e9403b8704900f0d0441c8c7d10811c1629085130986174426085250046472c376864f03a607448bd8c6104da222c08187fb107220f46cc88288207329c3f2870502fa203440988010206201a467cbf7074922f62ef80bb1b01220e29085130ba2005401180ad110622f446688350b5a024c6ab86191a71220e367818310ad208e0a78c4c873f208c4678345068e0e7c0bc84a909d2220a63ec5ad238d2396360893491c323944924893911623842d98892911716b42d7888a874b02bc1d2445189ca114263bc30f1efd31d673c8e1503e634ca60fc1eb183e3f12610c30d1fb102be057834318ea30841c3838d1db931d605781d306820d0c0a4921c987314dc9164c2186860d04760838b1d9902be1a080af1d9506c617782eb235502be1a08c3918420e1428d85130b2a30e40d88ef7068230840e58e530ace015c0e88005006e14f40e98ea91cfa0d0c00a852500461814312861f24363be4191820d1e663f741ce872d03ce07ac06e87211a9238ec0d080af1df6094c2e391aa836330e41a08c210396394c2b3805703a63aa40e880051cfa0e1400e802303da31cc628871f0e4635ec2ff8fe30362081c1908bf70c0a423411f4c7383da25c2628c1ed245d313627484a890bf21e442f4c1f983e08da61cc3431db530d617690be984f07ac6aa4c219d960e2477a4c1989a620f2472c5ad11c9305e18c8f3e9827130c8a143a5874a235a5fbc51b0a261652137c2f1034609bc4c44b61897e43ec6534b5d8f8a186a358c51b0a4a1ac43384afb89ee13d43844ad38d06139c38449b78c1e26da01ac0350a7a38bc1a945b58a1a145c2ea4509986614242da4acf84ee08340d74ac9864248aa4fec2e70b5e12c4348499d83e215424c1c53b03d62fb471849818a76095c190899d0339056e4c0815b1afa35ec1c58d76930337fc6fb838b1bf925fe26084fa92b70cd419682ef0dd521c68ae8870928f166c8e485d0917300dc87247d1898a3cd23e6c1f7188d1ece24d849318411dc62d685af155515d634382d505961a0c2fc80d90aea08623abc5750c050a3634286830af20a343394755903e16b4406474ba002202c4ad446b9f5e) (q (ReplayFast.packedGroup 6 0x60e00a889d059d042e008903e81bf3bdc6a483b51d95008e0bb81811345005600a881b0046062446540af86324152013c4ed066100762738380802b01dc46b888d1236008c1cf8015004600741d28924803b005428d80770a261654446891b11ba02bc0118343068213dc0c886ec802b0d1c00a86e3015e13dc06f80dd00461484289834506821c140a78afb05960b0c16a80470eca039c0fd83cd0bb218a40e580df0686300c6778c9519e60de44ce8c7a802b037c31681d3039607440c18513004e005429287fb003a1234260864f021620bc136878b1d79007628d8027003a149486784ff09ca13a4338812d1e3a0a6c35941838046060c39584fe8307008c06f84c5030602d438247fb80460e7e1cf87048f17008c46582a911611cae27487048e13124c24d84fe8d630c5c1be41838046060a256c4ef09590a0612182808bab135435545d1861a3d8a256c6db080d0a1614282d88047008c1a3c88d123509ae0f981eb1d01046e269872a8207126c165896e8163011c00281ed1929008e2908513015e040c37486e709ee13d401185d31826224c6768cef0e11008e08d82ed01be02bc08184f509ee1ba47d98023016216a4005870905960fd41359009038e3d8a135c0df124a1fec40940b18baa304c05881350e11046e17680af020613d427b86e70dd2148428985d5014e174409a8afb029e0b2408d832c826b0b54470411b81be0d0c057810309ea3ecc013801d02360ac4358411b815e040c06f84f50dd21b9c27b85d5014e3ecc08d82b10d65046e28d85250ce2148428985d111be3c3a081c0df1f66146c1a18027003a14941a38103091a131408d82ed238a0ccc185867302561ff422c878b1001046e08184c50a26037c2618fb30a421764315878b103d040e05784ff09ca037c08187d1073e3ecc28d8513004e00742928671100e04d435987fd066a12b413584750b2a2034851811a901b3c1c3068f14900f040c18587e08207040c3fec0df066a074c31647fb82d605f43fe410381be3ecc3c587fb0a42144c013801d002a008c27f849b09ca13a409681030ba2200405988931ab6378c70681551049200628d85250ce20bb4863833306161acc08d410384d6037c3c585210a260d141a08c13079a174c053881b02063c5a3c5c78b12491fee013801510da04223c5c8e5125d046e00e851b1f12008c06d80df06863ca47798e0f1b1e046c73246b3916a24d432e890e89af12dc1f281010f15060e40688ca81bf060c446891b09ae037c4038c130c42172c1a0834509860f348cb851b0a4216a40058ad30c0641f41758027002a042435984ff09ca02bc3aac07708f11ace28985250ca2227a26bc0df111a246c0c186e90a42146c26b90c723b6180a26bc4d70306148428985d901be223448d86e910d60cd2358c12b2409135e06f888d1236060c37485210a360bbc83e90bf0c05060e465818309ae1c14446891b0a42146c83786028bab0074167870905860b5402381fa89af037c446891b0dba135c2c0c581064a0c8474445819d6a0c9c73444d789ce02bc382831d12e621947db43838706099a259ceab1d3a0e2475142ad85d60ab2256c2b323d90f4e29880370b010cc60678c1683230644569426b909605ac43940df81be1c148be887f095a0f4c06f826b1046148428d8015004612cc90c84c1073e130c056917b112635346e58155066112ce18e84ef1f6e21fc0a7868308b60d1448d86b11182102c42d84c7108d12b61e980df04d645f441186b3095a13dc41e891a895b1a0c43f870919da450c44986d910e10f4e8be826b0a42144c2e983d310fe037c43885a922fa002c47d43d38a42144c46285d481bf45f440a83111efa20041e9891b095a037c41a826b1046116c3aa84b309ae13cc3d2892f1e7227f444b43d3902a200413585210a26009c00a802302160f4c2e987fb098602cc41447fb8a4245f4273868311050f4e290851b214617f206fd17d04d6200440a80df05de2b2a06fc5210a26174c8cb8683004e00541a283410216230c48d84e71072037c38483d3112633b206fc5210a26174c8cb801d0046130c4498d4d1b96034c0aa8d7f01be1fea41cc015004e042c29085130ba621fc2618829912635346e5815510a1207e29085130ba6130c4498f10902b20548be86e11186246a40ac83522fa1b8442f4801a2fa21e435f86e10db6200441a885e900309ac29085130ba6246c2ee9197114a224c400884b030a2052400c81f10020614414481f9072207c1738f3b0466206a40fc81f10ad224e4498929113216c447448799046007400a88791186246c23a8078914b0d141a0921490f320d443c84c110bd21e643c917d0d061484441c51b0e1217f4160907c90f345f4273891b09de21e23aac75512521b3449246b1a08a25ca135c26b106a1ac442f4835a2fa148428d88a48eab1b3449746b184d645f4290851b21ae17f48378704874b0e94497426b84d62142198c7fb031220d2135c81b11fe1d5447b85210a2624242e8917d0a3617f40118015015a0cc440d89250d06208c29284e715f62b4c2608e170cae1ac4441826b1e351d5647b8754921345f447b89090eaa23ea484c81b11ff061448d48fb898a2b4a198c1db06361a0c2908513004e1494176875504020b642e88251066123de40d917d030a246c2618ad30582) (ReplayFast.packedGroup 6 0x2602033c03f06bd0126292806b0a4a0f2c02484a1094a011c24d84930f3e019c2ba81690cb603b20b4c52500921284023849b0d0a1a0c3af8c6e80cf011c2108423084a31bc1498c428093005401183430a4a09f42ba8195008e1a1c34282c309361a0c16884a10a6601242a684130a52099c2a985790b0e113c3d8872100ce2c8c58f81a1037600cc589865d187d019e00a83430a66008c29285750d0a1a1c0ca827d0092153429485530b0e1ed43cb87af1fa21ec43908681008e0b44161841304ce195c1f984a1093615e4227863d07961a0c033816920d6108c0008b9317220d8c23686fb037212c43478ae50fb63cdc2254169994a0954618406784ea32d2024c015068614cc0118525079609f42ba81950356011c34386850586126c34182d1094209a402485490a52154c2bc8587089e1ebc5c78b9d16423f4426d81bb070607dc5a2842306060a02024c04705a20b0c01182690aea012465781691a1d012600a804705a20b0c0118269068614cc29283cb04fa15d40ca849b0596146c1c183510ab240bc02487b10f5e1c847e8819f03ee14845fe8c4700ce03bc1fb80288a43095c81a8c528a37011c16882c3004609a42ba8b20879709f42ba83430046011c252849b092612846328cab0a66155c66b902f0f621c847e38c370826340c1e58e3b033a00bc60285ab0a3509f62ba85250686008c13e8cc300d6011c63285330d0a1a0466b8c9d205e094c1e587b10f2a1c8445c897107e6195c2a3851b99fe07b464b427d802a15d429281950686008c24d82cb0aae15dc299827d194632ec2ac902f0f621ebc3908fd11f8e07dc6178c490076019c0778029191a3e6c5ff83f780fe25ba13ec3f7194a1564299902f04fa1ec43d78c2d07aa3f443e643f78a661a1424d86830942146c1fb87b122a61d7c67043f787ee1614618451b87ee3f0c299868509261a042508c9d205e094c3d8879511720fcc2c28c3d0a36195c2a385208b0b126c165922707ab03bc01d83d48aef011c0a48c568aaf01ac2924521987630ac61f85570a4115d61a1852519ca0e2c0358cd28a4b008c02383430afe075228dc5db204e105a1e5ccab04ae340a1c1ccdf04ae32921a1cceb004633e402382c305960b44196834304d20e0c3d9434399d633e4165802305860cb41a183cb002a1894342868722e6011c16a82c303fa02c444243cb85960b0c19686850d02094c8d58343002a094c1a8803b0d0e1a142c6858f0a520e960128108873f011c6458c5504ae32821a8c04706a2315c636825918490d46659825704b630b214fc53f051b18942e94275808e31bc12a8c3e82d3095c59040ed889e2e3a011cc9503a633e4343868104ea0a3401185490b56174c3028621038e300c02380ed000a33ac1cf8c7a81db011c6848c6b190a14cc5fc402384ea008c0768169007e126c16580791e7e005401f828d0d0e1294342849b0596124c34180cf01ce031c1e8829f1f6e08144438aa715022a84091850d228a17a45488603154619ec32e8d1282d3008c52f40ed8046126c165805b244d008e13a828d05aa126c165802300ba016c02c8c7b02d208640368c1d041602c4542895f017628ba011c1d319d633e40e98275051a0dbc0e38023007e01e463d80ed05aa0b2c29983510432307410580b115150d4606e904d007e1a1c25284930d06039c1e8829f040a0d7c286840f074a1c8c7f18635040e0d4411d43a59c620674607825b17dd03b616a82cb0c52086c67585250796039c1d2402386de146c058803f00f2037425286850936124c3408683094213ec3d9831f05621bac30286290fd2113c11f87430e42008c7d0812f01da461407383d08047124c24d84fb016200fc14684a505963edc2ba83d1040a008c2958a511c622fc22bac49b05963edc24984fb051a039c0ad8023147103b624984a101d9146e67581c718f6071c01f828d05aa0b2c28d82190412149631483cb016233cc35d8c1c8a370b541658fad0c52086c71983a50797185467743a5853e2a241068cf286df011c00240b1816233ba14fc047053e146c634429f83da07ac605428d808e0b5416181fb0b5604d213ac1d319d60a3467c80470d0e1a040028cbf0a7a0f2c67985550c1e149413a90d307a61ec41d985d90a8e0e9467a4275808e00141e58cf30c1e155465f853d006e0b2c168836f04ea15dc02f85751f3606846018253007201e406e80e7038e307463d87a71a56111418f829e8aeb011c002853d229d14963078047000a32fc01b82d50586079c0fd86fb0e461c847f187b121a60dbc01c805f038e01e463d80dd041a08ea1e5c6210796011c16a84a50586124c34083cd196d0f2e1e58575007238ca1e5c0590ae90a3665f8cef0a4a0f2c2ab855b19ee0a3463d452583a633aa1e5c535092612941e5804705aa0b0c0fe86150a4a0e2400280b1006e1bec38f87230bfe1eec2c283b51806411c60e8c33038e31ea2c2c0b1211e071c3038c3318f5149602380050a43185429a803703da16121d2c3a51735146e0f88bf48a27144c28d8b030bbe2c1a28dc5e90bc62f4a289cbb915e217845da43a5806e1e5439088b90c7e06821cfc20d01ca0d121c1c0470d0a0b0c34082d10a820e0c8d5437980763f321a3c2cd057e099a1a2c1eb17e50d0e34086830dd90d0600a80a123e5064600a854b1fd1))) (q (q (ReplayFast.packedGroup 6 0x3cdc0be88210896203a398c19703321a0c18882d88e5717bc40e822d124d1c163fc85ef045a212237dc68123bd1be60ca85d10d5617bc34191d086ef148c28a8197032607ec1bb92008deb181c35dc669118d1ace07381fa8c6b18d401046078c0e034a355c30d0c691a86273837c8c0f053c34086068d1f1b744b9467983b2178c39d84808cd305fc426465789d23eda327c4c3200916ee27391328b6f3e7c376458788e614022c2c97f098241ca252c24321d90f4e0a783d28927132c64142118422083c72144718026006c03c43d38d060c747a943a58b0e16ec45442c3888e11ea010c021061e034e43a816b109902ae36086aa8043008444a80b11e62008434083a511661a0c49b85150a4e194444a82c3066602ac375860501a60a3435f8023065a0a842528493094247c47de83c7082a11c415889111c8a22da1d2c0210d023cc428a85270ca2225416183330d0602ac375860501a60a3448b86bf0046129424984a105ce12c449884d5074a16a48f886911f7a0f1c3f284150df2116c27943a5804202c444a40d38d7e008c1c286810a4606540c98c6d190e32840f581ed181e343c8f8829f07660f1c6858ccb0ab60f4a055c02105860ccc44a851500421a0429186e90ba602c2010c02105de02ac159832c815700840cb819905de0b6400585a90f7e053c0558827111e2172055c2ef065a0e940c986790015008628a852701a6193c44a868f05d60cac32883a5063e004c0c980210cd215d405580e703a6004c01081930aea02ac06e85a9032a18bc32b858501fa16dc42446578cae36ba334c5a9051a19a42d7886b124119a64298669098205ac43d84e909fd1a3e44a864f01a6065c0cc82d90566064c1d286798036053c01282b1025619e40f68c23026e310233ccc29026e31121d2c0130749193e32788948cd3214c0c0891c8c9f034c49585af12421dbc33445758aea07cc0f88e1c8aeb34bc0f68d3a851b24ac2ba88ae81a7002c7a980d305d60a340e9864e8cd3245c0c0884c8c9f002c7a982eb01a60a341958817063e148c28e8515002600947f8864f105a22140b5818110c222ac2f5852901ce1764453862f012e22b490c8f2e8c9f14542918193112a193c426866901fa17646cd464f8a46145400980210c9e096c33c81eb109a19a42ec80b31a3919e66d691f1109a19a60b5818110ea14a448b464f8a2a149c3288e850a2a149c328819503d63544073864f0caf37946ed8da51ac21864695464f81fa2132146c28d102d15de7108e6d03d634fa146c3350a46145400980250a4e064c32781a5051a46ac0848ebb1c4239b46da857704b607ac4168d3f02d6060407388610bd622aa327c1a5066a148c28a8527051a46ac28e8515002600940c9810902860614327882d074606042ca876f1155193e0a48dd48aeb18fc48141859b6a378412b8d9a81a7034c48b81851099034e009802101ba02ac069857501ca3532069c0dd0a46145400d80210ba647c42618c0101a634522bac0130042037405585751a7118d60cb819905da48048ff82d88c0f0c3c1778f528bdf0bb400981970326008467892008b7703f441f45b9898642e22dbc8530b5e209a2cec65d0ab9161e07f8101105905e626287f70b8e44020b6c16d02de05e43fc416d906205b44044585916616bc4564577910a03f44134575909a024444a455d848647622acc5b70ab20df424684991ee20afc1b0455985760b1c7b8849106c1155e14e86f4870319a41c04281931a25944b385ad12d509f610f827d043104d66f58e67028239ca023c04705aa04d40fd8621050102b600b800d0159154e18787e08a9f19f425b866c8a670ee424383fc8a5313a41c143e186d20f82292c319019e0582290c5411eed146e0638014893719a4332804888db45b40088fcc8323076c7c082191ea206440fd444f89ce1b84188837e870313ac1c0441385e60d7203ec4e7098a0dfc03e837c87ef38ec318871f20f2198a1eac4e701b10f2e0f8809880fb15c47b8859b00f90e7e0328f9686130c2436090da8707130c27f43738aba2b3a1b7c6770fd619c21b1c54d04f50d462ce808306e1005600a8f408687005450842d1802a3d62091c0150245078e00a81e2853b00547964293802a16ea140c0150f4109f600a8fe884eb00542f74269802a451210bc015228107de00a85b88377005489f419f802a44120b4c01506e5044600a8ff2820700547dd40ed802a1a8203ec0150221012600a85288053005401440238a4a067c07680230686012424d82cb244e05a402e806b008e1a0408181f700fa2fec6458c55192200bc299902f0f621c847e381a11856094c805839e80fb040c0dd860f00fa1ec41b7872103ee3dac5fe8fc717de00ec1ea907117fd07de01c8e348377011c66e8c6b0a6640bc3d887211f3638e4606419f81da33e40118343009215fc0358731209a32541fa8605033e06ec06e80e71806011c654800519ea07ac4c041bb807e126c1658fcd0539067e01f805d02d218a42d580e900f105a634386830ead03b667c802300920d0c02382c305960b4402e80ed065a19e40b4909f04ce06d42a78ca882d341bc52f40ed802a15fc035873107ea0654343868501da085c3148549037214a2076c06b059615fc398904d192a0fd4302804705aa087c60e862101c632a40028cf50162) (ReplayFast.packedGroup 6 0x200a31ac643119211c448289330bdf1b8426090cc8a4f113c32d8fb30bba23cc28ec33f06760cf426c83d90f2610c224dc6e1126511c642783fd9006052c33f83c90a46235448687b309b605ac43b92250aa6044c49684bf0cd10f261e4846f120a200c1e485ef244a111c227884f08e212f422d8339067e03fc1fe87871266052c19f833d0cfe1fec34e4471909e052c40183c908de116c2728339067e0cf424d838311b612e407f83fd0f0e11c44339225088e236422788eb0cfe200224dc3c908de241442783c908de200c37387f90dc2052c22d833f067a147424d89390f0e19fc34e84df11e914760a5833f067a19f43fb87870d3a1fec499449b89720f2422d849a89fb0eb402343c98c8623241e4893309571b8428043c98c8623241e485010dd2248a1e4c4e5100e190c1e488bf0c0a1a9440384e50c6a131437384fc879312ac1e4814b0a4e1afc36084fd098a2152255c4ab0a3a13f2293c2b70a4d0f262ef84df0cfe0cec19e83c90efe0f6228ec6430a3a1b9c41984bd1175147628e8855097a239a403c4e52211200e32188c89003137c34e4669867e0cec33447fda2e216523d9c46512191bd622e890c8ca300fc02f80788a47148c321c17f109d149e86d8f470ca1148e37a88190c861fec42788c90bde154c2f580b709d20cc4321852708b6442428086bf0dd21ecc17486530ff2148a3d9c33d0ff9149e32185ef09d2232419885eb016e48940898553109e0cf43d985870d7e149c3fec8a311ea17a418385a48a4f213c46485ef0aa6489408986430f66149c3fdc4df11e5149e42782e91192161c37486bf0bde13a423991090aa6194c3fc86430a4719fc0a5833f067a1a7429387db0a451fe625f84b9120d1ece33f814b067e0cec49688f3121a12fc26f866987921e3c2194643919217bc9128113109e0cfc19d87b30cd224cc370844f0a02161c32d845b121a1fdc32184368cd3213c3d984bf0cfa17bc27488c90ca64894089814b067e0cec48588ed0dc2113c28085870cb6116c47e843709b219a23d9c8c90bde154c42787b312711fde25f849b86720cfc24d47b3889e196c370804909ce11c419c833f067621f491291230ca6140408984ab120e116c23989130e9710dc07f878f0e0b1e241fe46f582fa213a334c3c90f1d194626f833b067a177c1ec46438f1a1e1a31ac339067a23d447c88d911e21b042d68b61107517be23888768aaf177c2d245238a4617cc480452791b620dc17485238cfa0cfc19e84b70d3a1f6c49185f311c5147625f84bb106d14562d68ca6893b16b45b0449b81fe0ff2238c16b109d053626e814d079219f40b58854883718f43e843d3a30e0f4c36886cb17d50f4e8c38b850d862e1a1e4c33d067e19b21d2c2a5054e2c721bbc4c504f509ae8fe826a869f2cd45e4863f17bd0d0e274834182463eda085cf9f062e464408542d183c2022a165cb5d0fc506b6105804f0359064612d86430341004e0098190837b004c0de429d80260f4a0ccc01303310a4e0098556851b004c24d407d802601f213ac01306810056009801484d3004c1a1421780260b42091c013024507de009829c8377004c149419f802609d20cbc01322b5065600982688327004c10b4169802607da09ac0130375040e009819e81db004c0b440d18026040a024c01301d9011e00980488053004c014402582aa34c2010c3071e89006e205847880271bd433485150026065c00d80250a4e064c02388c700421ecc17681e703fa469c1e483b3078e034415882b308e204243288385026a106c20e8ce308ea125c09892230e9504d628a85270ca2004c012810903260e941468d9d069e36ea068c669008e231c01082ed0326065c0fe87b3234e0f1c1d981e70bde147428a8195003600940ea8335065a1afc185830f01a2165409583850746127409a40478cd2231c0ca81970326008417681fd06ee45e401082ed06ee0b2c31a8329008e081c61a85230a3a074c301862c8597008417682cb06661afc38247eb898211e23e6c4e920651ece0cb8193215e00823d8c5af09623cea109c1d904251e86260847509f11e7e27485bb20111a8618d86a08f2f02fc4c9479586321bea3c5c4cb04f51d86316859b0c5d1d7e23990388e7700f40ea47318d2a2222395c24b22551c6e28682048df330e40f68bec8d77150429f82aa849b00440068130837b05440cf8e1883230c4c0ed8219037a1a0417a8191033e05448da419185ea1a0418981db1c3209340c8426b84d634d20bcc6e302f115561528e448a5b155429645d58d8e17522acc6d70ab11aae17691a883c70b1c0f1435187820d42303d17716a10a0e18982828a37137c3b044898a7e1222180c3010e35078e16a81e287a713ac24d837e834b1b5c2854199a0ce146c3eb407d8db201f2069c2f50b9e429a068c6f501a2225406981a50d76011e0098025114241f418680470d55034e0688895034a0ddc06986f9105605f440140d38332034c1e991d2834b0bb435d41998cd2226a0b6c0a7224d0346068889481a705b4334886281a31aec17692010b52002c30380d101a618940cb81990e0a069416c470580ee008a069d1c501a5034640b820701c61c1418780d11b0a18940d2c32903491c160ca863506661884679820d18f5181e17692010b52002c398860706ee1cac3828ca70fb6)) (q (ReplayFast.packedGroup 6 0x704231818109a212bc51184f30f461e9479b8f79141a19fc1d485df1eae436c1ec8429056e19b2437d01d158921ae1fd886690d320242f947d58faa2d020e0c1c1045920460bb8a70838306041fd8811233e286c231884f03822192408c18110ce28ac231818109a212bc4e6881108962832433c1811435219650689bf023628a20e0c0cf238a070422b48639e6e2b845c3844b16d5218652285e914d1217e181855690bb0a9c4be43fb8c6a213c276833107f516ce51d85b314ed216649e8097129d033606480cd0051215e59e9115151d1b1e2d689b483930724316466981d200e4059441b8bc6089c20d44eb830228121fdc63510660fec275884e87f7060450283fb0cd206044e8466987f619a4419885710b231dc05b81270d8e06044e089c510b70c0c84c485982ee0fec52248578302272a383c22703b20c141d485e30e0d0fee3348833030228ac0c08177136631dc05b83fb10ab1b1c5114669908620cc33488539836213a428c18b129519a6419866918ee02dc0c083fb108f02ec515466982ee29f40bb866910a229ec0bb8a3d222a211c3ed4851906621448e2884e90a320cc35f8181109e31dc05b83fb94560fec506484f82ee35b2426c5b1144913ae275831110973edc63b8849823e01c419c4747860e19fc3a341f383e62aaa04ac09523e9211e79b844b14d120261748846842320241088d6b041a359a423c2e3134d210e0c089cc907f282c4e585e9144d203652085df148d20267418e59041636023cfc6c114dd0fee18383fa88e31894238441b8d9a106a117c31d0f3d089611280dd045d1fa636f87e88f2711143c94213844e084a1a1c3150685135e22f84d6869b0c0c1a647cb901a1f2a328c80916ed0e5e1cb86508cf30acc2ed459d844e19e21a6c1190b39092630a8e60826b1b5c19e82f3107a04d4247834d0b82064c1468248907b0bcc09a835c907707740ef83709073361472f820b1d1120061538a948467178c119409f8146027c400464b85e6192c1a6483781fe2c62119c5b1046520d60ca8fb690670634116475985ce089c3ac4831820603a2417c19502c520b608182008c3b20442254233844e1872116c18113e908961128adf046629fa112c22d044a2a6a415c5e116d108be11a8975045e2a22414cee11e060e24768479792ba1e5c4bb4643a24a190a413c2ed221520960618c4b03f91fa62f687e89047185478846c397822c342f48be681771b0c40d40b981722bd405d8a449043134c85e481f822207ea40ec58f008d206e0c08a288fd30c4414e47b38fd215c482b41c183b60bb48098c210c4207040fe46978d2e16f4821448d891a4172264c1ef099103866b880e11a7919be2888f5e8a471444286920287cf19bc14d41a383460d1c4c4436187ce148c1b080788a4700fc01d841689931ecc2fe436180b6017c86140d18992148c13d836101a11cae3058ef8824304843954819861e13b40a78fb704d2021c22048178a1a316205ec4a30179205680c881390263c043078f0a9027182c30a8f02901f40b40ff46399a2a02b60568d18894318b43b08602817b128431c82d8817302f405c8a68901b203436986d117c9202640486d30d961b445f4480d96fe1b345c2480990121b0c3638b8090132e0c3668b88900f123c66c48038ff225ca400c19520d119ee33d8a7a8ff70b1c804479388861e4a3cac1db0f291fe622390688fef00fc3bd473982a21ce23d9c1df04011ec60358e528f573c1c7828dc91d9a0fe429c863103211e4e7cf8fad078516862d08787810e0dc21d2c787074a2d023c7ccfb06f91e1e1d28786825304a409080288f0f0aa458b474b854e2d3a382c2a716b51bee58e8b850c7e2dba1f6c995133e18fc4bd42fd85fa0c1c56343ab87da0eaa37ac01f07de410a125c24b0df519ee536863f149519a653e86c314f5190e08882d8894b0a9425246358316179e0c0894a8af3196c5d94559834626240ff869520fd153e00c800d021d149e8f78bcc8a4717342de80468a3f178c85e451d8af219ea26ec51f19f50ee61a583b88937126c599435786ae0f3a24dc63f178d0b7625b82dc809301243d544718d5607242e8445d932e05f450d443383a218ba218c5e70d4e158c1ec441b85ce1ec21efc3a707bd0d561aa847b24210dbe83a836e87fb0c541a1807f0ec90fee2f490a087b7130c60043c98a9a06fa024c84f03020122155c4c901a20aaa1c0c1e102450cfe19c8f3e867b17b42ac4199863a066219dc5f107010ce606580c7005105360658fd6809324640a6804908e221641fe85271005053602483c91085012631a83c90a46053446886f5067618d425c8339067e1c14024433b81fe18d2024c049029a0f244018471122a3ecc2ee877f11de0cec19e83dd09c202dc3eb886e809305341e4880308e2245402489131f6617740a58635067e0cec19e854f0efe0f64477414d88e20f6c26e845d029a045c31a84b90296200c19c833f067610cc334878f0cfa1e2449c841b07f5053626e86350972200c19f833b0092113c32d8431029a1e3a22ec6350a46117446a43db8a46235431a84711006117424d8471100618d419d833d0bd6489405b811307b623e440186350676489408984b906720cfc227865b0e95126e4408fb3089e177432d851d10d10ff61fe845b0a010ff642783fd0936) (ReplayFast.packedGroup 6 0xa1636d82848fdf1f5c063831d00e220823a7c51923610d56277831d0d06131c1aa86068e8f215c59446bb8d761cde0c089dc8e1f197458b4707831a2c72173c2e7151d1b5e8c4921e893f075439d91e68837288c50689bf083628a21aac49f098e0d5420e46cb8bd220aa35dc18d030245ac4fa46558cba2792265c5e316d90aae36b89730996124c15585c70c66195435d862e8d5b029c2e5901b02d90d5e065833904ea0d5a335c6cb030e28aa2dfd07b178915ae3688b3c8ab300e481543d38da228a212cc03b206908866d6825504b2386c1108e9486b7053c341831d016a25cc3eb835b20d10c1635f85f507a50576182815c89fb1b7c4484025804a369a1a0c31506810d661e78fa706b213f21adc21523c90a4e0308fa50b7d091e0078cc0815f0d6c5e64021847202bc0108293048e4712099c13320a21ab2123c2b30ad6091c2ac456b8566432c1638f308ab3156419dc06d020502be01082930676467c11c81db029e02bc0678795108214947ae801323590cee149833b166a19ac14991b90ad608e435bc30f09da212a2b5c56b0cd62c245a98bd917c22f3412185e120191aa612690348cd7008414982f52215189e00681088ad700848688292811312a434b8088899f20ec25443c3814e07fc0e68c608267136c1e1411b8dae04cc17980b5026a17c408d42ab8b8e1b5c19e81a505560aec2f886b70ad6189a1a6c73904e9008601082930677306c11c430189da20ba16fc0cf029a14944c2811d03c201c4014428384ea0cea13fc315029a0a0c0b041c180960f3a010cbd9052600848b58238804308e4149802121461afc1778fed054222f419880270a4a133c08981c117c246845a983030d521fd4387827f04862cd20e0c0210a4a033c0e0814d0507047413a80e880432ae414982ef0cd608e418788bd01b20ccc35f8b350c6e2f841418c77016e2c2433f82df044e07641838c9b00420ae426f824316990a0e31b86752342201474c86a7044e1fbc5808ad10e9e0d320fac30109c507060fa8239019e009c29281c11fce19a20e0c1f50472033c0a78293117a0bbc34081c1050519ae149823385de442a0fac73705261c1c31b830f05de442c19986bf03ea2a345548a87157a2ab4549855523062acc85080b718ed07d61498707061e0bbc19986bf22161cdc31b80d903ea27245798b0b15a22ba425e8097235e16c43f9911283eb089c0ec9183193e326c0fa866b046646bc5dd42338fda1fc43a387c5164e08cc595466b962a278c5a48b4d05be025c2d8866a83eb2ce45ab8a2117520b7c12184bd012e16c40fa470794e62ae45848ba50e0e2eea180c7ef0e9e0c0239bc8bd052519ae26f873685cb0b942d880970a3e3dec88c46378c6e2efc58546378bc24732149c29316f10d6e2328b9686770f3c1e8835b075e00a2149c17f143904d636b833b026904ce19e86d7052604cc335863690ab147c7c691ce9087131437384fe907b089c7494677a0de3ecc22786e10ae23ea4448867684470764111913a9073040c63147f98d1e1fe487a482d85d2136c3cf41258eca0a2401682c7024a047c416483589b244d21dcc4b507520ee2410c4ed10691c1e2708706901f1ba48e2466785621dba0ddc317180e0df40dd86670cd617b440e862e83ef07dc6034647a3c6487a0c9c64703251a8e351837a876325541d8862e8d7b07dc35e47a585ea17342a0827a8d470e7c336424b83b60c4c125466d8ae601ac10e453b8b42181a08dc11b12e5064629d81908c97046408b8a4e85271b5c19e883d0a1a0a4a31bc66703ee064c32544eb89d6275c08089fe89d703f407f8b24852717c414944cd982a046433642fb8d460d32085c10b09d5079602082fa8217063411683fb021613340f2884f0d7e0a168e2828483cb079408585c98302215451544cd83ca042c257c18114461b3451442b78a8218ba0f2c2b7109e08b42578634823719dc05a85ed0bea25cc18e814f0d0618cc31b85c905b207947e5811a895f0fec08586bf12e602d42f884ef063a1a0c2788c1b0fae41a444885a1049a03b43038729099912b635f91c28787046432e86fe856f042c05d884f0302306c4fa41c183c219a205dc0bb056d042e0c6810a82373f9c1e1410b8316070425783fb09e2042c0c0884f0fae02dc3d2811b08d627bc42084d108c6270c4f584f30f463de428f84ad13e5046e42783fb02161e940c089ef137227dc231811b13d51e96435846307f60704142818110c91336266906d00ee11ec8f445038232045c4a944c987f62dca256d1a50dae270c4b980b513d6177441080b70786405441c428589de0c748bb90690fae053c34182ef095a31e410a8284821708b40e083fb0622042c7988c3505da0c440bb81810d0612bc2648997127e252449e84d108c6053c277906922ee13cc09887a501ea3ce416c91cf129a1b6c28144c9986a060425788bd10d221043eb80b71436134423184f30f461e947bc8f391086288c28f89d9239e2f0a085d01d0302252c0e08c3505da0c441fd88bd065a21a427788410fae41a48bb80c7023a048c147810302161324286803d101d21a60bb8181095e20444d889b509a2118c85588688def25cc26ec4dd01690dbe2b8836e838306340e0438187021bda141c30b0506256a336c65d2219070631a81c1056f060451541c190d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a44f147a981522cfa3d1c0a916a91e5e0548a188f2b02a45b8479181522f323bec0a9179d1d4e0548b7a8e7b02a45b1473781522cba394c0a916351c1e0548b368de702a455d46e581522a62369c0a913e11b2e0548a208d9302a450046bb8152276a343c0a917791a160548a088cd702a45a6465581522f6231ec0a9165518d60548bba8c6702a45be461d81522f8a2fac0a91729165e2cb8fce8be3032409487788bcf36e42eacdc9071236fa2e7c9f302ea26c22e4c17f1295149e2e4817f0a4d17264fa817513650486086812108f10d9623a83648b8f400c4c3817512b9170e27385010fd613fa03fc07f01ce472a2bbc17d130d15ae4fa852782d62972279cb8502ea05fc4da44f1a0de3f22023c6850d0e011a26ac31b1f6113460548a1c899315dc0f681f11a4d122e1d4848b217912c61b48ee0883702a420d44af81522e5a249c0a916a5118e23184930d9e1b145f3449396fe1b045c3446397ca2fac3648b8488c302a455c443581522cd2219c8630fb5106e7ff899887bf02a458442698152468a0d2c0a9179106360548998830302a45bc417781522d9a085c0a917bd02ee5f080a9831a060405489f5021621444278027017606940bb8a1a834b033c1868689034a13c4119c6eb12b641f415f8213838e0862085c84f10a2042c35b8a1a831721240bd410b8d12069405d84f102ee1bac8e2841a8153062c05440d38d960f7a054ca290152214c4fa40a9945210cc4fa894b0152213c0138a1b1296213c01381a509e2118c06986750caa01dc23d8efc81a7213c26a810a8153288c2198435109e08cc4e680a9143617543f8873d18ee02dc10989be8153042c2e780d303ba02a41348a1a84671aec0d280bb0aaa08cc4ef4435909e049c50d80bb034a08cc5064433834a28aa1fdc0a71ed90f8651185df14190f7e56f85df15b50f4e1328628867b18f41aa410f81e6043a0d2c8330c6a0694420884e856f0ac488e910a834b22f440287370302069431a884f0fde286a0d2c181139a18d442787d7016e02ec08584611036135c0c08463034a029c25884d1017613cc50a8a0d0f46178c1f08f79056e27ea0d2c181034a106a15bc3df1f79069640286df017613c415b8973016a17c435d8635021605dc8e284fd20d20694354861d20da0934394852708ee06a471f8f1f04b6376215bc6df0176202c0bb81a510210a7605c8796850b18cc50d422da42634620b8c05b025902ee0c585e7017617240b888bd095e02ee0b88853017505ee1878fb4817702ec35f817102f606963f383fb0fd2061e2c785c282f705ec43341718cd608b43698171030e288a0b8c18d02e2069414281350e0d0696402856a82e31afc21a828502e20cf40d284930b8e0aec15b829c82e3094c35f843508660bdc1e9835b02e110d60bd84c8850b2dcc0bdc28502f61722142c43502f610842578285109d10d621a86d3045910d60bd843502fe288a14cc2bd053110d65bf817b82f610d48cf843501761afc2fa884e886b05ec21a884f02161b9427e80ba886b213c0bd810b0dca1aec23184d10d7e060442389e5141a27344b980b50fae046417f865b0bba02dc21a855c82f705ec335c66b04591b46315883685571e545c341619f2e3f7c032816082f705ec155462b81fa04044f6456b8ad62c720b4c1690c550aae36886f3030e26cc155810a8de71b440c383d28da306044d5810b05560f4a21ac7510ea61c0c3c8843482e305c436843378be218b2119c17701b211840c686bb030213c43798233145a1bac19b46f3884219d437985e30c663c52379c9d10aaa2702119c17701b211840c0823302ee13c44fc86f3066d134e2e78e1088c306040bb8a2287c311841f0877d09a51356067827e82ef13543d48177030220144d347a98d76135608584d50f52135c4278181084213c4419861d142913560bb8d6d0302042c3fa84d5019e09fc4f244d58f52060426a47f58aaa28aa26ac4b108c628ac4e684d514191ea60c0810b10f220ca30ec6df066a187483484fd016a25cc41585f11f3110ce2e5843302d91876065805b0f51132e30e880d1485131e36584ca85fb0bf457182ff16850a0e263828287c313641f04305860a1f2a266c4db09990f4e1e989f48f2b10843ea46cd8d9a2f6a155c7f50555187e8f790b688e3187c238446788ce44a2125c15104951bd60a787948d2f1a0434b40d185ea0342218c81918ed06460a886f4813b137c218409b80660642001c09d0006026a440c26b0009203630e880c90ff21fc69b81f11a5921fe71e8c271d1914b63d7852c8f132dbc1a58b5e8a671ad43c4853290fb3c0476683b51a95134e26984f284430884736487b9f46313a151c243054646ea43cc6e5145110967038efd084a3b9243bcead03da39a220dc41b139918ce32a8a2a8bef18cc2fb480584a6201243ac5a900160ef204ac095128228da439c4010779022e0f080c9075e028404548719e5617e2435c5ad222521a677f8e09084a3b9a432cf9321a9215e24790fc9097087410c856903c5069e0d39166885f37f42178eda905f38248cd8eb4868f25841a3482b9f420d52402c1771009170e2e1862e8c3b18742f485e314f1187630e8a6a900b1aec6b6461d8bc2299a26ac4d50c391b4652e86d114f51fd617981a48fe742c4074450b85e6142a36dc2ed065d) (q (ReplayFast.packedGroup 6 0x2dc31a84350f22062c3f542cb8596329a23fc84107bd076642083df042a1f5c05b81d90c6a178c113847e82ef1afc30286cd02ee1bda331c6cf175917d634184630045173e18385f489bb13742e789af0bc626940ba89c289bb13740b5817f198a178c51f44c78cf605d437d4413898e104c4d6451d82ea05ac28e89ef138627ac08b8784882705fc52a439987321e9a069c41301a62e0a328c61d0c6f132c0ba84130a39187630e8149027a382a30eceb7027e37c22dfc48f1ac916be87f85b88b3b103c8624075a09a01d218bc3170d7915360ba817f1365147626e89f28a0b173c26ec17f02d6296a1b2c4cf0555030e1b280c2898f05d426344db8c96045453044cf82fe0a12263c16b13d112e62d6888b0a2912c62a6837689232bd42ef8b108917286c5b9816f14e10ae67b48ff70571104e06984c715c50e0619c802c817f02fc38e815c86630364198434785a6133a198ca59099612c452b42b9a1fe0d7c39f878a84fb12443d64259892214120efc4e7058e076c0ef878f1f61090659d8101142508ce2628412842b0084085409f8fae031c18e8821013e318a0f1c6bf004222443e541d98d7e25cc0bb8605108213720bbc67d09de0c7435f837d0bba1a0c010814f0c0a057c3e584d1092621048e28c7702960ba41ef8461016e085411381d905fe0ae4120824305b20bac21a4069804201a40bb86c1021505de01086cd0c3901a6034830f004218140bb80cf046505de30280210dd618140bb40698042181432886f100d205de31b834680d3181401086f10ca20c6406781771eb63d7403481db043209f412c8f1103c61b242d687f083c71814378865103c63c440bf85ad0e7909660e1909480d301a4010817703c60cc401081e30c0a3d6c7b286f10ca2149412c83810b5e3a5c6f1823101fa1ca20bbc02102ee122a198c6d3066226fa245c6050de2194478b438182fe1b92034c60500d218dc1c08177891605dc2ef817f0c6505de0bf817687030c64010838080d300843028069061e0e0637590a880d3008430286510de201a41a3c0d91e2d0cc634287c10d95078e3a9817f0fe101a603480cf043a0c6410f8525004e070c0da81c7068d01a630283070a4a0cc403480271eba3d6c06783190042194401186f100e212e426d81e3043226140e3851d100a09a475f41e3857e078c1c0857104d2146e7798f2107163c9226dc1cb109512e6013847a89171a142ef86ca88bf17842df42ab8faa0aac5ba4307860e0f0e0bf89fa860f12bc0558b5e8317136442a40ab8156062c2f540ab8c0a19dc03b80aa82c316c441e40ab8bd602dc2a983e5015614a48e2816117aa2f5c360845e82c3058426c830714562ebc1728ac2860f0c1c1e18bad140a2aac360859c87870c1c84c86c110a60b94514416197862f14506882d173d02ae2f580b70aa60f9435f83c308be02ac5e18bc5141a136c8b182e90fda1e7c79c8b9f0902329c55885a90cc502ae1f285530bd602dc35f845f061e0584055445f97aa286c5eb8bb705d2137c183879f0a36155c2ce8ba30b520e9c55b84c321d10f0e35f8023061e05842f580cb016e154c1f284e909820f0c5ea8a1b17ae2edc17484df060e1e7c28d8557174616a41d387c305050f0e35f855307ca02ac5e18bc5141a136c8b182e90fda1e7c79c8b9f0902329c55885a9078502ae35f906f0c0a03642f580b70aa60c3c1f285e309b212c45cd8b9d13f602ac183859d0fda42645528f3917160bb4653832d0b52073484a43e5a0de21c491283e5110e117c370863b16222bd4582888915cd117e1f288710aa641bc302852920b647142eb845f161e212430280d916222bd436085df1e4d117e837889109150f968378afd10e20f9429491c520de117c4248883139a2bac1d484b701fe0ba4545809720a5122e7d99061089d0f9622f867d10e217ac05b906f0d7e1b842458883097219fc25b83e515de274456b83a90a2a052c09387db106a2c1a1f2d06f10e217ac05b86bf0dc2122c44184b907ca2c140938ad48cff41bc43885eb016e1afc370848b110612e457f8acd07ca049c57c44b99622216c575448ba0de2bd432784c310e21b8435f85eb016e4894837814f16220f9458281270ebe2b54011830308820e9c2ab445f90e2154c8378b0e87cb19fc43885eb016e41bc26d8553110a0f9422f86bf0d8214a457b89cf15da177c0a584b90915117e44283e508be1334438855320de2c3c56a84d710dd222630285df01b23f7c258488789d2194a442d06f15f921c6438906f10f1220e8378af490f305fc4e64871a0de2b82433c4e50dd20e0a431cabf10a72b0c3608ac090a33f4c24c8652909f14348c648498b5e16b454148479bfe3aac09c8dc8906f29d453d85ad14c920ce7c88870905726ec2d78a068b6716cc531481b937a213450144a782a605440268f6700b200a20c1c2cf03060b4c160800b0b5207f42534693854a090c31f869290330bb488b4811889618d2406c181101705fc26847d38a8615243174749857a45ba331c0a7079e3da484a43f7814e172c1e743a1874200fc852400184ee18c41fb866300021f4c87b8fee8447137c11140a981521d2211cc0a9047102be05480ae8c6f02a431b4021815200821a7c0a9069d201605490b48feb02a45d347f18152287a3f5c0a917491b5605486d48fcf) (ReplayFast.packedGroup 6 0x6e659d8be50c7e2f2a0dbc17f030106d683480610fad06a60ca8458834b13b40658fb8833f15543d4415b8cda4272020c0410117115c0ed82ed119e07343594041a0de056c23a8a5f02b611d431d87a701f21ba41868041057e0cb40ad81d309ea18ec0da906f0dc219d40f082d505a61afc0cf80e90cd2071c10e8f5b034a07646f3808a834b3f941e2419f83a60b34837819f00e203320cfc63b025e19d43e490df081e022c0ec415b8c7606d4837812f01f21b8433a86bf1bce022c703813f1df904260d284b281e72f9c5e88b588083379c0da80f90dc2010435f906f0c7604bc33a808b1c0e04dc6e8408b8c760422020c4c101f21b8437486bf061a1f8483781b50082022c31d803b22fe00a40a8810701e6056c4278f83033e105427a847500460a2c20583ad053e19d452f81d9050a05ac2718484833f18ec3ec840f2042086c0e3819f14fa05ac515419f8c3a40440b5828513ba07d44f2415b81160c348bf803b0052041c31d906f0fb206d407c86e109821ba435f88510426067c0738219043e06e40e58833081e297c0ad8a7114fa294c2aa8a4a833f0f3c20785b882130a140b58a7109c61c3c52640f19e1e3c543058e8680830c348bf807100820c340da80e9019a03c46f3906f059e1f8407c86e90bae1b8435f80770046084c31d82d90656042410d81cb0386067c20781a910fe052423f41a9902a2afa0cfc67514be0764142816b102a29d2084cc5f1eb6162c0d481d480830104059801f1bce042207cc30d06660af483781b5039206dc204819f09860e0c888827d092e04bc1e680f904e9067e03b819e84273e4c7ca419f861a0cd419982bf036a084c20481b703920af4863906f01ba07340e98071038e039c066821b1f5a067c82d812f21bd067e1868333057e086c28082bd066a42a43f08207063e176c23c912b2126113c1d58a5f000a1234302819f0a56136c2ae8a15020227722aec0fd01fe05ac524451f937e03f40b58a3089b736a411e84db0e861c842cb44db847a07ac3a08d172382346a246c00511a6175c135886285c30b84547440980ee0c3419981b5036e072415e906f00e2123404584c3070600a488884970811123603881b5061a072419982bf057a0cd4837835f20b604bc86f80cd04250fa626d864b168d072618690a9021a416c2608333057e0af419a90c70fc241bc0da855d0cea15dc1f481c90a0213fc20784750d4616cc246819f0b1e121633a8a5f03b21214142448d96763d6c7b2848d090a147a2d9c1c7043515de18690a9021a1044280455d861a42a42f7810c83930c3419982bf066a084c0e485008a3f181433a8285137e3c3c426882a83930c34854810d20b60ccc15f8865057a06d433a83e9066a41bc2078475039240ec28f828514be074c0ec451f861a42a408681b520de1f8428f816b14fa1b0453d451fa0b605ac271ca5314e2155453e41c990ca19d415081c90bba067c2c78a5f03b20a140b58a7114a6090c8068a7c8393072410d41b5836a1afc8de44618cf605ac1fdc65914510c4e086840b20c506d606481b50dc246f20dac313019206d4837865b08c2138c1fd45158a221e62271c16b0369118606481b520de40dc33380c8836b03240da8667144506d60648461061a1f8451483130cb641bc4d98a2b09c61fb479c82e30c0a17cc0da8a0487f729f428a830d01921f848378a7b0c0a12046538a3d0b520fec41b4515a0de1f6c79b8514836b03242618313061a06d415891bd22160a5415f8985223e17c43bc8f5b0e761d7c2c545159eae29a2230d01d13ba0324837901d09090ade3f68f390fd6445423040c9a37a0adc15881b500420c4c80e830d065a115c14a82bf130a447c06485710a2a075439d81a90252425a28ac6230dd512762628020892705ac33d448582d6292a173c2e305cd0c4e158831288ff132470943ab8756093c096431386263fb415e81b5052d10d621a85b302d6206a21ac771158216c45d643dd8b36319c30143638d0217d219ec56121cd0bfe368862b13a90b9673481431b510b8607e81011429090659d80fd048106fe0df895506c5099e1598266859705fc2bb4291931e05f450240018aca00020f1c58d103907667728f0707123b520ebc1d30396391a0d2c847034a36e409c8df2834b0e242ea81391bed062e42e898682ef03fc39b41618042063209dce9d1d520e34755412382fe26fa04fc80d00d3027c03b8068813f085404f812303b213441878f3120d221040bb84611eaa1fbc15086a9086a12fc249879109ae03f40d2833d21e1048e3eb80c720d201c4091409f89a20c3c7989069013e3e7c148865b08fe1f5c08988410d06053c0b0818b0c6a178c09d418b829e0c3c34187d720d2044c23f809f1f3e196c798829102c20ba433e814b09de101c35f80b705da442c16c81d70fd614543ed818b0cd61d6c31e418b8bc618142d6851507521f6c165849d1ef20f741c480770b9d05860a58f31016e008434387f50e0e178c170816105da442c16c87a303ae0bfc121855d0e9a1d443208703090a147a0b0c0210fea18142eb81610de5027e23f87d7016e210401085dd013e134409d86870de61fd40ec82e5024e13643be413b82ee04ec3f541778c0a078c0bb413b8eb2118204fc0210216471435f80210c0a210484d813b013e0c3c798847f0fae))) (q (q (ReplayFast.packedGroup 6 0x21aa17ac0e70ab1013e027833c85bf21c404f42a585f20bf2010d033004109ee2a183a0815702ac04f423384660d2a12ec3e5013d092e3e68020848f0ccc907422184a60882121c6dd0039085e5d786c51759080609b81431bdd07f600c862682bb090c1528115020209740ae41e788d20a7a0e0cb3b108a2a6a0dfc2df0ca906f60f381c108fd04ee0f68537041608ec3a187410f7217fc284412d83b60bb418682d8822312d42994109930e0aa44bd40d380e201b401440d18c1e034c0bf883e8197016c8b6876b02590226066821c80eb1784507401381a200840df863b00ea032c89890ad093a0bd4038807706be004c80285010b7e105c2c287d90d2a022406c824703a62052044c021002616fc24e81bf05ea01d4038807706be105c2c2864d23661924280863b0f4e0a7c06891310402092c2c582b5074a04ea009c2f5004201d4038807706be06fc31d87a700da06f406880cb226242b424e80130212009c13d8201049604bc3e483a501123dc475a8f910ad20f0a044c3eb093a008434084f521ba0222084c1bf0222004c17a802100ea01c403b835f00da44c4856849d01b207f408484e909fe1a54202836903b3040c19c80e8821301dc00981bf02220084856913101b207f417a807500e20d7c31d87a7053e01b424e81d90d2a10141b4812d020607ec0e8810883fb00840df863b01960bd41bb81fd03a2405c0a1846683b300848569131002601d403b81bf0c761e9c14f80d1082614742c08330822301b40388075093a008417a868103b6077408883eb068e13d42748f7101b60204074401385ea008403a807100ee0d7c0df863b0f4e0a7c0689131215a074c00981db03ba03640ec834306b9004e0e3807700da073401090ad03a606fc31d87a7037a034403a9131093a0bd434081fd03f616f41a8807f02060fac25484f50e32085c15a8013050e4782068c021037e18ec89890ad01161b9c3e883d30fc20364280827d0c8a074c163830b08ea034433a87a7038e15f20dfc49d004206fc373850122221d521aec4dd1051080614f91d703b207440e58f9d00fe08720ecc67506ca07620dfc1bf004212748028436837f01d40109131215a1274340875509ca11cc10081bf01b201c403681bd04f606441f7914684f7040c06680e8840300842728075215a127417a86810f4a07442ca807100da145c0c883bc837f127417a807500421d5423981bf01960084239829f09ca01d489890ad093a1a0440a85a90b7a002c0c8807100da040c01480e9010e0334063843f0c6e20a2092c0270a4d032e21c827b0eaa01d41ae8021215a127417a868109ca444442186950a0a049406580e703fe080401e83db02210d7601087d1215a0eaa13dc0750042127417a841d0b4e0ee413d835d0b0a10140e8836900e201b41dec103103d0ee603a841d083e12743d28021215a03740f3864d087211d420881d30b2a0f4c0e5856907720ef46d08db71b4e48846d84439804242b424e90050a021b9c2824075804232e403a84d2883b008431d90ad093a0bd4340845f0dce11f413d85cd08f611d427a829f0f4e101420e8fe507d610e419d826e883b0d1c412841c880b008427a85a900161a04202840b0d2e0d44241c08701d111ee24e8021215a117c373847a88fb008431d849d0c9a0ee4233847ba00a1412233c475209a104414f87a70bcd117e010863b215a127417a835d0a021c64826841108ea0a7c3d384398772179a044ce19093a0bd4340801f07d6022221bc0210a021b9c29344158d86117c2484409803e006406d43db858e20ec3e143d380421b9c19a424781b21942051c0a31f3a091a1e6ce690c1e3aba1e1ceab0c3239a21decb3b05522dfa1dccb3b01fa288a1d5ca2302fe2dfa1b4c3eb08390d7e3bd84b104090d2e010841a86671274262841a860f05fc50a4305953a1b9c56042e78a923f5216fd001031a027c11c42d586d20a7a151c20907a507c663a81f11a5207b46a341f183d607c4715419f88ce11f42ed810d069e02a46eb40cf877a1dea064c6310135009e837819f0192009c06787d70cea09a403b80af88f602bc77e419fa0de0b5416f906f00420c1483780cf0a4a044c01387d7054605fc3948795033e18ca151c6bb0da61b2c3f382a30f2d0b560108305004e033c3eb852520de008403b82df053e3f7c16a91f703a611ec13486750a350b56377880504d24662169c34b053d0b3621c8483086d0b2e200880683771b7427381ba857f172c317429f853e0f0c5af429f857e262c14f8a5f173212bc374830f183614a44078c01215227ec5cd8b8b154a1304590870b17190afe0be89fa850b139c142429f860e297a142c6e1070505de2478f3c812b025442c8958815302a40bb86ba843f0b2c4a5421b840a26441af42198636443a034c4fd00d21952109c4bf097107d604b81f502fa28520fac63f03c305f45144097966207845968b3113ba03fc0a58b3d03ea1a3435f8213096e19f41a7850102d619ec1ed880f16522a3c1d4809702ae1c4c38a88350d72126c1dc8473164107d64ee849303ea084c59e8b31096e0d3c1ed880f16522a3c173874713ba1f9407f80972235084e0fa8219042619ea0fac1f513b9086659d834f015627740be897a842705ac4ee41f582fe1bea0f0c6fb03c218fc0e441e182fe27720e4c17f1451) (ReplayFast.packedGroup 6 0x17ac10a853a811f01444d08993031a16ec4bb83110dd20ba404790a912f5023e4ca818d071218fc0ae880f12b90146047805113360ba40b5818d0dd2263c25e895d12fa0c3c40790a910f625ec07e838902ae416c38982fb132d023e0c680510cce266a028c98f13260ba436085f30fc61f1435c87db1ef23cdc2d6867d097a052c1d483090bbe137c1098f57013a112c85e90f90d3a186c1ec808f067a10a402880c10eda0d7a10ac4c108de40120dbc0150ff902fe08a80be833f3ae4750833d1d4d0606738834b1cfd042e73581d31d1502ee36e835a80d302ec4068069083502ee20d880d0562042c268802707be0c547aa83350d7e08540c0827f018e12fc19682db00e20d0424c80e71f4e16a434887db1e6e204405d418181760adc408410b8216195404f841a8217067c0858689024e06020cfc4d1203a06da085c10b01ba11ac18a83cc82170634125810a83030d3c23b861f07b502a64058181063a1b7c0cf90a90151067e125841a815302a403b819e815346dc277831d031a43240544225802a162a0f9c425155506260be818913d1075e26190ee8383039c1e785a0837f0e1477b41a78ad2067600a8594831f3b3c780833d1dbd013e3958e7c80870ed40f9403184161be200ac1cb0b22143484e81d30a7e005475685411e1a151400285431d9e00dc71d871f0bfe395c2c785911dbe015c64780311e6608d200ac0150b22143484e80428093392c768804f1ae9010e2a2800503a6150c29f854100861cb439082711ce1010e0e985430b2200c67348e711c8639d419880570e66179473e8fef1bda09cc743844720d900560248545000a074c2a1853f0a82163c2c8850d0a5607b484e819d0e3e17fc83c801501ba063c01881ed033a1c7c2ff80431c8e323c751404381ba07b40ce87230f761c7c3de85ff034e323c7608ee31dc2095c027860b0e8a423c6bb8b3b1a8a0ecc4228042834f037472d8e4d1cb2095c2af860b1ace2cec0d3921e831f143484e8f5b21361abc3528207037e391c72d8e4d1cba158c31886610cbe09cc13c842108da37a200ac52b0a8214fc2a181d30a8a00140f6819d0e463f8c38f90790bfe14342c8909d0092163c00a81c1044a00c610386d70421005629585410a7e150c0e98545000a07b40ce87231fc61c3438f90790bfe14342c8909d0092163c03881c1044a08440738015031e075a00ac321047e04f40a1860b1e5e380c6e68ed100620ed41e5807b0029089611d860b1dc2323c72c41c19eb6426c35786a5040e08dc0df83211c8d06fe6478ee51d463b8c13b856521210676138819d1d623a72024c545000a074c2a1853f0a82163c2c8850d009203740e5909d037e3c4476b8e5f1d123b9c13881ed00ae1c7c2a885ff08ca3c5a0dfc50d0b2201240e985450396427406e80050a8614fc2a0858f037e1f7c19a81c10e3e1c8c2ff8fe3044a3ab47408e571dbe0c8c02b8c8f08d208d6103909b1e15089611286170c12390c73a84651d05089611290bb1d0908960f6823b047e081c191909b1c8e063e1068eae8093106c0e581d30a7e15042c785910fbe012424885910b1e074c02484930a7e15043ef8545000a150c287850d09ce11f411a909d03821c7c2ff818f21363f241be80d7182208441128c8f1ce908d672b8e5b0d162e145f282351c8507061388e9d1d9e39c4769861703da0c8c12b81c084e300dc4b888771c763a140f68f0c831f081c3ef8c8f213a3a8c76f849d1dc501262a280050a861504286852b1dae397c8ce803703421c7c2ff8049031e426c1038c8f213a3b9a0c7c6a1016a3c5c06b804f1b0901262ff85411e3614fc7888545000a063c286852b0eee3c5c2b08599009e01246c2863104e23c7477391510cdd127619290c089373dbc63944938b1e266c24986cf08fa261a249c53f0a821f7c4cf4491866a118a246c03706a512165ad8b410d9e2d6223ec1d306690a262f587d705120ddc376447b8eee1bb41bb82bb1e9911a630891fa88cb323c103909a81631a0c3408023119a02c4431445f8a1a4272228c5ad09e510e60bf8a0c886f0b4c76b442f82de329c5c24283850626fa1abc5370a7a3b3a141ca3d02de2a720a6c35709d2442418a814d1f6e11e408e8282884f3f9c12680b2884b441c69e439382fe28aa1abc4e9062a1d947db811d06ad0dfe40d89bf0b6220aa1b7c36f06fd0a2e1c9850704360a2a10bc21716c9108e169841d94da05ac0ba89ec883315b484e44179d563a7419e8ea2880b0ebc3f943e587fe1172054c5db015204341a78d1f01ca36ba1edc5db015204346eb43d3825e3f9c18780ab09d240221e6cc0902150ee68a686d50d3e1ed21d0c67b02e60fb21c8c425085e109c2118df6846735ec6be83431aed064e0c98232871f07dc2f686b0871b13542fb86a082ef05dc228438b89ce44221c4c99f131e252c4ca870b12d10e1e538816b14350e1676f83311d9d0d760f38b6e82230b4c1ae81110ee90dbe1b7837c86eb00fc10d42d1867a3b4a066c0cd05a10db62d7858886d714048848497098616242dc8695083243fa1afc38506e90a7e1c7829e86bb0e4414f434b871a0a7a1a3c465053d0d0e1c5829e867b0e2414f4331870e0a7a185c36d053d0bf61b5829e85e70f3475540a38146478a15cc2f3057102fe27080be84cf0bac13342f98976)) (q (ReplayFast.packedGroup 6 0x2f40e3813d1d55021673a833d1ce1019678282d11dc5006e042807f0fee019400d80d100b2427c0ab800985a60cf473a8dbf00123512169cd411ce200246dc426f81ca252a100cee51e0e0cf476a40d180b2421c0ce81d1102e01fc34c8f9d20490336726833d1c9502f67668edd1cfe39549178d7c810b006c01583e702c6452a00dc02b07ce0bec35f802305b6006c39c83df077600ac00d83df05f60f9c35f802305b61ce40f3808501d2058c05e83550676175a05ec41d08260b4c6dc81371be50216015801b05f60f9c35f802305b61ce4069854100ca00ac0f380e700360f7c39882fb07ce1afc01182db0e7216a400584a90586003c06380cd010a07bc06883550bae09bc1768827017a0ca410040d1883a104c26e82d31da1006e01582db0b52002c1f386bf0046006c06842db86a2120c89c40d18a82019401581e705860bec16d85d704720d5434a8f91065611e466a848b06d2080416a8071038e39d476e8ee101120342195c02d018e11e41b480d285b7004c16d84bf20d21bb216dc01300da1504032802b03ce0f9c17d86bf004611e41008103039a03a43a480b721be028c16d832b09e633542828413091617cc1d484d905aa3e3a051c0a30779040e2d4800b06a2422c08140658a4a1afc011802b05f60f9c032805f1f2a205c1aa85c680cb053c0168fb700ca0e7c18c90eb087d06e6768860f1ce1055e6ff81371b91026e0dc82411b9d00ae015835b06aa205c84e802b06b60d5440b819d02ad00ae229809b0056067440b833308d6171a015c09b0a6e1cc40ab84530fee017c827802a8a6f14ec0abc7f703ad026e22987f70c4a0f2c31081d700be14ec03c8d19213e00f484e806b18ce254404d815704de1b5c68a83ec831306244c744538fee151431283cb03ae017c29d84f7213a1e9c8278c6707f6114c0ec841d0a6e104a0ecc11f00e207622a2c7f70586150484e81d68403211c10083f99b7e0cf46dc41e780e21dea064cef51cfa35ec3cd8e5281373e7415d8f62805701e40ab802b007a00ec00280c91dfa371c765863107f2026a064c1e70f560d2c76a80c91b71150631282c3033914de16981e71d950d861fd83cd06c10d761a382d51db5075e29b81d682df05bc73e430783ce0c1c1ae453b88de1e9a13cc38904f114e627180668a5f14bc76185391dd914be298852f1d8d052e0ff814a8a6f14dc29d8ecc8a7f3a74755834b1d5114ee1988edc8a5b3b447678ecd0a6e01ac02485ff0a5914de0eb834306963b02299c2e902a63d3a295c5471eed10be7548e9d06623a8a0b7ce75066239c205fc35f071202fc0b7886114f905be217816f086502fe1c48a0d017e2732294cf031df20d0c7704525858642720ebcecb1db60cf477a406983ae01a2145c28b00d105360a6806885130a24034451d9ee601a228dc7df00d102ee05d806888f711ec034438d871a01a21bac37500d105de0bb8068871f0e3c03443d387a601a21c5c38b00d1142643380688197032c034436b86d601a2280c7cf00d10c16182806886db0db403441f783ee01a2121c24300d10a16142806888cf119c03441bb837601a210dc21b00d10c4e18980688083010403440f981f201a227fc55300d1030e061806889fb44440344381870201a227dc58900d113e62c3806884fb09f403441df83be01a227bc5bf00d1096612c806889eb195c03444f18b8601a2255c4ab00d113be278806889db193c03444e98cce01a2273c84300d113963fc806887fb0ff4034401d803a01a21bbc37700d1138e8848068845f08bc03444e18ebe01a226dc7a100d113562dc806889a716ec03444d18d1e01a2227c44f00d10f561ea806882f305e4034407d80fa01a2262c52900d10e0e1c1806889871c2403444c1a1ae01a225fd22500d112f62f580688973301c03444b5980201a2259c7bf00d112c68918068895f433c034449d8eca01a2249d12100d111f682d806888ef43d40344475a06201a2016c02d00d111ce3b7806888df18ec034446ba00a01a2234d03300d11196329806888533ecc034441b9eea01a21fdc4e500d10f9e27a806887bf11bc03443db88ea01a21ecc47300d10f36260806887971b8c03443c38dba01a21c4c4e700d10e1636c806886bf13a4034435b8dd201a21aac6e700d10d3e370806886831404034433789fe01a218dc4fb00d10c2627c806885f713dc03442e9898601a2161c5b50026205a15bce8910463c22140c3c31d69086610c806884f30c6c0db427790e643fa112cd7f1e023b7c1eb82251e1509a66b58e751cfe0f5c1344271867a3b82134c2251d0509360148821032a3a3a11dc0690c76130c3af8f7507a201c487f4239a26201a211ac37f02fa0a02109c3fb012d043e254840b021d063603480230d7e1c220b0cdf31bee0cf46ff40af9c0204dc6e5406980d208e2054c57b0b4203a204fc58d066d01a64069001031a1adc800818d00ee01a404f867504d202ba04fc80d20d206d40349001031a027c32a80a902c2462c3f7823520da01dc7d0824d058640a410942358dbe25ca10ac07123f1084e1aa91e881c30384734415d92ee0b7c58641579e0a3b4c1a58efa829721fc06f8aaa818301ac1f38f94817f17a4515409d802a3d82047c051031a263c4d0897d0d06139c7d983110b7617744bb89930752023c26080bf12ba) (ReplayFast.packedGroup 6 0x2fc09f835b00820f5414985290722144a09fc07b0f4e13b4085c3291db502fe03d84ed005200fc1b680e9071619d409f82730f4e01bc1a084d51fea14a46a480bf23aa0ca42b582831cee08c408540bf80f613b4014803f06da03a41c58675027e1e9c037834109aa3fd429485a90d7e138c20a8179017d04fe02082b105260a52085c07b0f4e01bc06e8e4f1cee3ba4106855b035e0d143978e291fc6073411e83211d5103262d187830191037e3a58b6a8193168c3ab829a80df01bc09f81a680df00a40e585a700de056c10e807b0736032401485a700de052c276807b091501be01485a709da01ec03787d904f6074c1c5861d01be144c020848a81bf00a404e85a709da01ec03787d907360e42064c34706ba35a457a406f81be03240a580290b4e056c085814900f60e6c037415b81ce0d0431284d482970d6c1a0410b8052072c6b485a709da01ec0ad40c981be00a413d85a70192125c0b3849909da0ba40e5807b03a6052c1e880e703a23d2428c816f021635a40adc3470915042e014827b0b4e032424b816703a6052c24c82e907a2029c0e88f490a3205bc06f814900f605940ad810a82df12cc0d8832d21e646aa0adcb0d02b62a2a085c57f0216050c6d5414b805209ec2d380c9092e059c0e983c702960d020b2c3471609056e1188ae082973d2434a884f03461d3a0a4c0290b4e0ba401f81cb04f6010410e80e7068213541b5862508e9037e06f813f8c460d0206fc569005209ec2d380c9092e3d240b340c98052138c2d3404b80264654025407b80520fec237853880df2c141ae8af4809f05441f583c480530d0403d806f029600a407384fb001e037c5d580c9037e069c02740c9883201ba014c07b005235ea03dc06f00f615b41e5407b82960674037c06f03ae09641e68149028a14fc1db810d05660c1a037c1d70052052c73e8d7b1dea039c7d6834109f63be4007860f01be2eaa014c02902de06ac05b8e7d041601ec064856d0ad23b6c10e806f1df103261de807b82de00a476581d7213a06ac05b80c90bfe1ebc73e8ef50ab614c42b985831df100a6014807b028a36e203dc02900f60cc40a2841f1b7d01ee0148145076d00a60a5816f016e037401d83e303ae060402f813f02ca03bc014807b07f20d2c78385650eba05643ec909d02b608241fd839f082a3c0a1fcc03b03ae017c077802900f605bc05b814b01ba32fc766855b0eba05643ec909d04120fec224852d0a660b0a09fc3f9027e37ca1fcc3e3069604fc6ff43e3883e0f2e0e98149085d0ef60a5819c82df05bc1de8e4b06960cc472a841f1c990ef60e5806b03ad0ede6dc834b1b9105be3d881d702960edc729414b82de0d04312835b077a0f34237846b09160d1c0a543bd868218941ad8307029505be0eb816f04b30c6c1fd87a682df0d040eb805f05d2003c151414b84b214041a086050c46107c0b781d1029505be0e880e702de06fc06e81cb1ad2001437c80371d950ede2b7819c873f145c2868f9f062e3e1219fc56d03390cee20984510a090b6e23e834107b609141c3847d06820f6c12282db14d20b6c0b58a0c85b711f41a083db048a0b6c13787a705aa0cec08b8df686770d041ed82d508fa091416d826f09e21e9c53e833b0cea255c529865d1bf50cee8de82db86820f6c23e82db048a15aa194c48b05aa335216dc2450a990a2e16a848a84df46f4097424586be08861a08337079a11e2061c71b051500f6038800f102a00f4061820500ce0dd420685110a1a10d4282834f0ce23c3c079824505622cec0c282210286132428f403d801e10d40c7402b87d611e200dc0111071003e35f80230b5200ac17d83e70036003c01e800b05b603de254844101ee05c201ec00f1f9a006a007c175003600ac17d86bf004600f41aa85d700e2003c2d4882708da002c194403d801e05d401583e7007200f41378541210e06742e388170e921a6437a87fb03f509be00d802b1c4a09ba195cdc902863aaa137c03900761fdc03880092412352c1378e7e865344e42204175803600ac17d85a90d7e008c005817508820b6c7e6800f227105d62d4800b003600ac1f382fb0d7e008c0ba807102e203dc16d84a882e3032c19c817084e310cc653423f8fb2258401d811d862a047419f417586b6040e803821e803708fc00d835b0d7e00ac17d83e70c4a1fdc0818175004615ac01682db018e1ce4069417584e205d40bf806d0652003c00f838113650ca601182db0e7200a401d831884e316a4005802305b610fa081c7a70d7e008c01583e70b52006c005847905f618141ad8625079618843fb823f020609c47db80c705b60b1420590df01a509c607380dd0826122c27982710633058409b82d387f23722138c0590016008c205803b08220e9c04380290f9209c40b084bb0cfa04f408b88090d221f8c3f286b900ca0edc1698ea31dba3b8473a81cd038e0334002820d13050b4e19e842d0856339c34d42d19d363b0c7628e6f039a071c7118e4903d626da138c4bb1a46045c404903d0d21040e2d4800b004603a40b1808d0206319c1bd835109520f8c209848b09e6335433e84bb07520b5426c8ccf1e95040e23c802300da040a11fc01b00560f9c1ad85c7005a3edc18c86d68373001404281b9047e1d0c3908f9b12e235020dcc0850372183c13840d1800a)))) (q (q (ReplayFast.packedGroup 6 0x7604e81a7003906ee43d8d5881470f845154075907e028c03a89c483170ccc27e4173856203220a3c43916d6051c506817d02d6264c534824b12860b6c26291c517860bac5d88b9f15621c2c596414786b604be21c8b6a80330d7c90f807902c60064065402b87de00aa095c06707be0d8208dc4790051035e0ff80d682132aac119842481c3485c82090770255035e23f81f28173289c0bf8b82816b0a6463391550ce1020612182590236038415a80b50b520e241e1800b071e17040dd81cf09a602040fd40b5823609641e180b500ee13e407082b504860e241c784d301ae073c2a58005051e151c2e081bb08ba136c05c83ed12d2042414e8d6e821308a40f581171a4902e606b80b9021205cc11441099ac6051c6b740e18b2601dc05a811b04b2090c26980d70212075424f81f9037609441d2812f08ba03840c541098b260f0c31684d318ba01dc05a84d30b260f0c06b811b04b2090c1c484db0d4a18141c785c10a8e076c084829d03ba1bec6c683b91b11077615481731495076e06b829d046102ee1eb8d70816b01dc121811b04b202d42e085c505ee02ea05ac3c30712134483480b50bda0e3c14681da8237090c1e1838909b60984268831d023614ac0ee838f0a9608bc136828f09e908be18e803b1f8213d20eec1dd0786090c13084d1016a17b423b83d920da096a0eec3c30712098423b83d9063a053c178836f03ba01dc117418b8316140c6f7426184b2149a12dc4930472176212cc3c30712090c22788bd08520d041c184c107b2407c8de906c8487164c1214251878613e2121c3c30c5d08ce4008a9c84630e846b941fb8d060abc17b828683b73f9c11741cf878612e20e2c35b0c59064e0c9851c837f0d7c27a816306320aec16380e704c204320d8c0b101de05c20d7c399027a105a075c14301d502c60a182d28037006c05841ad862a04747db41ab82e605f45ee86c7135906a66e98dc90c3236a2051c5df0bc62742031c2ed00ee07440e99085001e0cd200bc01700c6039c06b409788c2025a031cde7094e022c186801703b6018c2b48015008e04b47ed91e31ff6115c0e782b104a22064892844f1eb9005e17680171eda076c23881fb038a073c2e886ab0ad2166c1a785f8802f0bb406b84090fe6005c0e880a283470fec1ec830880a3252c028899e83030aac1fe856a82f30f7c3d3416f8af618a20b2c50f0a1a0d3c02085fa82b70f6c0614157841a0e72087c0712149021632d82430555006e30986171cfd000630280770036021408781d3013a06740e881cb1d5a3c3c89e80051cae3c3423c84210001043e0c782631029021600d827b010a0adc058ce810c323c02042c27b102a01dc01f90a50a1e1434826801b0c0a3d6c2fe834f0472009c2638f0c8037006c13d881500ee00fc852850f0a1a413430280b10c26185415b80851d0902c600d827b102a01dc01f90a50a1e143482686051e0a39fc30b82b7010b3d6c2fe834f0472009c263401b80ee02142ed81650c0a02c403b816f0c2a185c15b82fb07ce2054302815b0036016c2a781568037043c01c803b00360f3c904837e821f01dc0e6800503da33a41318ecd01ba071c05e8c7301ce07043918d4b10fa043c38692090005056e195803b02b505be40a816784c601ba0b2c60503a602740d381d1039603c423c8005084205143058e691c86000474241459d5e3c4c0008e58810b181403b84b3002602140e981cb013a069c0ce913d06ee0af415d810d052e0b941d2860b028a36da042c07700da20540b28615041202120b2c81500ee12cc0388ecd1cfe056c0e681c7056a001472a827318e61c7c2ff85e5035a3b747d68d7c82b73aac195813d1ffa37fa0a4ca1b02fe2dca0a3c1170cf5051617f824104620b82022c0450f6e47e416583c4828318041f840af815e103c1ef83db027e1e9c0c7413f9c0204f40e98eac81d704f46ca40c380be00fc06140e382fa279205fc069017e3bac76480c51b86050c0e98ea480d3080405f8efd007e03ac87f8f0f00ce0ecc7b48f07000a04fc75980e31d0e360c30a921f01ce03746a9910310ae01a41a280d308f2081c0d48408827f050c09e8dd10b3a381a071c1c71cba3a1c07181058c2a04ea075cf07081e37441ef83f3026e050c826803f1d663c6470381c7039a3f3472e800502e23a1c12d803307e203ac38f87250bfe1c443cd81051b0605540738d5282170f9c16d40bf817e042c78383431dc9042e05f845b0052017c1cb909f028a37741a58dbc817f074c085841f017d042e22d8029068e016c02f845508b902fe22d802900f2427c01f80bf06623a940a38dc2817f3a7c0a081471bea0de46de407b9d5e4564756406f810a39fa014c13f005202fc03383cd08d601ec3d3810b005202fc03383cd06360e241a0846b0fee00fc102807b0f4e01bc1ad80411eb614a440a883f02d6132a09fc029017e019c1e6846b027d02fe05f84ed027f01ec1a38386817f01ec3d38edb00de01ec05f80e7014e00a42d5834109da0ca418f835b1dea01bc03d87a70466037473e8ef70c2a34ac72981c3000a07b4557835d156902fe03d8029007e03a405f81c71d520db4276813d027e01041498dfc827f01ec3d384ed017e071c7548143027a0ca46e087d91bf102fe0748029007e0db41c584e3068213b403d87a700de) (q (ReplayFast.packedGroup 6 0x3400c81fd0b8e0acc0d740098006427c03c801101960c62003c0591a32427c08382d3001205540728edd05aa2512001c0c90d7e008c0eb83e708f20f3406e806f00e2000c007818f0362105c0e381cd005e08fc0b882d306d20544201800503da001c0198ec11d9a392c30a80570aa21be4768820b0b4235d2017c1d701920c640b081b1082e07340e38003001e063c03780dd0d7e008c1f38479000a07b40038cbd1d823b34725840b00aa26dc0548ed0800f075c06480dd00de000c007818f08f20f9c35f80230072001c073802f067a066c0f680bd01a2071c0b0823f065500be6bb8edd0c2a00bc002824900620c840e38416805f07340e1841715920332003c18f00de075c0038d45076a2eac30a8edc800f01b43ff80e90a6a01c41e683f3067a21f45d5849b102600142d081cd081603dc423400383ae01b403780c90d7e008c1f3847907e60ecc08e80ad039a0014001853d093600dc1a9818f0ed2025437e8fc5020d000e0eb80ad039a00140e3806d023a0ecc03780dd01921afc01183e708f23b3406680030e5a1c847cd8d4101ce02546ba8105031d000e0018ecd03ae02b40e380cd00ae00e4038806f08f20f343cd8c8f1e6635d41038ed101ce052c06c8107096206641d582d3045605544fa4003815a073400281d708f203241f386bf004601b408e803b012a106c1d780d31a8a03a405682a1076600e4038806f01ba0fcc0f5802f019e1c8c393870d1fc61d9c001809902fe0554003823705a6119c10380ed0a5e10247df835305a100ee0eb847907e600ec0c740cf9f8a3e6c76140ad83ae01c420b81af030502561e682750782422a01dcec11dba14c41d9806f0b52185424d83cf000a039c0e681c31aee105c5648e4c8073025401d8038812b03241ad80cf001e063c04a80ad031235141da8ec0812b0324007818f019e181435f80dd00de06c404a84171aee071c0e6800500633b0472680370061041e0918d448193075c16d84788077033c01d8d7700da04741d981d708f2042c03780dd079a0fcc30282db095e0634074835b04ea0fac25483ad06a2063c31481170822041c11f852f012603240e381cd000a04ec24d8e48822f075c23c82db007603a41e6806d023a042c0c6827507d612a41a8862906b612bc03880cf06d21f1c772818106ca09fc2a6403b81ba00ec04ac03903ae11e401180cf1dce01c404a80e708360ebc06983f71a8a01bc1ad86050362105c0e6811705a6119c0838065012606cc0a582071306001208bc15522c226fa04ac04d03ae0f9c1e6800f0c520704205809181ee0c6201dc1d708f21afc16d4039807600e400c80910b8d024e1d282b5082d00ee04885c7019e351400c803b05a60554803894a8123075c23c83cd08ba033c1ad81c5096a1d84137816101260afc0c3822d1a8a191c04881f702e5024608b81190a0628cc04889a8812711741ad81d708f20f3425a826f02c2033c049915f0db6255a049c11702320d6c77381bd016a351404a86db0a06024c4d441bd86b60bbc1978956827304e40b041239a960cf46a040cf810a085c22e4085823600a4085807100da0214200840d081e065c0fc80150b1a169c0e981d1008e0efc239826d02da033c0a382d5024606f41d281b303f5061613681bd04aa095c2ba818483f3046c014806d010a065c2008071021607e40c680ce83f3046c014806d010a065c207840d080201c41e6810b0c5e18a435f835b0786177401184a9074e07e41df814701d20b5405b81fb0366009c15285a517ad07e608d83cd0052042c0368085032e100431786bf004607e4254417582ea1e740744085810a051a0d8c071027a060e0d88160810b08bc0f983c300e208c40d9867506b60d9c0c18201099e02120c1c18301ce07cc1ad82d50c4a07440ff88810245060e08d83cd0052042c118814f045e07cc35f802300e2060c1f584a906b60b541b380e9093a0d44314857f03a208941348005182207b4091423183e60d6c145422f85aa0d9c0f9811b005201c41e6810b0d7e0d6c3118621004601bc0c7848b029e060c00f83eb228e12a40e08371005a0fdc11f82d3024607b400281cd0286105a091c123152d085e16a814683f7046c16d835b0516051a0bac1750b4e168431441f982ea169c054862883e70b6c08d41b386be06b20c1c171070105ae521816b1395052e202841a826737b46ff860f1c0504760a882cf04ea060a05ac073175607e435f833503a607cc00d84c10bad01ce03f81b303f21afc148814b05b601cc1ec83a3038a17745d08baf174602d4099835f097e04745a540b5940a05ac532407f83f21afc05a83fb08fa07ec02c807f059e0ec423981d30566130c13e8313038a13ac7d682d283f707e435f80b508fa0ec4302831f097a085c06e814b08e6074c15981c7021a13ac169844503f6365c6c88d5d1a56364a114d193213d085e31c898e83f707e41588a65022a2d2a05ac1f90d7e085c31781fb03661fdc0eb8479079a12d4137816107d21b6c15880b5065d085e0e9912f03f107ee3b181c50ae60dea0d9c1f90d7e0204188844f08520e24341814b05b612c40d98479076209f485484950fd20c4c275801505a507e610b81dd0d7e020420984e5048907ce5d786c1175907765d5866316c9076e73f8e830c1a3a220e7c385003901f615e82c500f9) (ReplayFast.packedGroup 6 0x240f34019805200c420083cd0d06002400c8039001a00fc036834f040a065c293850f09521e1c144403180ce002601c8029031a01c400484a3005609dc42b80a101a50026014818d00720e0c03880310a66002423c810f008a0104023c35b0a4d010601c818d006201c42998029001211e40878041008b00e4093819520d2148a020c025031a00e401880710052413443a80091ed2043c293850f0a1a00a423c80390a660ba421884b109ce17e440a804108b219bc80e812101a50106014847900b63f040948f8704ce026a004c039031a21d42998029006200941ef80d3009e03a40048629102a0eac21480410812053433a80f300d1002601c818d0a6600a4069804f07be21d401880250012009c0208526801303a401c838305d210240a68045069e12bc097800905aa0522004c3ab1dba002476f404581b219d41ad836500d100e601483fb0216046a018c02902f2117c0874025804a0854018862505b500c601280310b4e07440b640318a86009401482150b1a011c200810b00e21edc2998039005208541ef839b004a00c404281d105ea07c2018c543004a00a410a858d008e100408580710f6e14cc0188039808a03a2018c025005201c43db821507be03142a1858d008e10040858533010a10342bf834908b6034c17a829f0ee61e341ac845b049e196c2cf8113059a2ada012c215005206741ca80c506920f7c0858401081a0094020818d00e200c43db85330072011602780d28073069c214809d0fe6074c0e880ab029a1c5c6308b3b01e602fc01c847f028606146cf4039955e0b5455a4025804a01c43db402580520674085840106c600c420683df0ade069c04e80c50a6600e400981cf0a360ddc123804b08f60b0402287f303a605341d2847f137e2afc01280f104ba08ac15540398052042c01c82c9036e01363768006807300a40858363080214cc0ce8031008a001c0d3809d0dda03a40368f9f04f2036a018c8750585001e018800680230f3c06b400780ee0b6c006800700760854026827d0a0201fc01c8010809b00ec01c800d00ee0d04003804d07f611f4173838300fe00460e980111cd23a74193878880ab051c75180bb1d5d013603b81f280770034316807704c60d0403b82db08f213f424783fb07060034010862f0c5a00e42938027024e069440187b307ba076422c4039801a01dc1a0833505b611e41fd85090042019c038886d03a619e4086801b088a05ec017c0971c0a04dc6e7401b821a0c640328097097a047c19c400d85b600bc00d80770682001c23c83fb001a118c4018504805f006c03b8341066a0b6c436847907f6139c08686790135006e03b8341000e004401d801b050216a40e6800b00720b6c07c91bd10da09f4261847905ce0fec2738383062619e416190230bae130400281a9128e19cc019802f0f5500e6003834100ee00ec00d8039009a076c16d82e702cd01361c48007003601dc1a086190c223c0c2cd84ef05b60b9c76683830472108c0ee403b8022074c0d38e690c223aba01cc00708c600c6199807709fa07ca017c61903b5001e1a08077000e00c476b4007800e00bc773833d1e1200e400382db00e2050c7e08dd2805f11140f94007807600bc7048137027a3ad40e9800700be427c6e940078632001c23e82288077015c02a8fad00b2015413e802905b611e4073823b0046015c026843f066600ec0bd805c80770cfc01d881721390156014802f05b600b423c83fb0706015402ec02905b611e427e8333066a21b433c80971e35016620f862c80af07cc1fd802f0046382427e827d091e125409b813d08b200e4169819f06260acc02b862d0ae2149c83480270941015e0178e0907f60e0c09b813d09fa00e424a802304fa0b4c189847d033e0acc01d83330bae06fc02ac413086e107201dc2b70c5e0eaa01cc1d31d6900be017803183e60fec23e838300cd00be018803f072e01e490f805d0076074c01c802f00a900e601f8079072e419401c405580aa38b46e28e511af23bc477780571cf5015602a8d851ba6397c78d80051d12015e0a0879a80ab3c8c6c58e631c82377c74883f10ace38da01dc82f005f0e5c01d812b0a0e00ba01dc2e909fa0e5c22e90d910d100e60bb802e80633da423e81cd105e0e5c207802f90d2117200cc40d0791004635f82db00221afc3aa834080231afc0c586bf00320044150849080330a8435f8335003200760938526803301dc15086bf066a004400c8031005e092c00e807313ea2dbc3c480ff1b7204f46f980711f8100be15086bf066a0e94018801907f600bc34083330326145c2c6862d032215cc1dd917502720b4a017c0110d7e0a8419a802e80630a8435f8335074a0044262850b005f15ac00ec705054e113200cc0290fa63f52008c6bf003200bc040809f076200743e98010805f0a8435f815f066a0e9400c8031005e131427c806680630ccc03e81a30571006635f834100320072017c6bf02be0a8419a8485054e15aa00ec6bf12e60a8419a83250ad500661ec86bf02be0a8419a83a507f619942218447003204d400e81e30a4217b41be81d124190076269815f0ec218bc244828c803341a415086bf066a0074037816106462d0408a8a5c8023199414685ed02d1003619983368013185473a400780de075c001845d000e002402d81610632))) (q (q (ReplayFast.packedGroup 6 0xbec257800c800700a400382fb0d7e008c00087a70072427428b819100da01c4844843b0952000c15980050b520f0407480b7001600842578147001b049400386bf005200043d383df001a00440e482dd0fb63cdc1c9844b10f1004600386bf02fe26fc50b8223138d003600386bf170a09c44fa400b8052001c17d86bf004600043d38039213a145c0c880030566001429380098052001c000909d0a1a145c2e98239004e1afc01182fb007201b403890890f4e10ec25483c101d202dc2d4800900162dfc05c817f1396088c5054009804e01b40008209000e1afc16f8415001208ac7414009970e2dac54e84df19a100160368001041200a4712826500120f3c151881501ce00b42824003805200043d38039213a007c21d83df00da38940388121227a043415a824d09ce00ba000c00506661a04014800d000206740018517007201c40369089002200540748787067200ac2544015807201c40018005002206b400983330d02039c059802500590046000800d000a067400182c30966149a002c00103a600a40068001033a000c161851700720634002833512da0bec0388063002203a43c384a901ee00ac25f84351d5a02bc1dd80ea8023000c000800500c601c4014833505f625b40c6800d033a0b0c01c80e7097a10d43348ead010604f407b8e00800b0034026800d0002067400182c30a2e069c04e8015007206dc7cf8317067607446088005001a00040ce80030586038409f4005801a00040ce800305860024440810880070034000819d0a2e069c04e8015001200e400183cf01d20e0c0e98011000a1bb413c8f9f029500160068001002a067428b800900060f3c00c81d1000a00e40d380e903a6004400b83830ade027434a801b0bc60974293401b9dc23c5416a8144803300e40068001002a067428b800900060f3c07481d30022005c03885a90ade006466a8e6900f6391c10682de8023139c00885d2803300e466a81ad01bd005e000800d0006074c01c838301d200241e781a7033a027400b884f06aa0eaa00bc013002216dc28240119eaa0c3c00b400b909e0d544df817f1535000e01480110016001400680010142000c00c86bf0046029417483b3033a15bc004803900da039c0699089005612a41e0801b01de36fc6dc8da31b9631446af401b80120d5c0068001034e06742b78211043a027401c845902c6046c0b583f3027e182c24d8ed0803300040e980d31cd20b9409e80ef1bd9000e00080030286074c734400b83a20002001c00103a20ecc000800d033a15bc0d38009000a00cc00180ff01fa002c1ab81a10e3e1c9c2ff8767091a039c024400b80221afc01180a105d200e401485a90782002c254802b01a5004601c83828007001405280a70052003400081a705d206742b78009007226fc0f6800b00063b4465f8ecf0782213c25481cf0056022403a40038016001401980fb07660004006819d007214f4001848d006a1da437e81a1000e074c03682531b660fd475680952279000e0198001005200340ce856f034e0fcc080847903421c7c2ff800700da039c00c82111dbe323c72b4001801200a400183df007601c435f82fb004600447e080b1082e006c00082af004a0654293402580e200e4014801f02a645d407b80c7001f020c074400180360024014800307be00440388fc105a610f401d86bf0046003401c8241012600040948533001d006e004802900060f7c00880711f8202c420b803909ce0acc2ed801a802300240148161027a105c18c800307be0434159812500120034014803b02c204f420b800307be0c6408682b300de0374293815d20d206fc37682d70d12089c1158304801b0034004803b000601c400880e7004a02841808046804b0024006801101ce00ec35f802300520bec036807100060f7c01c80250e72034c418815303ca0242012c00d00120044001803b00da05bc00cc6bf004600a417d8039001e0f041a64011801a002401d806f0c0a03740088621028e00640e681c3082e0c8401282fd061600c419e80cd02ae3b42018c0dd1e0647ec72a402580520034004803b00de00640e684170642070c00886210006181406e8ee11c9a47ec1068053047a05843a084470bfe0dcc1004019800a066c004800d00760044007814707ee18841ad83c300de037408381eb137e05fc0dc8a9f1d9a3c0c2f48c1e80230024006806d059e00a401d80e90d7e008c17d807100060f7c01c8629079e168407b84a924160c62006c011010a001c31286230c0a3b7c7708019001a00247608e7501ba00dc37c820f01ce35da00cc0070c4a00440428edf00123b041e78d4503a200340ff80428023001c1ad86250012074c0e8800d00320f3c0ff801104d62aac51a83211539006600681d3039600a41ef800706b61894311857f0c0a116c06e808d01ce087402a8211028e0894134832103da1be456e8a7f006604443568ad8801b074400240098062003400c80290012141c012807100ce086c102851502b601a2018c03100320024012807103ce08147ad8814801b00c400c80290012141c0128039001a00fc1ba8067018601b435f82fb040a03cc2008197004606cc254852702ca139c413803d010602ca018c0090052009401c803b00ce1fdc35f82fb080218a4011806d032e05d4254401980320f0c00340198032) (ReplayFast.packedGroup 5 0x66003800d000212fc25e8061026203d40be8a2307a613fc0a78683069e0a14859812d071a00542138213046a175c0dd401389fe28a418781270025005e00589dc802727942378a15094a3cc44ee4011801a288c5068a2b10be2792003c0090022139c00080130022001c02840138002268400089930002004c8a44015879a12c2009c009001a0004009877f0d6a00440da84bf097a053c1a78407089e15c445e83110d06001c4c7899b133e0be4046887b05da431c0ef912d03de46248ee82d9051e080c12f8642802700240008011069e101c00384bd016e12fc2ee844f131e42f426c845d088e12aa008c001043d001e00085c90002001c4c382850002264c00680011342266c26f85df0026257409384ff132e00444cf894b104e25a424087db1e6e458c353857912ed004e0ac8002800f001c00a800105d212c44d04011801a0004008899a800f0034000899b0006005427f800700231b044cf4007800225f4004800105d2001c2708465132e1cd44ca4007801a00240008303097a02dc18784bf029e0ba44cd818d000e0f4c4cb86070aaa0e9c2ab8de712f1001e0048001001a063418180b705d2266c0038557074e12a422084f6801b000400480130022003400c845d003611cc1ad84e905660cdc00b91bf02fa0f342d489e713a60ffc4f0401ba00e004a00cc01909d2007200cc0130022038a00bc0090441004e0008011002625f200ac001130d004e00084e9043d0046004800f06b60cdc239800d079a19e42618495056609f4189801103ea05f450a89dd0202373a008c0090002003c1ad833705d209cc006899f011e252a007c001020500360048468801707840be8a150002002c0be800d016a452c51181270b5a0f92006c0010016135c22e8127201d002e00580e3096e040417181ab0d25002e00084b702020b8c187817d13ca1a4c25284ad04690026000835f2295001e0008992800b00048a584ff200d000e8a5800180ee001c35f802300520bec0368071000200e43d3909d08764224254800301a6021c00740038052001c000909d0a2e1e9c1ef806d0412389435f802305f607a401c801f0322000c00986ad014e0014376879304321fca002c0a7097e022c3f940038052001c17d86bf004600043d38039213a145c0c8806d041201ac712826500060754002835b09ce12fc8c7881520750016000806d00521e9c71280c104120994005800501aa04f4099400580160004036826504120bcc00280090a09002e014800700024274038806d04ca1e9c35f802305f600e4844843b0952082431483c101d202dc01c8029000e008403680010412099431485a9028e)) (q (ReplayFast.packedGroup 3 0x3400180110d7e003c00485dd089e196c05a8001000e136425e84bf002a02dc08990bd0f021c0437f801b1429001e00d8a0c800300440028001001e001c006c01b145228ac3608018800f004435f8285216611f4003400b80221afc00b4007802600340058006800b0014003400180021172004c009080d006e0be800680330034511401780120cda008c0030022003a009c00702fa2772008c007001a13fc0be801100260a141a78015055a005a009c007001a00440be8a0d09fe28a451184bd016e028c3ee8827137d00460038001001205f4009845d141a12f405b89e500320044515848707521334502845b09c5) (ReplayFast.packedGroup 0 0x500020ba400540018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25889 : (runProg 6 (evenMask 217) (s25889,get4 s25889 0) p25889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h68 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),(R Z5160 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2164,(R (R Z6070 u40 40) u104 104),Z2164,Z2164⟩,⟨(R Z2838 u103 103),(R (R Z7372 u40 40) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4251,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1386,Z5421,Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z475 12),Z4659,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1565 29),Z5572,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6640,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3333,(R (R Z7803 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4853,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1815,Z5748,Z1815,Z1815⟩,⟨(R Z2649 u60 60),(R (R Z7148 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u88 88),(R Z5186 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z2868,Z7517,Z2868,Z2868⟩⟩,⟨⟨Z277,(R (R Z4410 u60 60) u124 124),Z277,Z277⟩,⟨Z1413,(R Z5465 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z7696,Z3208,Z3208⟩⟩,⟨⟨Z554,(R (R Z4710 u60 60) u124 124),Z554,Z554⟩,⟨(R u16 Z1623 16),(R (R Z5614 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2516 113),Z6916,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7832,Z3489,Z3489⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4902 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u68 Z1860 68),(R (R Z5799 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2719 113),Z7216,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R Z5227 u103 103),Z1254,Z1254⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨(R Z2967 u60 60),Z7556,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z321,(R Z4524 u103 103),Z321,Z321⟩,⟨(R u93 Z1487 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6542,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3266,(R (R Z7733 u40 40) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u12 Z575 12),(R Z4757 u78 78),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5660 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩,⟨⟨(R u84 Z1017 84),(R Z5103 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1960,Z1960⟩,⟨Z2771,Z7258,Z2771,Z2771⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z2247,(R (R Z6371 u40 40) u104 104),Z2247,Z2247⟩,⟨(R Z3021 u60 60),Z7614,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z356,Z4608,Z356,Z356⟩,⟨(R u29 Z1506 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z6596,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3300,(R (R Z7772 u40 40) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z771 u80 80),Z4800,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,Z5716,Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z7050,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨(R u93 Z1082 93),(R Z5131 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2002 u40 40),(R (R Z5867 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2796,Z7284,Z2796,Z2796⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1153,(R (R Z5167 u78 78) u103 103),Z1153,Z1153⟩,⟨Z2174,Z6082,Z2174,Z2174⟩,⟨Z2842,(R (R Z7376 u40 40) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z239 65),Z4334,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨(R u45 Z2310 45),Z6444,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R (R (R Z7666 u40 40) u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4668,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1569 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2495 49),Z6660,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3341,(R (R Z7807 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4860 u103 103),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1821,Z5752,Z1821,Z1821⟩,⟨(R (R Z2653 u20 20) u60 60),Z7160,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1209,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1209,Z1209⟩,⟨Z2203,(R Z6186 u88 88),Z2203,Z2203⟩,⟨(R (R Z2889 u88 88) u104 104),Z7532,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z292,Z4442,Z292,Z292⟩,⟨(R u12 Z1425 12),Z5476,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),(R (R Z6504 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,(R (R Z7705 u40 40) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z558,Z4716,Z558,Z558⟩,⟨Z1639,(R (R Z5622 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6950,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,Z7851,Z3496,Z3496⟩⟩,⟨⟨Z934,(R Z5061 u78 78),Z934,Z934⟩,⟨(R u45 Z1873 45),Z5810,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4174 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5240,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z6256,Z2230,Z2230⟩,⟨Z2989,Z7588,Z2989,Z2989⟩⟩,⟨⟨Z329,(R (R Z4543 u60 60) u124 124),Z329,Z329⟩,⟨(R u93 Z1491 93),Z5522,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3273,Z7739,Z3273,Z3273⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4764 u78 78),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩,⟨⟨(R u84 Z1024 84),(R Z5110 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1970,(R (R Z5844 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2775,(R (R Z7266 u40 40) u104 104),Z2775,Z2775⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4223 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1355,Z1355⟩,⟨(R u12 Z2257 12),Z6384,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3042,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4616,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1510 29),Z5554,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R (R Z6606 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3310,Z7776,Z3310,Z3310⟩⟩,⟨⟨Z776,(R (R Z4810 u60 60) u124 124),Z776,Z776⟩,⟨Z1770,(R Z5728 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z7100,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨Z1098,(R Z5139 u78 78),Z1098,Z1098⟩,⟨(R u109 Z2115 109),Z5871,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2807,(R (R Z7324 u40 40) u104 104),Z2807,Z2807⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5173 u78 78),Z1167,Z1167⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨Z2849,(R (R Z7493 u40 40) u104 104),Z2849,Z2849⟩⟩,⟨⟨Z261,Z4352,Z261,Z261⟩,⟨Z1402,Z5444,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,(R Z7677 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4686,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1583 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,(R (R Z7811 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4874,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5777,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u84 Z2670 84),Z7175,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1216,Z5209,Z1216,Z1216⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R Z7540 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4460 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1444 84),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3243,(R (R Z7709 u40 40) u104 104),Z3243,Z3243⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4726 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u80 80),(R (R Z5635 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R Z6971 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R Z959 u20 20),(R Z5069 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1920 u103 103),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z7239,Z2750,Z2750⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z7604,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z347,Z4567,Z347,Z347⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R (R Z6570 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3280,(R (R Z7744 u40 40) u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3577⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5114 u78 78),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1974 u104 104),(R (R Z5857 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R (R Z7270 u40 40) u104 104),Z2781,Z2781⟩,Z3854⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4236,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1359,(R (R Z5300 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2270,(R Z6402 u88 88),Z2270,Z2270⟩,⟨(R Z3046 u124 124),(R (R (R Z7644 u40 40) u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4635 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6614 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3314,Z7795,Z3314,Z3314⟩⟩,⟨⟨(R u16 Z781 16),(R Z4818 u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1786,Z5738,Z1786,Z1786⟩,⟨(R u113 Z2612 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩,⟨⟨Z1111,(R Z5143 u78 78),Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6040,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2818,Z7349,Z2818,Z2818⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4039 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u88 88),(R Z5178 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨Z2858,(R Z7505 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z270,Z4364,Z270,Z270⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6472 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R Z7683 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4699 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1593 93),Z5601,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6907,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R (R Z7815 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4895 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u68 Z1853 68),(R (R Z5783 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2682 49),(R (R Z7207 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4156 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1223 u20 20),Z5217,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R (R Z7544 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z308,Z4516,Z308,Z308⟩,⟨(R u29 Z1483 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z6534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,Z7722,Z3260,Z3260⟩⟩,⟨⟨(R u12 Z568 12),Z4731,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6977 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3533⟩,⟨⟨(R u84 Z969 84),(R Z5091 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1946 u40 40),(R Z5827 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2763,(R (R Z7249 u40 40) u104 104),Z2763,Z2763⟩,Z3811⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4187 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R Z2998 u124 124),(R (R Z7608 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4591 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1499 93),Z5533,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6578,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3293,Z7762,Z3293,Z3293⟩⟩,⟨⟨Z724,Z4775,Z724,Z724⟩,⟨Z1755,(R (R Z5702 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7028,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3585⟩,⟨⟨(R u29 Z1044 29),(R (R Z5119 u78 78) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1998 u40 40),(R (R Z5863 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2785,Z7277,Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R Z4244 u60 60) u124 124),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1370,Z5309,Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6418 u40 40) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z7655 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z455,(R Z4647 u103 103),Z455,Z455⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u104 104),(R (R Z6628 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3320,(R (R Z7799 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z785 16),(R Z4830 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1799,(R (R Z5744 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z7144,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨Z1140,(R Z5147 u78 78),Z1140,Z1140⟩,⟨Z2156,(R Z6054 u88 88),Z2156,Z2156⟩,⟨(R Z2834 u103 103),Z7363,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1146,(R Z5161 u78 78),Z1146,Z1146⟩,⟨Z2165,(R (R Z6072 u40 40) u104 104),Z2165,Z2165⟩,⟨(R Z2839 u103 103),(R (R Z7373 u40 40) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,Z5422,Z1388,Z1388⟩,⟨(R u45 Z2302 45),Z6434,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z478,(R (R Z4662 u60 60) u124 124),Z478,Z478⟩,⟨(R u29 Z1566 29),Z5573,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6644,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3335,(R (R Z7804 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z791 16),Z4854,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1817 u103 103),Z5749,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7150 u40 40) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1203,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1203,Z1203⟩,⟨Z2197,Z6178,Z2197,Z2197⟩,⟨Z2871,Z7522,Z2871,Z2871⟩⟩,⟨⟨Z285,Z4415,Z285,Z285⟩,⟨Z1414,Z5467,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6496,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R (R Z7697 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z555,(R (R Z4711 u60 60) u124 124),Z555,Z555⟩,⟨Z1624,Z5616,Z1624,Z1624⟩,⟨(R u113 Z2517 113),(R (R Z6924 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z7841,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z920 84),(R Z5058 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u68 Z1864 68),(R (R Z5804 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2720 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z5231,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,Z6240,Z2223,Z2223⟩,⟨(R Z2970 u60 60),(R (R (R Z7570 u40 40) u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z323,Z4528,Z323,Z323⟩,⟨(R u93 Z1488 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6544,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3267,Z7735,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4758 u78 78),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z7000,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3546⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5104 u78 78),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1967,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1967,Z1967⟩,⟨Z2772,Z7263,Z2772,Z2772⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨(R u12 Z2249 12),(R (R Z6372 u40 40) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3023 u60 60),Z7622,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4611 u60 60) u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1507 29),Z5541,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R (R Z6602 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3304,(R (R Z7773 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z772 u80 80),Z4802,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1762,Z5720,Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z7056 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩,⟨⟨(R u93 Z1083 93),(R Z5133 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨Z2797,Z7286,Z2797,Z2797⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R (R Z5168 u78 78) u103 103),Z1154,Z1154⟩,⟨Z2175,Z6084,Z2175,Z2175⟩,⟨Z2844,Z7379,Z2844,Z2844⟩⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1394,(R (R Z5428 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z6452 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,(R Z7667 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4671,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1580 93),Z5580,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,(R (R Z7808 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R Z4865 u60 60) u124 124),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1826,(R (R Z5758 u60 60) u124 124),Z1826,Z1826⟩,⟨(R (R Z2654 u20 20) u60 60),Z7162,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R Z4134 u78 78),Z35,Z35⟩,⟨Z1210,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1210,Z1210⟩,⟨Z2204,(R Z6188 u88 88),Z2204,Z2204⟩,⟨(R (R Z2890 u88 88) u104 104),Z7534,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z294 u78 78),Z4450,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5478 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩,⟨Z3235,(R (R Z7706 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4722 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1645,(R Z5627 u103 103),Z1645,Z1645⟩,⟨Z2522,(R (R Z6951 u40 40) u104 104),Z2522,Z2522⟩,Z3498⟩,⟨⟨Z936,(R Z5062 u78 78),Z936,Z936⟩,⟨(R u45 Z1885 45),(R (R Z5811 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2742,(R Z7231 u88 88),Z2742,Z2742⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4176 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,(R (R Z6262 u40 40) u104 104),Z2233,Z2233⟩,⟨Z2990,(R (R Z7589 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z331,(R (R Z4544 u60 60) u124 124),Z331,Z331⟩,⟨(R u93 Z1492 93),(R Z5524 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3274,(R (R Z7741 u40 40) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R (R Z5677 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z5111 u78 78),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1971 u104 104),(R (R Z5847 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,(R (R Z7267 u40 40) u104 104),Z2776,Z2776⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z5291 u103 103),Z1356,Z1356⟩,⟨(R u12 Z2260 12),Z6388,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3043,(R Z7636 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z406,Z4619,Z406,Z406⟩,⟨(R u93 Z1527 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R (R Z6608 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3311 u124 124),Z7780,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4811,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1771,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨Z1107,(R (R Z5140 u78 78) u103 103),Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,(R Z7333 u88 88),Z2810,Z2810⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,(R Z5174 u78 78),Z1172,Z1172⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨Z2851,(R Z7501 u88 88),Z2851,Z2851⟩⟩,⟨⟨Z262,Z4356,Z262,Z262⟩,⟨Z1406,Z5449,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7678 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z512,Z4687,Z512,Z512⟩,⟨(R u93 Z1590 93),Z5588,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R (R Z7812 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1846,Z5778,Z1846,Z1846⟩,⟨(R u84 Z2673 84),(R Z7176 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4147 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1217,Z5210,Z1217,Z1217⟩,⟨Z2211,(R (R Z6202 u40 40) u104 104),Z2211,Z2211⟩,⟨(R u113 Z2921 113),(R (R Z7541 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4462,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1450 84),Z5494,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2333 45),Z6524,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3245,(R (R Z7710 u40 40) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4727 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5640 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R Z6973 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5070 u60 60) u78 78) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1924,(R Z5823 u103 103),Z1924,Z1924⟩,⟨Z2754,(R (R Z7240 u40 40) u104 104),Z2754,Z2754⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4182 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R (R Z5255 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R Z2995 u124 124),(R (R Z7605 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4576,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1496 93),Z5528,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R (R Z6572 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3284,(R (R Z7745 u40 40) u104 104),Z3284,Z3284⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4772,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,(R (R Z5699 u60 60) u124 124),Z1737,Z1737⟩,⟨Z2575,(R (R Z7014 u40 40) u104 104),Z2575,Z2575⟩,Z3578⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5115 u78 78),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1975,Z5859,Z1975,Z1975⟩,⟨Z2782,(R (R Z7271 u40 40) u104 104),Z2782,Z2782⟩,Z3857⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4240,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1360,(R (R Z5304 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2273,Z6408,Z2273,Z2273⟩,⟨(R Z3047 u124 124),(R Z7645 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),(R Z5561 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u40 40),(R (R Z6616 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨(R Z3315 u124 124),Z7796,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4820,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1788,(R (R Z5740 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2613 113),Z7125,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3652⟩,⟨⟨Z1114,(R Z5144 u78 78),Z1114,Z1114⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨Z2820,(R (R Z7354 u40 40) u104 104),Z2820,Z2820⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4040 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,(R (R Z6138 u40 40) u104 104),Z2186,Z2186⟩,⟨(R Z2861 u40 40),(R Z7507 u88 88),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z271,Z4378,Z271,Z271⟩,⟨Z1410,Z5460,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6477 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z7688,Z3205,Z3205⟩⟩,⟨⟨Z531,(R (R Z4700 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6908,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R (R Z7816 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z883,(R (R Z4898 u60 60) u124 124),Z883,Z883⟩,⟨(R u68 Z1854 68),(R (R Z5786 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2708 113),Z7210,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4159 u78 78) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1224 u20 20),Z5218,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2217,Z6216,Z2217,Z2217⟩,⟨Z2942,(R (R Z7545 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z309,Z4519,Z309,Z309⟩,⟨(R u93 Z1484 93),Z5501,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,Z7724,Z3261,Z3261⟩⟩,⟨⟨(R u12 Z569 12),Z4732,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5647 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6979 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3538⟩,⟨⟨(R u84 Z971 84),(R Z5093 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1948 u40 40),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2764,Z7254,Z2764,Z2764⟩,Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4188 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z2999,(R (R Z7609 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u103 103),Z4595,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1500,(R Z5534 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6580,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3294,(R (R Z7769 u40 40) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z729 16),Z4779,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1756,(R (R Z5705 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7030,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩,⟨⟨(R u93 Z1070 93),(R Z5122 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1999 u40 40),Z5864,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2786,Z7280,Z2786,Z2786⟩,Z3873⟩⟩,⟨⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1375,(R (R Z5310 u60 60) u124 124),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6420 u40 40) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3051,(R Z7659 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z459,(R Z4648 u103 103),Z459,Z459⟩,⟨(R u29 Z1555 29),Z5568,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6630,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3324,(R (R Z7800 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4835 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1812 u103 103),Z5745,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2157,(R Z6056 u88 88),Z2157,Z2157⟩,⟨Z2835,Z7368,Z2835,Z2835⟩,(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3996,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,Z6074,Z2166,Z2166⟩,⟨Z2840,(R (R Z7374 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1389,(R Z5423 u103 103),Z1389,Z1389⟩,⟨(R u45 Z2304 45),Z6436,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z484,(R (R Z4663 u60 60) u124 124),Z484,Z484⟩,⟨(R u29 Z1567 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6648,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R (R Z7805 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z792 16),Z4855,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1818,(R (R Z5750 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R (R Z7151 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1204,(R Z5188 u78 78),Z1204,Z1204⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨Z2877,(R (R Z7523 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z286,Z4420,Z286,Z286⟩,⟨(R u12 Z1416 12),(R (R Z5470 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6500,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7703,Z3211,Z3211⟩⟩,⟨⟨Z556,(R (R Z4712 u60 60) u124 124),Z556,Z556⟩,⟨(R u16 Z1625 16),Z5618,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2518 113),Z6929,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,Z7842,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z921 84),(R Z5059 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1865 u104 104),(R (R Z5808 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2726 113),Z7224,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4168 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z6246 u88 88),Z2224,Z2224⟩,⟨Z2978,(R Z7571 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z325,Z4536,Z325,Z325⟩,⟨(R u93 Z1489 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6546,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3268,Z7737,Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4760 u78 78) u103 103),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5669 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547⟩,⟨⟨(R u84 Z1019 84),(R (R Z5107 u78 78) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1968,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1968,Z1968⟩,⟨Z2773,Z7264,Z2773,Z2773⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4212,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,(R (R Z5282 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u12 Z2251 12),Z6376,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z7632,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4612 u60 60) u124 124),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1508 29),Z5545,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R (R Z6604 u40 40) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3305,(R (R Z7774 u40 40) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R Z773 u80 80),Z4804,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1763,(R (R Z5722 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩,⟨⟨Z1091,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1091,Z1091⟩,⟨(R u45 Z2084 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2801,Z7291,Z2801,Z2801⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z1155,Z1155⟩,⟨Z2176,Z6088,Z2176,Z2176⟩,⟨Z2845,Z7391,Z2845,Z2845⟩⟩,⟨⟨Z247,Z4344,Z247,Z247⟩,⟨Z1395,Z5438,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R Z6456 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3171,(R Z7668 u88 88),Z3171,Z3171⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4683 u60 60) u124 124),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1581 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R (R Z7809 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4872,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1832,(R (R Z5771 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u84 Z2661 84),Z7171,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4138 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1211,(R Z5192 u78 78),Z1211,Z1211⟩,⟨Z2207,Z6192,Z2207,Z2207⟩,⟨(R (R Z2891 u88 88) u104 104),Z7538,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z295 u78 78),Z4454,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1440,(R Z5483 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R Z7707 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4723 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6952,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R Z957 u20 20),(R Z5064 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1905 109),(R (R Z5814 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z7233 u88 88),Z2748,Z2748⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R (R (R Z4178 u60 60) u78 78) u124 124),Z88,Z88⟩,⟨(R u93 Z1293 93),Z5246,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,(R (R Z6264 u40 40) u104 104),Z2235,Z2235⟩,⟨Z2991,(R (R Z7597 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z332,Z4548,Z332,Z332⟩,⟨(R u93 Z1493 93),Z5525,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2381 u78 78),Z6564,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3278,(R (R Z7742 u40 40) u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4766 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,(R Z5682 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1972 u104 104),(R (R Z5854 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2778,(R (R Z7268 u40 40) u104 104),Z2778,Z2778⟩,Z3849⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4228,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1357,(R (R Z5295 u60 60) u124 124),Z1357,Z1357⟩,⟨(R Z2263 u60 60),Z6392,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3044,(R Z7638 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z408 1),(R Z4623 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),Z5557,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6610 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3312 u124 124),Z7784,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z779 16),Z4815,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1772,(R Z5731 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R Z7111 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩,⟨⟨Z1108,(R Z5141 u78 78),Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z6030,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2815,Z2815⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1190,Z1190⟩,⟨Z2183,(R Z6122 u88 88),Z2183,Z2183⟩,⟨Z2853,(R Z7503 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z263,(R (R Z4358 u60 60) u124 124),Z263,Z263⟩,⟨Z1407,(R (R Z5451 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7679 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z518 12),Z4691,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1591 93),Z5593,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R (R Z6893 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R (R Z7813 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4886 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,Z5779,Z1847,Z1847⟩,⟨(R Z2675 u124 124),(R (R Z7180 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4148 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1221,Z5211,Z1221,Z1221⟩,⟨Z2212,(R (R Z6204 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z7542 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4504 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5495,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R (R Z7711 u40 40) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z564,(R (R Z4728 u60 60) u124 124),Z564,Z564⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5644 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩,⟨⟨(R u84 Z967 84),(R Z5071 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1943,(R Z5824 u103 103),Z1943,Z1943⟩,⟨Z2757,Z7243,Z2757,Z2757⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4183 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z5259,Z1321,Z1321⟩,⟨Z2239,(R Z6356 u88 88),Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R (R Z7606 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4579 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1497 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6574,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3289 u60 60),(R (R Z7746 u40 40) u104 104),(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4773,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z7017,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3579⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5116 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5860 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,Z7273,Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4242 u60 60) u124 124),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1368,(R (R Z5307 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2279,Z6412,Z2279,Z2279⟩,⟨(R Z3048 u124 124),(R (R (R Z7652 u40 40) u88 88) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4643 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2467,(R (R Z6620 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3318,(R (R Z7797 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4822,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1789,Z5742,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3653⟩,⟨⟨Z1119,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1119,Z1119⟩,⟨Z2150,Z6048,Z2150,Z2150⟩,⟨Z2822,Z7360,Z2822,Z2822⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,(R (R Z6140 u40 40) u104 104),Z2187,Z2187⟩,⟨(R Z2864 u40 40),(R Z7509 u88 88),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z273,Z4380,Z273,Z273⟩,⟨Z1411,(R (R Z5461 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R Z6478 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R (R Z7689 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨(R u93 Z1595 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6912,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R (R Z7817 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z905 u20 20),Z4899,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1858,(R (R Z5787 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z7212,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4160 u78 78) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1226 u20 20),(R (R Z5219 u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨Z2946,Z7547,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4520,Z310,Z310⟩,⟨(R u93 Z1485 93),Z5502,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R (R Z6538 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z7731,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4751 u78 78),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5650 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩,⟨⟨Z979,(R Z5098 u78 78),Z979,Z979⟩,⟨Z1956,(R Z5830 u103 103),Z1956,Z1956⟩,⟨Z2769,Z7255,Z2769,Z2769⟩,Z3818⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4194,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1330,(R (R Z5265 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2244,(R (R Z6369 u40 40) u104 104),Z2244,Z2244⟩,⟨Z3018,(R (R Z7610 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4596,Z353,Z353⟩,⟨(R u29 Z1504 29),Z5535,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6588,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3298,(R (R Z7770 u40 40) u104 104),Z3298,Z3298⟩⟩,⟨⟨Z750,(R (R Z4781 u60 60) u124 124),Z750,Z750⟩,⟨Z1759,(R (R Z5706 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z7037,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2000 u40 40),Z5865,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2787,Z7281,Z2787,Z2787⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4247,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R (R Z5311 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u124 124),Z6424,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z471 12),Z4651,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1557 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2484 u80 80),Z6632,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3328,(R (R Z7801 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4846 u60 60) u124 124),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R Z1813 u103 103),Z5746,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R (R Z7146 u40 40) u104 104),Z2626,Z2626⟩,Z3680⟩,⟨⟨(R Z1143 u88 88),(R Z5156 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2158,Z6060,Z2158,Z2158⟩,⟨(R Z2836 u103 103),(R (R Z7370 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4000,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1148,(R Z5163 u78 78),Z1148,Z1148⟩,⟨Z2173,Z6076,Z2173,Z2173⟩,⟨Z2841,(R (R Z7375 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z495,Z4667,Z495,Z495⟩,⟨(R u29 Z1568 29),Z5576,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6656,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,(R (R Z7806 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4856 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1820,(R (R Z5751 u60 60) u124 124),Z1820,Z1820⟩,⟨(R (R Z2652 u20 20) u60 60),Z7154,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1205,(R Z5189 u78 78),Z1205,Z1205⟩,⟨Z2199,Z6184,Z2199,Z2199⟩,⟨(R Z2887 u104 104),(R (R Z7531 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z289,Z4434,Z289,Z289⟩,⟨(R u12 Z1419 12),Z5472,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),(R (R Z6502 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,Z7704,Z3232,Z3232⟩⟩,⟨⟨Z557,Z4714,Z557,Z557⟩,⟨(R u16 Z1626 16),Z5620,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2519 113),Z6948,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7845,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z923 84),(R Z5060 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨Z2731,(R Z7227 u88 88),Z2731,Z2731⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,Z6252,Z2225,Z2225⟩,⟨Z2979,(R (R Z7580 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z328,(R (R Z4542 u60 60) u124 124),Z328,Z328⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6548,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z7738,Z3272,Z3272⟩⟩,⟨⟨(R u12 Z581 12),(R Z4763 u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z7004,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5108 u78 78),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1969,(R (R Z5840 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2774,(R (R Z7265 u40 40) u104 104),Z2774,Z2774⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,(R Z5288 u103 103),Z1354,Z1354⟩,⟨(R u12 Z2255 12),Z6382,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3038,(R Z7633 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u68 Z380 68),Z4615,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u29 Z1509 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R (R Z6605 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3306,(R (R Z7775 u40 40) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z774 u80 80),Z4809,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R Z5727 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩,⟨⟨Z1095,(R Z5136 u78 78),Z1095,Z1095⟩,⟨(R u109 Z2110 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2804,(R (R Z7312 u40 40) u104 104),Z2804,Z2804⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4018 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,(R (R Z5171 u78 78) u103 103),Z1158,Z1158⟩,⟨Z2177,Z6092,Z2177,Z2177⟩,⟨Z2847,Z7397,Z2847,Z2847⟩⟩,⟨⟨Z256,Z4350,Z256,Z256⟩,⟨Z1396,(R (R Z5440 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,(R Z7669 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4684 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R (R Z7810 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4873 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1842 u4 4),(R (R Z5776 u60 60) u124 124),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u84 Z2667 84),Z7172,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4140 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1215,Z5208,Z1215,Z1215⟩,⟨Z2209,Z6196,Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7539 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z296,(R (R Z4458 u60 60) u124 124),Z296,Z296⟩,⟨(R u84 Z1441 84),(R Z5484 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,(R (R Z7708 u40 40) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4724 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1654 u88 88),Z5633,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6956,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R Z958 u20 20),(R (R Z5065 u78 78) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1906 109),(R (R Z5815 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R Z7235 u88 88),Z2749,Z2749⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),Z5249,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z7598,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z334,Z4552,Z334,Z334⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R (R Z6569 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3279,(R (R Z7743 u40 40) u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4769,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨(R u84 Z1030 84),(R Z5113 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1973 u104 104),Z5855,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,(R (R Z7269 u40 40) u104 104),Z2780,Z2780⟩,Z3850⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4231,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2269,Z6396,Z2269,Z2269⟩,⟨Z3045,(R Z7643 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z434 65),(R Z4627 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),Z5558,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R (R Z6612 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3313 u124 124),Z7786,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4816,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1783,(R (R Z5735 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2605 113),(R Z7115 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨Z1109,(R Z5142 u78 78),Z1109,Z1109⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,(R (R Z7345 u40 40) u104 104),Z2817,Z2817⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4038 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z5177 u78 78),Z1193,Z1193⟩,⟨Z2184,Z6128,Z2184,Z2184⟩,⟨Z2855,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z267,(R (R Z4360 u60 60) u124 124),Z267,Z267⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R Z6468 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3198,(R Z7681 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4698 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1592 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R (R Z7814 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4891 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u68 Z1848 68),(R (R Z5780 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z7182,Z2681,Z2681⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4155 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1222 u20 20),Z5213,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2213,Z6208,Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R (R Z7543 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4506,Z300,Z300⟩,⟨(R u29 Z1475 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6530,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,Z7714,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4730,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5645,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6975 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩,⟨⟨(R u84 Z968 84),(R Z5089 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1945 u40 40),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2762,Z7244,Z2762,Z2762⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4184 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R Z5260 u103 103),Z1322,Z1322⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨Z2997,(R (R Z7607 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4580 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1498 93),Z5531,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6576,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3292,(R (R Z7747 u40 40) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z696,Z4774,Z696,Z696⟩,⟨Z1751,Z5701,Z1751,Z1751⟩,⟨(R u49 Z2577 49),Z7022,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩,⟨⟨Z1042,(R Z5118 u78 78),Z1042,Z1042⟩,⟨Z1996,(R (R Z5861 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2784,Z7275,Z2784,Z2784⟩,Z3866⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4243 u60 60) u124 124),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u124 124),Z6416,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7653 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4644 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1552 u78 78),(R Z5564 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2473,(R (R Z6624 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3319,(R (R Z7798 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4823 u60 60) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1791,Z5743,Z1791,Z1791⟩,⟨(R u113 Z2615 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨Z1131,(R Z5146 u78 78),Z1131,Z1131⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨Z2831,(R (R Z7362 u40 40) u104 104),Z2831,Z2831⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1198 u88 88),(R Z5185 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2188,Z6154,Z2188,Z2188⟩,⟨Z2867,(R (R Z7514 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z276,(R Z4392 u103 103),Z276,Z276⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R Z6479 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z7695,Z3207,Z3207⟩⟩,⟨⟨Z551,Z4704,Z551,Z551⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6914,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z7831,Z3488,Z3488⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4901 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u68 Z1859 68),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2714 113),Z7213,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4162 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1227 u20 20),Z5224,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2220,Z6228,Z2220,Z2220⟩,⟨Z2965,Z7551,Z2965,Z2965⟩⟩,⟨⟨Z320,(R Z4523 u103 103),Z320,Z320⟩,⟨(R u93 Z1486 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),(R (R Z6540 u40 40) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3264,Z7732,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4755 u78 78),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6987,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3543⟩,⟨⟨Z988,(R (R (R Z5099 u60 60) u78 78) u124 124),Z988,Z988⟩,⟨Z1957,(R Z5831 u103 103),Z1957,Z1957⟩,⟨Z2770,(R (R Z7257 u40 40) u104 104),Z2770,Z2770⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4196,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1335,(R (R Z5274 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u12 Z2246 12),(R (R Z6370 u40 40) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3020 u60 60),(R (R Z7611 u40 40) u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),Z4604,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1505 29),Z5538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z6592,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3299,(R (R Z7771 u40 40) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z768,Z4799,Z768,Z768⟩,⟨Z1760,(R (R Z5714 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3594⟩,⟨⟨(R u93 Z1077 93),(R (R Z5130 u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2001 u40 40),(R (R Z5866 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2795,Z7282,Z2795,Z2795⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z5420,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z472 12),Z4656,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1564 29),Z5571,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6636,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3331,(R (R Z7802 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4851 u103 103),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R Z1814 u103 103),(R (R Z5747 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z7147 u40 40) u104 104),Z2628,Z2628⟩,Z3682⟩,⟨⟨(R Z1144 u88 88),(R Z5158 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2159,Z6064,Z2159,Z2159⟩,⟨(R Z2837 u103 103),(R (R Z7371 u40 40) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25889 ok25889)
