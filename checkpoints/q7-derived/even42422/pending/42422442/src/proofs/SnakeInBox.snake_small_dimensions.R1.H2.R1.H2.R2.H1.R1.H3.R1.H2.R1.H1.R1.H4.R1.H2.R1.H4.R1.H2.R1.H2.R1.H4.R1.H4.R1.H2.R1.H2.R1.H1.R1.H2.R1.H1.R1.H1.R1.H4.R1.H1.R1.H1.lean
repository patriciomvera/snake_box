import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 774702704026288152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 8855392013067104190508) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 7969822180245194080270) (lf 15101272273) (lf 15101272273))) (node (node (lf 11342651529) (lf 3441021) (lf 11342651529) (lf 11342651529)) (node (lf 3020251147) (lf 8855211860285916020764) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874094915720) (lf 98964368638004) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449976939) (lf 9076626829067826954262) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122323) (lf 918841537642201128) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 774706005648179230) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 116556554731598) (lf 14295916691) (lf 14295916691)) (node (lf 1108019665060905138) (lf 91270471270436) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31337759301653) (lf 1008918479804039244) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 7822230227550390878248) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 78074720927756) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 30239321546759) (lf 8264961083723387158552) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 819750798014988334) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9003056021156922195982) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 918841536568459288) (lf 5167751181) (lf 5167751181)) (node (lf 95119232770189) (lf 819740902410338332) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 7822338321638029361206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 135250937036836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525703317) (lf 107213927448620) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 98966650126366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007239381) (lf 123159664394326) (lf 134705007239381) (lf 134705007239381)) (node (lf 1103514964915290292) (lf 9003056033251550101540) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307280507029) (lf 1080980471888609364) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992488) (lf 918826688195428392) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 114358605185036) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 8707800052675719594040) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8265105198911463276568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 95665833754670) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 118757188632596) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 878297595318222876) (lf 2080497671) (lf 2080497671)) (node (lf 11142112669538808283150) (lf 1008892084881047580) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707800064226900869260) (lf 954868679756595264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995246) (lf 107764488110136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650343447) (lf 963869282075697204) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 954849988058923038) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 6789077433839769534472) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815065) (lf 8560262118987189125158) (lf 7986815065) (lf 7986815065))) (node (node (lf 1279072875734867980) (lf 1335420) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564843) (lf 123156577386536) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 8707908114877520871436) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 9002902928456405270596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 8855148809891132719132) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143175) (lf 7527136372163099492404) (lf 15638143175) (lf 15638143175)) (node (lf 16040911047) (lf 118757322850326) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435924489) (lf 10469531676) (lf 5435924489) (lf 5435924489)) (node (lf 12282388627) (lf 6420223629252828135454) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 954875276826361932) (lf 6510223439) (lf 6510223439)) (node (lf 1657386792527921232) (lf 135253218738246) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782161559) (lf 918839882200670272) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 6641602578033813061672) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 91268592222216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1966304) (lf 118760544075846) (lf 1966304) (lf 1966304))) (node (node (lf 104464276177038) (lf 6420178589958019465240) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559197) (lf 8264961094718503436332) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 127552879132686) (lf 15101321431) (lf 15101321431)) (node (lf 3506485) (lf 9003056061838852423768) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 8855211858086892765208) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 8855401020266358947884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 9076626824669780443150) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 7895990175650529263644) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 116560312827956) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 8560226081394077073430) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 92369916493864) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 7895990176750040891422) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 15033172046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566565) (lf 118758262374436) (lf 8389566565) (lf 8389566565))) (node (node (lf 48932092846103) (lf 13691805772) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825541145) (lf 7084369471799921393704) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 1146892) (lf 14564384921) (lf 14564384921)) (node (lf 3408145) (lf 135255903092846) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 7896125281440327368728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 82473304375316) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 963853888912908312) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 8265006121918684200988) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 954863184882860086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 118758396592166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626117) (lf 954870335063883822) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 7527136360068471586846) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 15033401440) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 114360350015526) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007061) (lf 14227767363) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845361676440) (lf 918826691282436136) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827019) (lf 134149814779916) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 8560262128882793775160) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 8265105211006091182126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 918823944650850332) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 12885540928) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 129754720993336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 1080962874132160564) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 86869740732446) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1114120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 107764488110136) (lf 7852597305) (lf 7852597305))) (node (node (lf 103364630315148) (lf 6198808653873847435288) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 82472901722126) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 9002983994349209714758) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 6641584557038233780252) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638077637) (lf 8265006135112823734324) (lf 15638077637) (lf 15638077637)) (node (lf 15503777959) (lf 135249997512726) (lf 15503777959) (lf 15503777959))) (node (node (lf 149538950201356) (lf 878301993499017246) (lf 149538950201356) (lf 149538950201356)) (node (lf 1482805) (lf 7822176178857304195102) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 7896161338824648720460) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 130855843250256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488007) (lf 1080969471201927232) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 8855211866882985787432) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 108860778528776) (lf 53332287348821) (lf 53332287348821)) (node (lf 16107962560) (lf 127557308317776) (lf 16107962560) (lf 16107962560))) (node (node (lf 999903581552427150) (lf 711652312329994264) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 9076897090125446414440) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 7822203197156533583896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 131952938975276) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 7969930266636251168782) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 711652308504789016) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 7896017197248293535772) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 1008905280899776564) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 9076897045045469675542) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321931657363) (lf 864785690951942188) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 95668115193886) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 8707691955289546227748) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846089) (lf 117660831105102) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719529) (lf 8855256902879259574312) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272217) (lf 129751768203276) (lf 15101272217) (lf 15101272217)) (node (lf 3522833) (lf 7969885253729721565240) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 1080947480969461784) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940561512599404548) (lf 918829986730311726) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 101165002326036) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 10200834072) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 7822338307344378200092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 1008906380411404342) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1622086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6641530511650192507012) (lf 11678277678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 864777998195752990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 78074452492296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 135251071254566) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667668) (lf 14362632278) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 92367298871336) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 8707691942095406694412) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 8707908139066776682552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 6198817663272125448220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 8560226080294565445652) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 107212853329948) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 116561118134336) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 127556503011396) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301523) (lf 12080144436) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322663) (lf 116558836432926) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338057388088) (lf 127555697705016) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 990895282651824268) (lf 702645109988229144) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 90169483231246) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506477) (lf 8560262142076933308496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (node (lf 828755251310133384) (lf 7822176177757792567324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15637979273) (lf 7822338320538517733428) (lf 15637979273) (lf 15637979273)) (node (lf 7584161833) (lf 107762206408726) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 963877533244899358) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 92369580261406) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 8265105227498765598796) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 129756868477016) (lf 16175145169) (lf 16175145169))) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 783718699374067752) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348761) (lf 130851011411976) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 135253889826896) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 7822338316140471222316) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 108861181181966) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7084360455804573614104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 98967723868206) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8560262105793049591822) (lf 1990891) (lf 1990891))) (node (node (lf 3020005387) (lf 810731500307120152) (lf 3020005387) (lf 3020005387)) (node (lf 11068532865973856059428) (lf 7527091322972686172188) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 12080611380) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 114360215797796) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108525670547) (lf 954870334929666092) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7896017198347805163550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 1080980467123880020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706416615636) (lf 8560181053094384680996) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988168) (lf 639043) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703129) (lf 864783492666884136) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 91268860657676) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 9002902921859335503928) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 8265096191712208519192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758931077) (lf 954858784151945262) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 129752305074196) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707914) (lf 878288799225069596) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433647) (lf 918820094212669468) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1933420) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 918833285130903604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 7896125284738862252062) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 81372987424776) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 7305793449980110340134) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 116559507521576) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 7969885229540465754124) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 8781713129760258621496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 7526983236581629083676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13356277897) (lf 7822239241346715402292) (lf 13356277897) (lf 13356277897)) (node (lf 16577798375) (lf 1228822) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 963856087936163868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 123158187999296) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 118760544075846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 1008913531129298998) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 130851011411976) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585662906428) (lf 114362363281476) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1288081174635470870) (lf 702645113075236888) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 107761669537806) (lf 6510338079) (lf 6510338079)) (node (lf 3506479) (lf 8707908152260916215888) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11342520455) (lf 3219847) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962468488) (lf 92369446043676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143113) (lf 112162266251316) (lf 15638143113) (lf 15638143113)) (node (lf 16175145189) (lf 134150485868566) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 774706002561171486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 131955086458956) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 129757942218856) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551489900678) (lf 954875284275494988) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 6715425583125804515368) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 8560117987306438590472) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 134154915053656) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 963864884029276204) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 130851414065166) (lf 15101321433) (lf 15101321433)) (lf 3473729))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 7822194189957278826520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864796144030826654) (lf 954857687324721196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 8560117990604973473806) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 756688309476966532) (lf 3473789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745468587) (lf 774704906136551452) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766020744) (lf 12080234548) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040960235) (lf 7969885235038023893014) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496389) (lf 954870334661230632) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 14227767374) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 1080976068271767619) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953443865) (lf 8264952085320225423400) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441764505) (lf 7969660049559096819724) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 135255500439656) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9076842997451894620174) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 107212584894488) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 100066027552796) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1359910) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 11543085091) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 7822239229252087496734) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 131955757547606) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705476960436) (lf 101166210285606) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094462601) (lf 116559172304980) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 7822338313941447966760) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 118756651761676) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 8781587028970692018232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 963853891463200792) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 11677581358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154370575) (lf 810737553593761820) (lf 3154370575) (lf 3154370575)) (node (lf 11142328850567594852390) (lf 1080949679992717340) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132620) (lf 963875879145553984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 114361557975096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836387863) (lf 963877534721294388) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 963857187447881758) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 7969669054559328321544) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 8707908129171172032550) (lf 7986815033) (lf 7986815033))) (node (node (lf 10478164998020038557708) (lf 1015875) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1466539) (lf 1080956277868068904) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 9003056020057410568204) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 8560262136579375169606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 711654511353249820) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564253833) (lf 864790089736650804) (lf 14564253833) (lf 14564253833)) (node (lf 16040911015) (lf 127553416003606) (lf 16040911015) (lf 16040911015))) (node (node (lf 149534520999944) (lf 13087506460) (lf 149534520999944) (lf 149534520999944)) (node (lf 16308953267) (lf 6641584558137745408030) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 963882476215320652) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 118761215164496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 105558351306816) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 7527046293573482151976) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 6789149491433807593480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1966272) (lf 127556637229126) (lf 1966272) (lf 1966272))) (node (node (lf 122056462221454) (lf 7526983234382605828120) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685058221) (lf 819749698503360556) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 130851414065166) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 9076843038133824847960) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 774702707113295896) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 7674737325460087685134) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 112163272884259) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 7181295691) (lf 8265105214304626065460) (lf 7181295691) (lf 7181295691)) (node (lf 1071986469458493610) (lf 8560262110191096102934) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801187861) (lf 107213659013160) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 131949717749838) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 127554355527716) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 116553870327875) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 7527091329569755938856) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272277) (lf 107761535320076) (lf 15101272277) (lf 15101272277)) (node (lf 3440913) (lf 135256305746036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 918817895189413912) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 6789077440436839301140) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 963877532842246168) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884109) (lf 864776898684125212) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 116560447045686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 127554489745446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 864777995108745246) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 16107143280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 118758396592166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007049) (lf 14228676692) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 112161460944936) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 135249326424076) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 8707836081472738623544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080947481775046680) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 9002839851673342902292) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 918820090991370268) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 8855392004271011168284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806791) (lf 7896161332227578953792) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 134152767569976) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181778) (lf 98966986260532) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 100617327796375) (lf 10603839518) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 101164197019656) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 108863999754296) (lf 7852466233) (lf 7852466233))) (node (node (lf 120956816359564) (lf 6346382606463792283672) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 7305586271203111387150) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 9003056051943247773766) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 7084306414808068325404) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027366537) (lf 864790092823658548) (lf 14027366537) (lf 14027366537)) (node (lf 9076870068535266164902) (lf 8560027923010472411158) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 149538950201352) (lf 918841536971112478) (lf 149538950201352) (lf 149538950201352)) (node (lf 31339638464533) (lf 7895963155152276619294) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 8855392030659290234956) (lf 7584096337) (lf 7584096337)) (node (lf 16175194321) (lf 134154378182736) (lf 16175194321) (lf 16175194321))) (node (node (lf 118208171532423) (lf 105564056027200) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 774711503206318120) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 114358336749576) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 53332555800657) (lf 91268994875406) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 8264925054926368129048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 11543740460) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 8781587005880947834894) (lf 1990887) (lf 1990887))) (node (node (lf 909820592747806859) (lf 774702703288090648) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59927477723173) (lf 8264952078723155656732) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053954476615417994) (lf 123157382692916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 91270471270436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 7527082316872943042590) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 117661971955796) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 9002839860469435924516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330428896601853558792) (lf 131948912164931) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 819747499480105000) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638552) (lf 134149814779916) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277077) (lf 8560181064089500958776) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 83571205849112) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 7896125293534955274286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 107762072190996) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 10939990040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 7896125283639350624284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 123157516910646) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 1704016) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822122132367603810436) (lf 13087653934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 105563719991326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928128694) (lf 7305739406784581795878) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516139) (lf 11274928168) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 9002839847275296391180) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 8781695115361749106744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027382981) (lf 131953073193006) (lf 14027382981) (lf 14027382981)) (node (lf 7986798663) (lf 9002947938064399990804) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 954852741669879836) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 8855401011470265925660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 8265105220901695832128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 129755526299716) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 13087703092) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 8265105202209998159902) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 118756383326216) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693417238545760312) (lf 129754720993336) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 810742496161595436) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 8707836094666878156880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 7895963154052764991516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143185) (lf 7896125296833490157620) (lf 15638143185) (lf 15638143185)) (node (lf 13282160193960349040680) (lf 114359276273686) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 107212987924510) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 6641602572536254922782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 8855401037858544992332) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 130856380121176) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7895918115861830975622) (lf 112155421147203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 8264925063722461151272) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 134149546344456) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 127557845188696) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 7896125292435443646508) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 114358739402766) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 7822239238048180518958) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8781623034677966864398) (lf 1925315) (lf 1925315))) (node (node (lf 1946263557) (lf 878300893584719896) (lf 1946263557) (lf 1946263557)) (node (lf 11068532857727317475340) (lf 7822239228152575868956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 864791192335286326) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 127554355527716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 963864884029186092) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 8264952079822667284510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530389) (lf 131955623329876) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706416615604) (lf 9002902910864219226148) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560971784) (lf 1597518) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101716973658265) (lf 8265006128515753967656) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 7969741114352389636108) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 9076689898154307928120) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 8855392002071987912728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369674949) (lf 963865983540903982) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 756694358065217564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 112160655638556) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 1949806) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957885309060) (lf 918841538447507508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 8855355976573503766558) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 6789068426640514777096) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913385) (lf 7969885243834116915238) (lf 7986913385) (lf 7986913385))) (node (node (lf 1279055281468375052) (lf 131952335093872) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548467) (lf 8265105207707556298792) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 8560262104693537964044) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 9003074058645175894072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 711654508266242076) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14564335815) (lf 7896026217641687826484) (lf 14564335815) (lf 14564335815)) (node (lf 15638257863) (lf 101165136543766) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739465) (lf 1080971123422527516) (lf 1006739465) (lf 1006739465)) (node (lf 12282405043) (lf 1080949680798302236) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1080969472007602240) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 127556637229126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 12215148598) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 1080950780309930014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 134149546344456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585126035516) (lf 127556503011396) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1288081174635470862) (lf 85772107743256) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389107741) (lf 810742499248603180) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 108861181181966) (lf 6376054863) (lf 6376054863)) (node (lf 3375413) (lf 9003056057440805912656) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 6715389547731715719196) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874766020804) (lf 954862082686828596) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638241449) (lf 135249997512726) (lf 15638241449) (lf 15638241449))) (node (node (lf 945853788350218387) (lf 774711505823563816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740197) (lf 7895981169550786134046) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 13691224140) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 134155988795496) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 963882476215304259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 9002839845076273135624) (lf 6510288921) (lf 6510288921)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 756688308603781144) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 1008900880974069804) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 135249460641806) (lf 15101321425) (lf 15101321425)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 7895981166252251250712) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 8781478919489890746382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 94568469331996) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874766004360) (lf 8265096207105371308084) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906726091) (lf 8560181045397803286550) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 963877533915988008) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 6641611579735509680158) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1008923970718318670) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 8707610890496253411364) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301641) (lf 112163273277516) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 810740300225347624) (lf 4362543145) (lf 4362543145)) (node (lf 15101272279) (lf 8707529812508821061644) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 130857722298476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 105563317338136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9076897040647423164430) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460010125) (lf 7527136358968959959068) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1008906378532208694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 101166210285606) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235077) (lf 11544059948) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 8264961087021922041886) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 14362312790) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 116561319788628) (lf 101715094446217) (lf 101715094446217)) (node (lf 833265998702641304) (lf 7896125290236420390952) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810635) (lf 127552744914956) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 9002947957855609290808) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 7896161322331974303790) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854223) (lf 878300893853155356) (lf 5301854223) (lf 5301854223)) (node (lf 11142328850567594852366) (lf 10469621788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 1080969471202017344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 118759604551736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830433718279) (lf 1008913530995081268) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107859607) (lf 1008893184392675358) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 90169080578056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 8781695105466144456742) (lf 7986683961) (lf 7986683961))) (node (node (lf 103914386137229) (lf 1597564) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222563498) (lf 131952670539816) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305045) (lf 81373390077966) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 8707836089169320017990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 86871887822876) (lf 128105521160359) (lf 128105521160359)) (node (lf 15637995657) (lf 7822284277342989189172) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 130851950936086) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080049508360) (lf 810737553727979550) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16308920467) (lf 7084306415907579953182) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 112158508171340) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 127557308317776) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 954868679756505152) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 7822194198753371848744) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1835200) (lf 134153707094086) (lf 1835200) (lf 1835200))) (node (node (lf 122058542669974) (lf 7822131139562495524888) (lf 122058542669974) (lf 122058542669974)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 134149948997646) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 9003074076237361938520) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 1008900882853265452) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 7969885230639977381902) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 116561319460899) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 7527082315773431414812) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 8855401024664405458996) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 9002983967960930648086) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025317) (lf 8855220868584682405918) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 16107044942) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 134151425392676) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945329673) (lf 116561319460942) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974313) (lf 7822239234749645635624) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493337) (lf 114358605185036) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457297) (lf 7305793459875714990136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 112160387203096) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 864786794288775214) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 7969669061156398088212) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 1008913529116033048) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 105563585773596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 8265105215404137693238) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 1507384) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136348821) (lf 95668451377198) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7822284265248361283614) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 76974940848136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805189939383) (lf 127554489745446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 828746454143238280) (lf 1080981565829988419) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 954855485617061928) (lf 499763) (lf 499763)) (node (lf 122060556353738) (lf 7969822179145682452492) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522845) (lf 9002983986652628320312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 131951596797976) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 117659421818926) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 918841536836894748) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 954848891231698972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 8855392024062220468288) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268718) (lf 114362363281476) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 84023517546404981246148614) (lf 107214464319540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 7896161313535881281566) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 107761266884616) (lf 122610110881943) (lf 122610110881943)) (node (lf 7047159865) (lf 114361557975096) (lf 7047159865) (lf 7047159865))) (node (node (lf 120958896808084) (lf 6641530511643681980440) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7969669057857863204878) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 9076843028238220197958) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 7527028272577902870556) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638143173) (lf 105565196386356) (lf 15638143173) (lf 15638143173)) (node (lf 1908841) (lf 91269531746326) (lf 1908841) (lf 1908841))) (node (node (lf 149538950184968) (lf 107212987547678) (lf 149538950184968) (lf 149538950184968)) (node (lf 64325255864357) (lf 8264898036627138740254) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078771788) (lf 954875279510765644) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175177961) (lf 135253889826896) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 12886237248) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 94569274638376) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 118756383326216) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 6346436649659320827928) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 101164599672846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 95667712540696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 6715425586424339398702) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 9002947934765865107470) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 878296495538143256) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 810733703155580956) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1080962874937835572) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1343524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 918841537910636588) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 810734799580200990) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1008922873085821012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 7305793448880598712356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573011789929414664) (lf 131954482479182) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107875993) (lf 100066832859176) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 90169349013516) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 8707755016679445807160) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 10201186328) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295867589) (lf 918829989817319470) (lf 14295867589) (lf 14295867589)) (node (lf 16443580645) (lf 118757188632596) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 10201096216) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 131953610063926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 1769560) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309074) (lf 864790095440904244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 918821190637289502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 5534689829625983565832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 7674674288259443916838) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 14362894422) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 8855392010868080934952) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 7969876222341210996748) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 9003056044246666379320) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564253893) (lf 11677958190) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 9002983966861419020308) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988618) (lf 954848888547205148) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 963875881695756352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 134153572876356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879251) (lf 963870381587324982) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 8855401012569777553438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 127552476479496) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037532) (lf 130854232637496) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1288063580368977934) (lf 8264843990133075312664) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1163278) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 9002983999846767853648) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 8264898035527627112476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564335753) (lf 8855355988668131672116) (lf 14564335753) (lf 14564335753)) (node (lf 16175145191) (lf 118757322850326) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7084324430306089467934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079633) (lf 117661435084876) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 134154915053656) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900690) (lf 112163272900684) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 783718702461075496) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 129756868477016) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 8265060173910305767468) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 118756785979406) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 7896026214343152943150) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9002983963562884136974) (lf 1925283) (lf 1925283))) (node (node (lf 3020136461) (lf 819744752580083736) (lf 3020136461) (lf 3020136461)) (node (lf 11068532865973856059404) (lf 7896026204447548293148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 129753378816036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657349) (lf 963877534184423468) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 8855247890182446678046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 14228095060) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706416484532) (lf 8560262117887677497380) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 84122774184073) (lf 963886874261880899) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 864783495753891880) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 101164465455116) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 7969930289725995352120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 954846692208443416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295801989) (lf 1008901980485697582) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707908) (lf 774708756574732316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049810447) (lf 954848888547295260) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 918839885421969472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897103) (lf 1998964) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 918821193724297246) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 7969660047360073564168) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913369) (lf 8560181054193896308774) (lf 7986913369) (lf 7986913369))) (node (node (lf 1279072873654419468) (lf 16107044931) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548459) (lf 117659019165736) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 8707836057283482812428) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 9076897063737167347768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 7822131141761518780444) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077639) (lf 819754096549871668) (lf 15638077639) (lf 15638077639)) (node (lf 15638257831) (lf 108861718052886) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940877) (lf 107212853706780) (lf 5435940877) (lf 5435940877)) (node (lf 12148170899) (lf 131951865233436) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 131954281152576) (lf 5436465229) (lf 5436465229)) (node (lf 1657386792662171728) (lf 130855172161606) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615582834823) (lf 12214362166) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 131951999451166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 135249057988616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088509751603462204) (lf 134153572876356) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 105014031999119) (lf 6198817661073102192664) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 98967589650476) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 114358739402766) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 9076843033735778336848) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 963869282075787316) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175145129) (lf 7305739397988488773654) (lf 16175145129) (lf 16175145129))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 8264916051025648255006) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 963886874261880910) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 135255768875116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 963882483530252364) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 7527082322370501181480) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792317210438565912) (lf 9076626821371245559816) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3482023) (lf 129757942218856) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 94566322126892) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 7305739393590442262542) (lf 15101305049) (lf 15101305049)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 8264916047727113371672) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 9002839848374808018958) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 7822203199355556839452) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 954862085371232308) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 9002902903167637831702) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 1008913530189774888) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 7822203200455068467230) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 14362001486) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 101166076067876) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945346057) (lf 13690830915) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 98967321215016) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 82472767504396) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 134156257230956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 918817892102406168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 864786791201767470) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 82473304375316) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 954846689523949592) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304812884133) (lf 7896071240443822080028) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 12214452278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 114360350015526) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136316053) (lf 13087637548) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 131956428636256) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 108862791794726) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280490633) (lf 14228414548) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495894168) (lf 8265060171711282511912) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827027) (lf 129751768203276) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 9076734934150581715000) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 1008889887736987672) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 116559910174766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 7674674278363839266836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301985295) (lf 864776894858919964) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 7896161312436369653788) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 105561438404672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 127555697705016) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47832447000599) (lf 1080962877555081268) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 1080950779504345118) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 91268592222216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 9003056034351061729318) (lf 7852597337) (lf 7852597337))) (node (node (lf 121506572181645) (lf 5829873772398985314328) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 11275305000) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 82472901722126) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 8781623065464292442182) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 6346436651858344083484) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564335813) (lf 7896071253637961613364) (lf 14564335813) (lf 14564335813)) (node (lf 16577781927) (lf 134150485868566) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080049508360) (lf 819744752982736926) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8929043885775664726162) (lf 756691604051656734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 13690847308) (lf 6510223437) (lf 6510223437)) (node (lf 16175194345) (lf 129756331606096) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 963875879145463872) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 8264916056523206393896) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 101164197019656) (lf 1777753) (lf 1777753)) (node (lf 16107962560) (lf 118761215164496) (lf 16107962560) (lf 16107962560))) (node (node (lf 122058542669966) (lf 8264852997332330070040) (lf 122058542669966) (lf 122058542669966)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340830) (lf 135249460641806) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424567) (lf 9076897081329353392216) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 6641611576436974796824) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 123156845821996) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 9076689875064563744782) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 734172511369134104) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7822230220953321111580) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 117659824472116) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 9076843001849941131286) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 783713204902936606) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1015886) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 7305739405685070168100) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846101) (lf 117653516173379) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974297) (lf 8264961092519480180776) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368537) (lf 118756651761676) (lf 14564368537) (lf 14564368537)) (node (lf 3490065) (lf 7674737348549831868472) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 954846689524039704) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565911115702338) (lf 105564793733166) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564517) (lf 1212436) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 107212585271320) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 918820091125661724) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082829) (lf 117659958689846) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152620) (lf 1605700) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136283269) (lf 11677319203) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 7896071241543333707806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259798) (lf 134151559610406) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 972861642219094152) (lf 117660831416406) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 1008898681950814248) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 9076770962947600744504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 10201563160) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 1008901982364893230) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 8560181044298291658772) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 85767142006812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 116558702215196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 954868682440998976) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235950) (lf 118760409858116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 84023517546408279848181766) (lf 12080930868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 954849990743326750) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862694456) (lf 118759604551736) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 120958896808076) (lf 7526974227183351070744) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 9076473702282449567758) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 9076897071433748742214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677795333) (lf 3424633) (lf 1677795333) (lf 1677795333)) (node (lf 128105521160329) (lf 756690504540028956) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564237449) (lf 918833285265195060) (lf 14564237449) (lf 14564237449)) (node (lf 7584161895) (lf 101165136543766) (lf 7584161895) (lf 7584161895))) (node (node (lf 1543675923) (lf 954852741804097566) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 756691607138664478) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 116561923440716) (lf 15101206733) (lf 15101206733)) (node (lf 16175177937) (lf 127557845188696) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 6641611585233067819048) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 127552476479496) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 134154378182736) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 6420223625954293252120) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 918828887218683948) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 107761669537806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 6715425574329711493144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 7822230230848925761582) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 9076734911060837531662) (lf 1892515) (lf 1892515))) (node (node (lf 1946263563) (lf 810737553325326360) (lf 1946263563) (lf 1946263563)) (node (lf 11068316684945203691532) (lf 98966515908636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710789) (lf 131953475846196) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 101166076067876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 954857689941966892) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 7822230222052832739358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 7969885242734605287460) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560988180) (lf 13087244366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703145) (lf 7527136365566029725736) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 7969732107153134878732) (lf 761939) (lf 761939)) (node (lf 3211543) (lf 8781541992974418231352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427527) (lf 7896161310237346398232) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369609413) (lf 112161863598126) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 127553281785876) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 13087473688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 8855355975473992138780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 12214829110) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994217999302828) (lf 1900648) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822230218758660702340) (lf 918833290969448500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 7822338308443889827870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 8707691956389057855526) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684850651272) (lf 15033172035) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1414164371881738282) (lf 954855488301465640) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321693) (lf 9002893890470824935436) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 9076843020541638803512) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 6715326497336932417564) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637995717) (lf 7084369478396991160372) (lf 15637995717) (lf 15637995717)) (node (lf 16040927463) (lf 9076897043945958047764) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988614) (lf 954870333855924252) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 1008892086760243228) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 117660629778496) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 114362497499206) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301511) (lf 963877534855512118) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 117658348077086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 129751499767816) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436585663037500) (lf 135252279214136) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1288081172555022350) (lf 8855139800492854706200) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 101164599672846) (lf 6510338127) (lf 6510338127)) (node (lf 3457327) (lf 9076770976141740277840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10268778631) (lf 3187075) (lf 10268778631) (lf 10268778631)) (node (lf 8560118005452542083208) (lf 756690507627036700) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638077577) (lf 918833288352202804) (lf 15638077577) (lf 15638077577)) (node (lf 15638257833) (lf 127553416003606) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430988) (lf 123158993305676) (lf 131956429430988) (lf 131956429430988)) (node (lf 16443662547) (lf 135254426697816) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 954875276826345539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542185) (lf 95668786282536) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332377) (lf 7969822176946659196936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 7822176175558769311768) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 127552879132686) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 25841275035655) (lf 7084369463003828371480) (lf 25841275035655) (lf 25841275035655)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9076770939857856561166) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 918817891968114712) (lf 5167620109) (lf 5167620109)) (node (lf 11068532865973856010252) (lf 8264961085922410414108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 918834384776822838) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 134151425392676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339658901) (lf 94568939749420) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 810734802667208734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 1008923972597448790) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 8707908128071660404772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 1008922877850550356) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084382990303170461848) (lf 105564391079976) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1558297154291384394) (lf 108861046964236) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3473689) (lf 8560226100085774745656) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 1080959575597367342) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 963856087936253980) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 112163071557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 2015350) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 17044108140563) (lf 954870335466537012) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015777091751) (lf 112160789856286) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 82472499068936) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913337) (lf 8560226090190170095654) (lf 7986913337) (lf 7986913337))) (node (node (lf 1279072875734867988) (lf 16107724912) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564851) (lf 1008898683830009896) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 9002983962463372509196) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027382921) (lf 100067638165556) (lf 14027382921) (lf 14027382921)) (node (lf 16577847527) (lf 114359276273686) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940873) (lf 10940022812) (lf 5435940873) (lf 5435940873)) (node (lf 16308936883) (lf 10469998620) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 12885917760) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138960) (lf 134153707094086) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118207768879239) (lf 13087719478) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 10604216350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 90169080578056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175079617) (lf 135253084520516) (lf 16175079617) (lf 16175079617))) (node (node (lf 122606218043535) (lf 6346391613663047041048) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559213) (lf 7527091331768779194412) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 118756785979406) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 8707908156658962727000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 3154485291) (lf 7895981168451274506268) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476048404616) (lf 1008905279020580916) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1080992019110461608) (lf 7969822184643240591382) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944596496403) (lf 878300894658461736) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 8855211861385427648542) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1080980466318344270) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 135255903092846) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 1008918477656555596) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 810740297138339880) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509781) (lf 78074720927756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 7527046284777389129752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 11543363628) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 7674674275065304383502) (lf 15101305041) (lf 15101305041)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p34165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c40b94daf9b7e36b46d98dae9c4318243644e039c02380c3a38e069c3338643a687491c39386670c874b1c413f567cf8fa30daa3e826e1c81310fe20726dfcdc31b7e1d246dd4dc38e9a1d2c6e14db38e8e36ca7cecf9d1fb63f443a58f9e9f3b45547ea87491f3945563a687471f49454e37a9070a2a30fec80481e5229f03c409b514d825a0c6a8a5c08701a5452604380ce8e6f021c05b47338e66184c39b4f6d9ed63db436a8f68a087410c2d6513b823244ea8a3c1f50cce09028a2c3f92171450e1e082aea283108c2e285c708851f9e43887e6a27f1ca4511513d8846190422185cd0a52073289dc5cd039944e615782b7050a02d289bc3f90d9144d62f18602a267021c05a513189fe1c02897c08701a1099617e8130809b0134132512d83ee0a14011512b87f2105a894c0150c45449e32a8447883a111a892d1250e921d1c7d751259f7a1d347f351238cc21b1a890c2db0789447e39f873d1f5144760218132904307d433186229017202c410511b80260064068511985060b2a88bc515222b2204414c8711051444e32b867ea2230fb4204510f879a102a886c72910df22043a7877b8ef621ba885c3cf0ead10c620d8430901721dc40551099d2a3adc1248ea283ff07ac0ff51078836189c21846f78dee16b2882c283011a033a881c0f1026502f624485b3094502e605c800901791b3e1ff86cea1eb43d42f851018b9610d425f50ff87e605040ec50fd87ea03240ed50e187da438287dc3d90d361d6a87cc3cf0b6a175487bc5f321eb1034255c84d109e1fea252c4a50b3212aa879c5dd0286075c3c2c54910621eca09dc5f10a2206fa09ac135001604ea3b8c01900261794068476f8f0a00143b8876ea1e31a1c24950ef811612bc05b445180ce11423cec84908b721c43ce4451884a1564332845084cb3dcc7a887451f0501360268f4f0e863dea026c74d0e823d5a025c1f5068a099411f4047809a3ac40248e5901c23acc0258047084a3a8c334845aa1db14942c950eb8cba08fa874c6350cfd439e17183c4a1cb0b6c1ab50e3808604da870c3cf08193f5e7eb8f9d1f3e1d047d34fd79fae3f443a28fdc9faf1d343a18fd69c4743847118e1f0e9a3822870d0e11c321d0c70050e18e8a1d04701445b88ba114475b845b0ab23ad43a08ebea1bf108c0f980450045437627e85aca1b718f425b8442a1b30a0c15647bd90f21ef2430c36313e11f0607983c48eef1ddc3e0483590c220d284ec08f01a11ebe84e87aea1af198433482cca1ab081c01147818f7217cc3c08850a17f42fc3d750d3858e0f12868c77d0f69433e34186c6a19b199c11f50cb83ea0902864c0f702e1431e0788170a18b13bc30150c38b924002860c3e7082142fe4448844a17b04ac08c8022824b04540928022a177186438d50b985060b42208c5cd082142de2e5852ca16b1994859c42508a142c684f85f2a15f10943348450a15b07d43348240a1431aa485050ab8b8e13bc25f481b9112206a3c9c8610f2542a637a8718a14f171c25f50a5a12e15f23f1c7810fc5200e43c8802a14719a411f482d911220b2850c4f10981207e3d288468efb1df440f47cb90fe1f2a84fd01d108d4276444887a90631dec418509b8b9e201e1f081ce8f7f201c42187bea1330f7c82e5097900621e441950038b9e400a84ac7df10e21e9a849c15b03694246401887910b5423e3388f7ea11b1c341ea8758a11741e434186aea1131f7c4388880a10f197c363508585060b32841c6070e61420684087470e923b12840cec70e963bba83fcecb1dea1d3477d507d83fa3a5a83dc6130c321b1a83cc6070c121b1a83bc2d705e941d63d58884a0e70254346905ca0e3197c398506f80e23522433c77d10cd40c61eb9030a0db4074828506b87be105a828c3d320a141a61ce8416a0cf0e64803506586be418e1e182d4a0c302b40e7505f83ee07e41e2505d85060aca82dc73f0e7a3b1282cc48f0b59415e33886dea0ab1cf439d8eeea0a7017c06850518b861c343ac504f8e823ad2826c77d0f1a03a2825c7f50f4b21fc3d2478f8ef210223bfc77f0f1d41261d18eaca08f08141f182aca08b03340f3504381f20792820c7f50fbb21fc3ee503f884e10a42d6503d85b20bda81dc56b09f6145a81cc4fb0a9140de80f86e0a06b03f4381852ea0671a5414e50318b861a543ad500b85b621f614183e30789218e2e181be8f070dec38684090eae1de680e87f48b2b0f6434a86dd10c621943c18779103621f43ad8595201540be1f2902d823e0732815c1cf03960f9409b502985b20cca813c3950369214e2e187588f87049c0db46cf82b20792366c8770f85035e36686110d9d035606a801101ad1ff63c087fc8edb1db442986048faf21a43eb47d591121f52812c0f10045408e27e852ea0431b743ad901f90ca407643f887ca037015c068501987de405e206901583b6404e3f9901191121eba3dbc84f0f6d403e04a82b2a01b0eec1ab500b8b321352804c397200f0f7420b500587c60aba801c0b120030f9c0e74fff87da3ff61e6840d013a1fec0e087ab8efe1eaa7fdc09d03823fe60748ff78f4a21fc3c44ff589be3fce2eb85f2882304840e6440f88220eac2074ff18b6e0f340df4fef8bb20fbc0ec4fed810206da2fbc48d097917d62fb85950be93fae1b683eb081d) (ReplayFast.packedGroup 6 0xd1411f52458082190c18a8216a487155c85952418c8a011422150f1811643c291fc7f5081548f615083c4a477129c40a8838a47309ac31c92378616085a91ac631086148ce246868aa4630b6c1ac522f8cd208f290dc305243548b602d8082a45714842a54201805e0bac10052298c86085a913c2db07fa0d62912c5a10abd488e1f1905ca443055407d521f8c72085290ec5a70c05486e152821083ff18c40ff87bf8f7e10ca90cc23f047a085c8058214a42f191410b521587be105c909c3c1056548463228214a41f01640d18082a41b00dc108520b8f7a0802263c11f07ca173c0e644c18982169426352098d521bca903c02302c6033a902c5070dfa03ea28dc5230a35480e1c98416a40317c43f68846a3ff0b6c18b51fd8cce08f28fdc28b0c4547e62948442a3ef184435651f58b8a1c8c2d3852ca3e741e488951f18cae18cc371867ea3df173c8b451ed8c6619fa8f5c33b02ed47a641b87a2a3cf198485951e58b8a14b28f1c5c70979478637a91c0a3bf18b421951a787720d7a8b4c3e10399449e1fd81e0a23f0b8407d47938f263c1a840c5cf039541fe2e590658a5a16ac25f50618b52180a822c5e303c53c3e78c8f170e9a3c3a819c48f01253fee1fe90648c9b1f14313802f10b6200c21944478c9a111a3e2c6270ce5089689387c504492226380862290ff41ec8e0487787fe3f6a438c657219d21a62e481ca8f273c2c1268f00800b1e4c002414d8306053209dc5b70275215e81f91a6909f0f5c7fd42238ca2088a426c3d922d121061ec9032907f420483f480f80aa203a1aec41d06b909960798264907b1cec88f40bd89b202f2101c5cf20c107ae0f58202840307ac100442f883610ba113c1ed044d1ffe20090448fd31ffc3f447b98ffe1ee23d6c7ff0f591e463ff87908fdf213c3f74817909e21323f8c84f102d1e8642787a08eeb1fc43ba481590d220523e3c8690f8d1e36434878c8fbf21c43ef47ed90fe1fb23b9c87f0ee5204e43f8812906f222441b47e591121f923b5c8770ed5181642b86048b3f21042cf483b9076167a41cc83d0b3d20de41b859e8fdf20fc2cf47ed9072167a1dbc7ef076d1dce3f683b6800b1dcc002476b8ed600123bac7750009462e31d918aa3bb186435751db8b9244d28c1c57f2305089602a8224848307d4120516183e64582893c055224d43c621390f0a1fb177c87e506b87f241aa86dc42321b508f60fa823c847707d411d4493884e124a10cc1f30431085e0f98216842707cc109421583e6085211cc1f50471110e211844285cf07e4173450988521422108c1f30421214e1ed8852a19b0194866404b80ca012a856c069215947661e183c106ad475e27e855aa3ab054401151d384c6428a15bc30307890ac615883bd056d474602e90b2a393167c1db91c9107d11260178448a39f04c400c80b2a39b1a0c35651cb810600e423d500b87fa402a8e4c84f0fdd464e02d82632325471e42c91b6a38b123c26151c386720f128e0c65f0e5d46fe041800901a543360fa8353219946f60fa83470cce08ea35bc5cf0d6d464e0fa9192a37714548dcc847104f21fc41351b78daa19ca224c41b0c4e11228dad04b080d469e37b85ad01f21422857c069215d457607a85ac8a4f149c8ae4433883610ca111c1ed234e0afc11151b38c7642a2851c1f5068a428a8d8c08b0b5946be03190b2a327199c8c945558cce1cba2a7c5550a9d146e28d85aca35b018c89740d9803203623f5c8890fd60eda8d5c3e3063d46a60588132a34f19442688446a34b1bd439851a383ea428a875c1f521d514d601a80828a6314c42d18534a3430f7c156519f8b9a072a8cec6590cfd466e1e182caa3330ef4165479587ee0d541dd8416829b00bc28780ef0866053440088770f29465e18382fd07890aae15586aea32b0cec1e2480f883a0cb41ae82250f8b1f1440744b3897212cc2d6454f8a9e16b243cc16103690d361a683510789215643c88550c0908fe0fa823ea3270d1c11f45638ac61ab28c8c7a50f61463e14583c490871bd4397422583da1954112404b8cba012a111c80f0f8a088a406c80310191f1642187c4a31b16a425e454d8c321b422a5c54d0a9616b28c5c6af0ac7186438c45618ac2169c2b1465389fa157a224c50f08650d76329854308910d6e1ad83bf06b946260198736864307b419051878016001c0b85185800e05ca190c64f00a20892105c20b025e0c7619083bb0639460e2e291818bc2180a851c069214545fe0ad85e50abd45f609085cd0a5d45ee2778722a2f30f3c1e483cb17b505e60198083002202da0bac179002605d274dd17922f63a6c1288ec6a2f7095412b8e96a2f335546a582531a8945de0f9803d042145d61f785d921e945ce1be836506ee287a8b8c389070a28628b7d16f1c6a3b140c08e60a2df45bc71881891c4d45be0c781831cb545b607881308e4717142c586028e3b1c8c305871c8d6f0064053902a8d671adc30486b2a2d713bc2e384c6a2d316fc05090fb0d360a748b3c8830f9f21a43e751658e1a1c446675163839603c481547d38ffe1f4a8b0c6450431457e1a9834904e5457628e85ac8b2b138c2ca515b810e02ca8acc6f50e35455e37a86410e3545561dc8fdb8bc6079a70cc343067a0f12120c3ff08020902701c3fd06a936fe70c8e029b67)) (q (ReplayFast.packedGroup 6 0x1b1431148578b56215a9a1c5d726851ade00486b6a65b0f54996422f80ea08ba99ac4fd26694ac62ee937085330dfc14c529587a64a52943c3e3256107fe01881fea3d703dc8f5524387ae4db2360c3db0d8148d60189234a3bf00bc8ef46618cc2490a92cc05924b149362e69286a43718e49265125807a486a1aec05306b93eb61fd8fda8e87449439d87430e823eb29e4c3e1082147e632091f8a4230114908525784da495a8b0c04522c14f1e1fd934ea78b16cc27285f2a5ff4bfc14b536d8b824db29e1c5b707a615ec2f8881f26c94f060e681cf010e42f29dfc12b03a14ab61ed85c30f4a40740df92ad10a54ef62dd810707b606fa9ddc2291c054ee61e58406a76f16f499944b18b8212c2967c3e7259d4ed602b82cea76708b43629084a76317542db85f0a75f0e1c20747858f0a07629d6c3c107720aba9d5c36b081d02160ed925b01d5009e1f28410800b02140138004a75317740a181d8a4cb0ff493253a782b20ffc1aa53a587860eec10282aea54b0b34168808725494e8e1e7928c8d83170c0e044b78a723732258c09f03810cde25884b70b590cd619b83b106691a0634086c0848309040f251f9808647e29d0c05901e206740bb539f9a6637dc1278deaa73b37a46f582471a65158e31d8562a737200c8835399807e12129cbc39d04e1088e02a8222a72b01848975129802e44a2100c631040142c6858875aa71f00f49c753858c664e129c9c16103614e460ce8082a71f18fc1548214a71b00cc041537d8a524df29c5c03d055d4e262e183db0eb548be809840a821f01a49174005800a043a9c3c09f16c54e16376867ea65b042499653838cba19fa85dd0bb0d5d4e0633186c6a6ff1b9432f90cea6fb0c5409c537b8d0620829bcc423084a120247dc20d055922ee47d809d11754dde32d847c875f17641d74431893e10c29bac3ef08154dce22c845704e9244e04f8912a6e3050c0eb536f8cd201a4924536d81460702352c69f0d4a188a9b5c429084a15729b4c6870b594d9e2e6808f0b594d962db9294a6c713c421c848482d705940b58022a6c313f42c0852ca6bf0a24168535d8846109c25e535b80e203b29acc3ff0bca05b40f253578baa335a38fc6130c0e1c7a9aac48508fa196c85953538b6e4cca9a8c3ff02b207829a7c5e502b607929a6c3ff02d207829a5c5b72666207c2f8534989c2175c9a3c5b726664d1640f85f2a687031427081db217e17d29a0c5f501d24cfe3c88850a67b19d499dc44b08f54ce605681d0a66f16ac2d4855e875f076c14fd0bf0be10a6e14f83af05354cd62c19322a6670f5c04e81c0a6631764599532f84520b3a996c5bb0e261d7488a932a8d0b1a14249532b89f615b428b42d3823e0c72117c395045e09c2167c2d307820b3a994c121233d4c161f29304a1f716cc95190faa64f13ec41b532584520d6a991c1210a594c868ec82cca63f057c0da531d8c72086298dc5c9205d0a6638683d90d2a1d5c44088830fbe1f3c14c53198bc2161c30147838d361e0a3edc7e50fb54c5e333823aa62b16d4846531384fe2132988c111261f141407d530d87f241a2985c06104710b1613f80c905894c2638584fb25e74bcc44047e38fc61d4a983c7df05e90be61e881fd06fe0be2982c11f03914ab607e92aca6070fe483353018b7e1d6a3dbc7b705891f361e882d906ca07f417987cd053d1f6631f82128f6f1edc3ec5089a1120bd214cc1fd05324bfe1da82f4a5fb08a416652fb8b6215d42f652f984fe0a7297bc5bf21f51f363ef87cca5eb122425347e38fc621d2979c8290a2d4bc61198e02a5df1a9c3508622a4070fdc901486d90da1d42976c88725114bae38692cca5d30e4420b4873902e21ca973c205062d4b9616d831aa5c716a426152e18ce23d4296fc7ef11094b763c78758a5b708bc1aa52d98e264aea96bc7790eb54b5629792d38b56130a968d27509414b3e2e490c3039a00ec052811100454b3616c92bb87aa4aea3f3c7e70f654b2e2e481cca593140407d52c7848e3cb2415c82b0fc60be2962c7ad10554b0e3fe8874a58340743ac52bf855a4af631f8216a5770bdc3ef88810eb14ae633886e0a56f0e7403a81b4a56b40dc3aa52b387b6170c346875aa563081418c52af89fa1572956c70306354aae10e8330a553122426a52a7a0c2130a952c061004549ae305926aa547221440b85eca54316ec846529f861e1c7294ec067218d4a6e2f186cea53315bc2fa5297812a1a341595295820a06fa949d01d21194a463448492a51f0c7c1e182aea287450c20b41c3812a070a946c5bb0e161d62945c59d094d4a263858852a50f04b40e64adb8d362b6a942c8290a294a0e1fc82d0a50317248b4527f828e0cca93ec5a70a5549ee08581c2a4f3197411d5277902a1ea293ac7f1110949ce3218212a4e3124c2d6526f91062054253526d8c761c6c935c6190d5949a61fb90078716401a292c5250e39499e0208210a4cb08a416552638efa134a930c6390425497e2e48806a4bb17240e7525b8f1a1ed292cc19d1b65495e31c9255806e085242bc5a30a3e215a0e3c03b0272071c2d6502580be409228cc837104a1462929c0f305cd036602f80d902f5477e28991dea4a30f8420b5239808248e2927c5e503cd49361308216a4971be417352498c8a011490c524780ca) (ReplayFast.packedGroup 6 0x20c9c68035039144361f194ff061648f40e441df87c6077c88681e112b25084156510d83be24aca7f83970716241c1f1839906c234a4a41905f078a44340059480a21b0a141f1912d02d603c418f87031d4635247178e95048e27e45c78a75177606348868852a9070f8c041938d00160ab4a40c1770bca52020efc92b29fe0e5c1c5890707c6083418583c5225a077c07d85a703c9077e49583e329fe0e5c1cc820d0106452c1e282a103be50bc3b086eb057f3a8c6ea82bf1d75452e5b9906f1425077e0ef892b07c6520a495d4ff07160f8c1cc83c305ba0bec156892b12b3452c0f0492b82ee1794a43490792562564a1889069a670e246994257843608ec98b82392616197403282572929541e3948f56a92b2e3ca578dc9292a0ca46fd4257a846095aa82c719063134ce0388d6684af34cca4a82571bed540e02c8170aa030f0c15654ffa9ba0f8c20b8cd8a9fb020413854fb8e320c7aa79d4f1241e0164004800b29e605da9f0c5cd27c14bb6333806104793aae1ed88630f5a4bb2749c0572295351e8c38059010535163608ff701c5092e6a2825104963a4a6a2cd47048a35126aaceab049a092c6aa4eab9d56095c6a354f99de23bcc36a8eee8e6b196439a94f78c1619faa7ac301078953ce2f2941ea9e307848dfc057237d53be3d586c09ac708741b88d62a9db01640bb529787b64a5a435c03305591e463c8886aa9d7002c0bb54e9846a0b32a73c3fb082d539602d91fca8a3016c11f46c5a7961b0c3629450a9c708e4985806503c153861fc9008a9bf00d418e54dd880a1d9296dc16925b5536e2888758a9b3461c907487d880221f29e5c6a72795535e05582aca07315b481c54d5827a07a2a69c0b1298150262e69408a9a316fc24e875aa99f4c5c856823900ca1582a66c3fd05060f8c102838d04520abc84286e304e5532e1f5836d081553260a08e58a5ab172c96a4c4f989e32c2a63c3cf0eb153163f9840ea987056c0d847398cbe1ce2a60c205056152fe2719413018a4132195c0c3065552f6a3a84b0a977464425854b9813a3622a5bc6711d6d52d627180e8a9671aa415754b1879a12c2627cbbf043a313aa57cb7301862bb2a56c3ef282552ae0af844d0ac152a62d185ab0989529e0fd831c90bb217456854a5870a103aa51c1f928a540b61f18401260a40b405280ab0b421ffca4c8022a9431d6c83a86c0a5c716849715297a03a1e941f185c3255a1b043ad83c3252d527e14383c4865740443ea832b0fd547560ab91d4a8770f3ca1d840ca89702c4a25549d81fa01b40d650178bba405a826d04d0f6945f6074877f0fa121769ef8c068d3b1a343ab43b58b0613f48be433190ba1a7215dc3b505760cc2a4dc3f503b5526616e887ca92f170c1ed9491037d5176066945ca4eb4bdc93a9402a67304a499c54959bda4c2c791549381860fd49fc5491a0ea214aa47c7cf0f5152362789208a91708348995489886a4d82a43c1e7010e507aa42c4f12201520e1e2948183ce0234a0f547f8e320c6aa3ec1170252008aa3dc71906394f3e33e93cea8f3027c40a9400a8ef132c7595475a0961032a39c5cb282951c6809840ca8df0fbc1c3922f2751501633e9404a8db10d4260514d87ca4532a01c5bf0d36500a325c64b0a261932a35c3ed07de2c2aa34c16b03c9519e247941ea6f3020c9bc5465828e065a8d4c03b2351518e04a86c0a3f70f0c1de91faa8c3138c0754a41948205244f3545f87860ef418c545d8196008aa2dc1e5208605daa2cca21195a050c592545785be1c02a2ac5bf0b862ad2a29c2dd004551461f1887d20be0b7c311544f8b9610d49f1852a8f6f43f41fa87b686570b0419581d4a76b016c9da544d87b2170c9ef90750eb5512e2e781d0a49b173c1f2924d040607343ff86b72893045c0115447a3a2001c01c90b309055116166943905a13a9e7728e9904923a9a6e9cdd31ba209246f05443839a50dc0e751fba0be47ec1e25441994a0314592543f807a456aa1ecca5018e307aa1dc7f5203a4e8aa1cc061047d50de01d80b6a86b073c0e6803b0e6d50ce825840ea8630874751542f9b123acc06e8dd4a85b44148a49046a85703846c4542985be0f12444c1f3061a083c44453d7a7ae0c7aa13c3c520be0a1c311540f87c6503aa12cdd52847508c61e80c51615508e06180c71689508614280d2a83f07940f3805f01a5507601f8442a83700640bb54199a92505c75151d1890a474423d541780b608e2161c3b50585505621a84bca82703142ef81daa82310d42c78530a81f0abca06c2fb0789502e34a8eb8a81304b40e85407818e137407553c18b9a4f02a02c229010209e2a01c0a12803137497a53d58d364f529ffc0a101d148ce1439232a7fb1ff420553fb90a603f43818530a647163c99153f98bba076a9fbc3ef03b54fd63d284b0a7e70f9c05882b2909b0f3c97b884d110e0ecc3fe840ca7e30ffc1e253ef840a4e9418b53ed87ca49329f5c14927d317740ec53e787c608149d2831ea7cb1a4c274903726014f8e2d584bca7c30f8c09680b103a14c063499300a7bf170c99953dd850640129edd0310b8641d499953d98706103a9ebc3c305694f56050829c8fe31fc43e853d3812a038a9e8c3e503994f3e04093cd840a09ea9e5c3e3041e4dc614182aea6b702849ad536d8d86))) (q (q (ReplayFast.packedGroup 6 0x7d416654f1862e549410a54e380ae44baa35c2c71c0550f627e85810b9610d4295504d818a138c8268ad6a1bb18443574c4f8ede0b3a5f0c16902c6008a56bc3f32825288616882cb0cc608fa149cad705260e2c3b24a138b964372325c00701a50cae004808285270a4c1ee876485271d9414981df15ae0e641cb832b07f6192c2d0892b047228840368a1294430a4c1958ad707320e5c510464b9b12073c510864b013a27540388a7494430feca798d488657077c1958c0f014233dc84d943c85270254a3582930eca16841fd94869427284c5e0429385261d9242ed38d006600440594293812a51aca938ad705264fb49e8830f07f63af4a4385e50e66164c75f873d1d69192e503807116cd0a4e04a946b2a4e2b5c1cb83fb29c6352414982d7944201c45c7429383be2b5c04a946b2a4e0e5c1fd94e31a9231445f0827f0ec21b4c05c94ff189e0bf417f82fb1c5e3af474a82930dca1bb425d8ebb1d6e3abc12a864a8527077c56b82fb1d2a0b5c75c94870bca0a4c39987eb1d7e1e8c394885d1a3d313e0ef83c5011202cc003803b007a08e418f8ea30e06313aa71d4f100b24e325f0c3fb17c22d9ca719430a8d7077c1958cd928d6303a195c1df15ae0e641cb8c51181e292413f8d2907b20cac5ac54d5817e535299cc5cf07ca4ce2627cc4f043a524453a55298dea420c38c552795ae0e643b2527f8e5249faa7bc3cb0819065607e8194a9cf1ecca12c45b032d1ade9f683e50b9e131c10186b72849512680e8788a84b51249e84ad7a84a2b5c3b2497f92fe26040114ad795ae0f94a73546ba8d60f2c20687f318a209fca7b542581aa5092a92c3170c860c6a96dc3ff25b54fc616d93f08f6f09fc3db552389ba4ffa362c5dd0ada1b12a90c3d9251953be139827b00b6432aa30c07117810cae061946106562f043c3807101c552be92d80e2a94f00d4099548fa91e0a7256bcad915ae1d92658c05f02e12b5e62883dd29de077ca908c0d15ae0f5c13f94af05ae529c6588c0d04fe0fc43f554a787ae1e8c3e481bb294e0a5aa57c3d706320c6c0fd80fd295d548662883dd29de0f6ca64809d04fe4f7c3d187a90f9e0a5c0fd831905ae0b6ca7f87eaaa3f0e24a8ec0710335546e32e90caa95f52bc0dd54a781fa529aa8cc0570105545e82593aeaa2b1de420655138ef2214aa88c3fb03cd543e2e584bc99630b6c658550d820e3aaaa85c389033154262f2816d03d153fe1f88cb28f6f1afc3db54f796b20cae1958cb28a931ca427d856b029215223b7c6670e6101ce3b78072a9df1c0ca648ad91a525246a4893dea993077c60754afa91e0a5aa50c3fb20cd52561298f2c91131eb44445481813a3512976d2ed06b151861fa8b5895af303404e8ad6a87b2b6404e8c0ea85b16842964d559aaa352c752824f1d8d508e09e8196a8330db475652c789ba452e06380e89fef00ec89c4f0b8e5213ec3c2c5dd0f0909de33682769bcf3fdc0764d6f8b7a379a6afcd5f1e164b1c6b74d5f9abe093c12a8f00a29319d4379510d87e60212882c5bd079a379e08381be9bb3015c02d82ca9ac305749784a139a9252040388a128cd70f8c17d866a9abf357c1248d609ba3041c995420d87c60834a6b4d5d8c2a186c363486b87c608344354c1f8cb253dc39841ff813e06f20efd4dd03be07fc1fc8cd8977716a4052809296e70f6c25848fb97761eca0ffd4dd03fe336212bc3db10c507fe0ff841303bd07fe3b081df07ee2dcc1fd83c1077e0f8c14782570486081494382af062e1aa431d91f90dda09ec02d88fb2196184ca1187191ba2376428581fe84af077c1fb8b7307f6505c12b4b7383be0f041f1876116e6081415786ed04e52dce0ef83f719662f04a188c5091f7015ca1646c589f61e120efd4dd03be336211bc0c528c1077e5b983970732307c0ef82830d8a08dc47d8d5d17811b160ef8b7307160e5c60f8283047e511400b86c50ec135766a48071149123ee1f1938d11f6020a60fcb7303be42143b082830dca503a5b9d06b03bd279e16d835483bf5374a7f81df19b2086c1cc83970716505c11c930b00ca538c5b994191baa52bc061807113cd2eee22d819883bf077c3b24b2587b6170ca504907812a53ba374c6e908f92226443875c8cd70a8c1e241dfa9fe0e2c1cb839903be19ac4448c1f1776015c6ea94af018650c4592488980b2017c444466b87c60e2c1cb8399120e357433582ad056244146f38c1f983e284ca648b0a9bcf0afc6ea91f1221252ba335d149271a19ac5b9cb73183e284c5858071028234fa6aec399072e0e2c483820d0106452c5ddd48113f22e3ca648aec920f461c0b880830032033c444d14b0cd75204a578dd483bf53fc1c583970732077c49585e50ec21ccc886888905f619aa444c05900be22245b98c1f1426312403887291ab922264449431287a4e72444cb8f17762ebc39480c71bcd19ae49583e3078a527c1c585e50e66169c1cb890707322224150866b221b53c48a5910d290350c48378a20a21b27e45c78bbb0e52051c734466b80be019ca1786f10dd619aa495c1e500be079a0efd4ff072e0e2c48383e3073224ac0ef910d2906417c1e2912d022e07244ac9483120e5202a41c3e3025202ac0e45481850a0f8ca1093ed225a05ac08b85931d46352474a8e2f1d6a091c0c689f8a843) (ReplayFast.packedGroup 6 0x58a62da85b70b622b32b13ceef1d520934762562583ea09c2947c3e3251d507631e941cac4700d418f4d7f86c2102a541c3cd07960f3c5414d2d87720c5a06dcd7f1a5a036c6c64a378af628da06dc0db1aa134b606e80df1a59588685f81d89aff37746bf80e11a6154f66ea953d1d650a7e2ec829f03b1587e050809d14b150361f79014946f15bc2ba8a36860b0c14a06561d93e60dbc4fa542b9d6650ac6a44ccb8ade15d4665561ba0225312b0cc2dd022603eab0bc15b0b121572b0ac05f00c2279ab09c2451d2958462da85b31979514e82f94530789583e3bc840eac1b176441b560b8c26181c38c550583e607e4a8249e58af615d44f25515879e5454a6355058c42183ca825609a7460f3c3c756079b460a5478456058bb20fbcb01c5f3217e076ab00c3f5075d57fe2da85b30b6233b2afecd671ada062c720552586361bd4a3fd52528fd57ee40b85f49acf3d3c6b3818d1c79506e008941aabf3004c00381388fb71f6c17b47d9a4221f648bb84c09c43444c32b8e20aaa71c44aa955f78ae6050ca7393a8ab7f1c0cadf5459a2ee499c0e448fb828623ea520ca4128b1574e1e79018ab4b574cad28c90aba71c34ae953358b9a4cd2afac5cd039d578e1c8839705cd1b7e36f95e30c4557ce02f8172abcb14ec6f8552da2c2086431f84bc996357946584a41aa5a2902a6bc20729ad57c6055811d039157861a795e08657015c19580d0abdf0a0ca2255ed9b12352406d8dd48c97002432555eb8012001c06855e9aa9e53b2af3c0370105579600c8013019d578e894801d019d578607b92ab8dfa0b9a199c3f3066549ee1e9927a9b8750046e19588a4f716f493d42c3843a0dcc16192aaabbf08e4a0b8065035957362e7811d2b9957763e58840a8d31794a34544b87ce512a197c141065d576e0c9952b03a9576633893e4a77f17341f380ab277d575e04f8de7096102160618084ab270414ac955d5a4e61f648bb916124ce54eaae9c70b190957460fe8e94ab831a54ae055cf87920bda140c28101320a72ae6c0ad0395572e1e7875aab9300fc39b55c7a34a1bd4aac54678b52519aae2c1092655562e303958aab870fcc65955c18e1a1d5a9f9c6a927e51d761ea875c8a9b184c2a647a18f420bdaadfc0fd05ed56f63ee82f6ab77002400c8136ab7341e48e655b786f250cc94a55a1840e5682a5dd4bb282556d62c78fecaaf30f4cabc506da0da1fd4ad9c37b081d56c610482b0ab5f172c21a84c4aacb0f4cab284b08d070ab4341863f0d59554e1e995532ac11b7e00d8015019d19be33786deab5b1ca42b5874eab57006400980d2ab5342dc8ab852eab4f182438d55a58e223452a32c57328c91be637c871aa12b425494a555d87b65572ad1c03b0261568605782ac8dff1bfc28282e6ab3f0b8c1ab42f585b20bd2acec2292b370ff484255998a0e1c02acbc2e50789565600c800b01694ba600c80b4829f1c4c2dd81092575052e1fb92e88007053c001814aa97b0f34a5e559382122b22ac8c3d52601563eab09075254156360f981f504e5562e30486d0ab13122426e84d4aaa7042caa95587806602d2834c3fb20d156161708358aaa3170caa8427780da07ec13b5583877a4e52387c0c525611c1e1fc92e88c0b1c1c3878604ab0319f421a858f090955fe35f84d4aa130ffca84557d8dea1c7c398557baaf64992197c3f30fca404419781d5043602fc165557b87864eeaa12d4250f4d55e683687f52aef0dec20551cf8076473a431c3db10c51f860ac87948f431e843f055759d723af485dc63b21754bb69a8815925da4e9aab9c2ad2ad718fcab5434b86960b2aa3cd479110555c6141905d055e55be01e956d8c72085aab5c037042d55a631a867f0c261c6aab3c4f1086a1a3426047af8f5e4232a36c4f128d955963d6888720a15546aa8905090c71e9480e886305de214aab1c65d287155861e985bd021606fa96cc5c302164b62839c3db0b861e9480e9072aabf00d4098555d96e641d498053eb87e64faaaadc70d29215566303871aa0e71b04839875a8fcf011490b43338292177419987e703b1555e31a871aaaab09f43f55553a12a0bdaaa8c8850f564a52aa7c00b0026020aaa6c5c3257522262e183db11121b02aa5c2b3055e552601e9228aa8f117c2ae55458852108c2955543807a00ec18b5541996654fe3948d20aa7b037c6a454eba8c253ac05b53818d064e02a6cc3cb05395326897806300ae11fa9cac2d1272a0b32a30c011000e02da16bc01d001e02ca149c441025e42da0efc76529b20a4c16b83dd07320e5c0ef8a49283251846a45419880250620efd4c929b20e5c1cc81df178229240388d4910ba362404e8ad8aa77172c26285ab0a655366a9d8764a88300e42605419a842033402c81e085af1d9493482d70ec92a7e82593b885af50641cb839907ba077c60794d905ae352454f942100ae51046ea4a9f85ae352454f885d297153661cc839716b22f04524814100e23964a6c8d48aa6f184c33f5419996654dca9d8cd928322922a9dc2932a730f7489555378eca419c14983f90ec954d62258482aa670a240539032aa630fac203429185221d5a886c5df018a138c886552f859a0b3c144901aaa5b051c0a08b52aa57116c3d955278b0213f443ac435216d1fa63f48874a9ff019416754f383ee)) (q (ReplayFast.packedGroup 6 0x95c4bc87a50f5a211c44385f510a6159c38195449c9b108c2148e4d110a205c2fa85670aea14b44bc4e4d87b6108c2148853251a1c0c299897892ff3b544a2c5fb0bfe40fa456c8ad0b86183430f8423128a077cac7908d0e36267c44285310f5603f412b48ad9112183430f897f128a077c386871b115a563c2c7899e915b06e4010800f084622b408281311c993b562118ecc9303185430f872e92ff108c3008ecc92eb13bcb74488992ea25fc44489811daa267c2fec5fd0bf240fa76ac88912fe162c4dc49818c1a187c285871908461c2c76a497f9112159c2e1897f09b25bbc423936b0b1216044c6950d114525fe44485c31302211c4bf96ec9303135c21187a50d82025480e93890d1a13044c4497591125b9c26b939926ba26042e196ed108e40749c484230f4a1b0404a868d098213844ba56ed8ace17c49b585d70b0226329aec88909ae162cb7489789303267c4c085cb26b94e66b7396e5108e25fe4bf88890ace170ca8693990b1222b42f885d711454e6644485670b8626e49b5d6ed0be125fe44484d70b225ba4a8688a091132224b59897f0c3e36de306871908461c2c7ae93991ef125fe00781b9003a135cb7480b5084625e404f96e71b15222626b842326d606e43068021002e003c30f801d2de6267c444897f2dce251405a809f03be1c3438d8db6ade7563c4a256e98b8e4d724a2c1df1289127624e8ed2a6d7135c211936b2dd2211c3d2901d27f65bbc36088532712025434684c10e1625e29b5c5d30bb25bb49b584252ca205b447c56ed8bae17544c856e98b8617c4b7685752dd15bc62ba89aaaddf0f6c3d2901d29a21b02b76c4d711125bae27084e712e94fee3d2901d27f6095ab74c4e113195b9e24d8499164941d683a9388adcb1e9480e82570a26214ab59c42308521714b59852d2dc71c0c07e9496ad67108c21496b2a6bb109c211935d097e1a34a87c09516494e66286850f292d222621384230852172c295950f097e1c0c3468095111144a689480d2a38700cc9cc4f7b9ef6150c73a433f867e470a538c109020a29c2b70cb8114d2041c4f846e98dd2444aa16c4fd285a4abab6fc1a329d93b861ec86950b6a1d6a734c3e1278100ae315802a9cbb39a472e853d1dc139a629d85391cd138ceb6f8e330a1a38eab6fc5110a1e3b52b6ecdd70e9a3782b6dc5c50c055b6675b82531d591e3e1ed878f27115b5e2f48760a7231bc433f443180b24e42015c02b08615b56aa78136a46f010491b56d3a90e50aa9bec04526f95b46303872e8c53197c368442f8c52143424c842ead9f13bc92056cd8b5a00442494241868a0902b65c4e50d2642c2929c3e103910c06180925286970f0c1a556c9820e50946b756c389d6030cb6156c787de176487b47b781921edab62c3d90d2a42c2b61c5d90b6a580ab60c3df20e5581606284e12c0954c61b79530ad6b041c12b881f2d695afe2f183fb03c95af60a090ff06ce539a0f5c02d0c5e07aab5dc25f271955261869548ad7314445c0402980520bb40f54fa59d323e94723c2f11c8d3a9674b8ea5048e352ab5bc03103d55ad62b493b0ad6717142954d65848a3592b58c3e12be933ae2d585a50a553006600869b19d55abe95784fd0b4214aab56c5e1255d5aae2e5852aad53016c11e56a78d2e2daab52c1bd2d47207c2f756a18af617d2b4fd1b90bdd51a61fd9468ad3b05041f9829ead3717240e850238b8a15fc81153d787c608149eb56998b8617b484f8852ad2f21bca6344978aea1c2c2df84fb0baa4bec4228847104e407428a8755092e20dab4ac3df24055a4e36e886710955a4620584ab0be95a3e1b18408ad1b598494c5577879255dab45c5d50ade17c2979d2a10e264bcab44c3d3037d5a1e3fe840e8fc30e4c3f045498bba15220ffc5c103fd4c8e2e69322a80b0e54a0254558b6a51529b2c3d326c9566617295988cc3019c330478387b21e0a952d4f325494bfe1e892fea40f017c903414d88360532858c5b5216159e61e69678ad0b0fb41f58c22ad070f643ac5681803204cab3fc3d7038159f62ec8af0acf70ee41ac5679a36a0702910c113244159de6b582471e5159d62ec85d516ad19063208442ac03030cb005673a0ea4bdab38c3ef275159be3d286c1012a0f8c15983c32559403e95686c10786403a887c3ef221d526e061949aacdb304c5b98a84acd7211c2f956698022001c0595621ac4217caa0ec4bb2839599e866855a851b0a343455665877e0ee418c56638bea5986255840eacbf006400580b6acbb127c6c6565b81ea04ca883c1f3220d522e1f182af29160acab2cc08d0789595e1e182db2889595600582dd023653c2a04c3e52811594e6a48eb7049e3a8ab18c2df2c615946214861f0c2a1cc42ad564fa8fa0732b26c3cd0381441e0fb82aea12316cc2d88cb88f8b1f148489106a4431414910564b82c2279ab24c5b50b62333ab23caad013e32fab22cacf0aee276ab21c3f707f242b2b20c56f0aea2d32b1fc56f0aea344ab1ed50d19dd58ee7848f2b048e35b2a51c3e529460c6c18c81f328f958e62e784bcab6b0e6c09395b4ac4b07ccb124a53813e294ab1bc5d90f02075aaa1d543017558d631f9254a4430b74910563387de1032b18c715226158be093812f010558b60048007019d58ae18e831b07c60852a13c3e3284d) (q (ReplayFast.packedGroup 6 0x108c2ba8ef50dda069c23f45fd893e0aac4dc84270846266c25f84c1220239d42d785cf0d1a597446b85750be2211c3d2901d117e23742fe88ae937f235c2ba85f12696211c46e901d117d266e7ac89bf2d7a0aac4dc849f084e108c007801d016658e481f8615084a005c30f899b0e5e179c1fd92510dda11fc9c683911c2b26d475f499b8c1a005c30f801d0bca03442c08719135627144cd88f90e1613840628e14ad7b109400b842308f611f433e938ca7f713446ee4f67acba17c27acc49f0da63d6481f89029eb3127c369861b0c1a109c21185a10d5e12f273ac42327f6130245fc75b27120f6445f49898af617c2482c3e124051ac614a8f6a893f003c00e80b70c36183424f86b12d7a26242118ee68d6b0aac3b0449f801e007448280bb2d7a3d9c73a92571d32186c30686b508463dac6d0849f1eb13d9e482800f003a02eca154905920a003c00e80b728552416007801d016e0aac1f089b92d7a109400b8e750cfa11e492b80831d32480ca2193050b4259447b3856f12095af615596eb137139d66ae861b0c1a1ad437948898c2a109401080170c3e1cc40b88561111239d2b59c4cf1db959deb3b8e989abb3574b52c2ab13715a4e2dd84fb02124bcab39c3ff03c9250e79182491ea124761c9906a920b24144a181fd123955161df90669abb3574aa2898909ce3acab2ec5d7133558862d085649abb1bac6ae561792764d9248ac577122955166ae842708462534aa286e52c7155162788d5ca9e30f7c83454cb8186372224dc49b09323642494c3ef29ed1db6494876ca7f7186c30686aea74b0e749285399843209d29b5d00309ed4d761f6840c9dcf3b34b2e8ee6a5eb5a4c2fa49b592be1ca44da52dd8aea17d2451c4250846228a716ced71dc614ec72f49038c36183421182d70d5e1302451c47d0c2a18342128423120611ea450c18b1c59225645788a1114649d444a4957ace223a68099374911322244ab814311d14aee0a18e5ea49f16dc1e696c6a23316d41e796c6a1f70b6ca7850bf902a212a255c4ab081524869a9892091e713642f948b991e622e2850d293108d41d62db884e930b16d42d98984a0af0424b5e504ba17e17ba4cbc4e1132d40fe2e7903e91a3138446848f3805623ca81dc105032d3deeb4e88b6810b0fd404248ab8af615bc4554f618c1a187c38d93ed0e313bfe2de8eed8e2240ea76ad561258a145a262c42708461aa42624eab86f61c341e7908d2576221c1d893fc9d1b1c3475e4e4d89b64bd26dbce331c6936363bc937492f30f744bc49a5a6021a4c4418815094926863858994933f0b641b48729066526561e792dc9323150c74649818bca585a4bfd3a5250d25f682581be92531c2c494494d929a238a4bcc2db07160c6a4bac3cf2995253601589c4928b0b6c1c583f706a924fe26c90fa9277207c2fa48d7934a00ac46b49298e1a24fa125c24b1d4923161f083dd118913162e780b109892466423901d2541245608396a484db09b410b4903810219fa480c5e10ab50aae15589c491e3397473048ed9ef63d82475c5e10ab9236e1fd924e919b0f0420b48ad87f24462446c401269d127e14a849e911716840e6449f893e2452444c141028e23c23b6c9a50e2225323b4c5d907e658822fec107084e108c6b781bd07ae02548508920855700ac30d860d128a1db415585c70b921ab446688db0d263b9c26d88d0855717f44a2876d0056222c30d86150c0644d436385e11302222415587691dfd22262128eb085571094211847d0c361834444899511a2264429c85431de6398436b92591de2072c15581cc9113133426588891bc5222e21285fd1dc63b5c30185e113023bb429c89b49113005c00e80d08edb25142fe842508461db423d86e71d751db62128eb11d661da6265899a8d1f041c71a466fa0ea095a316d673248514861c7964a808f0fd4b61402b8056148402396f3133d14862fe862d001e06e400e8975016a011c44489790a42027c27a8d8c8c5b187c0238db68a4355744d04047808e162cb59441988020792023c9b9005722242e185230ed2011c29088890846211c42587a5203a5b9443382570d82214c9c480fd012a00ac381862d0d1a2004a9d84c109e2268434789a1131a223420c87050eda1af433747698a421da442387a5203a1b0424f93888ed322242e185238bea17cc2e985d90baa175c212842911da26442bd8768808f22242e185230a42170c211884710921e9480e96e508b6095c3608853271225e4017802b0e061a349fd88010ace163c2c0908d114225f449d825701fe1b0404a80fd111610649ef8097122a1dac9eb8047028a542c48045219112108c7668521111225fc45685c3084a10a436087a5108e17cc2e985d90baa175c47689912d421da6b0b88a28a4717cc2e988ea8a430254444897f0a46027c04e85208a471bbc3b04521911225fc456860d0c3e393429085cb09e21c643b485c30a4617d42f985750bae2632291c3db0b86211c42587a5203a219c12b928d211a03f448c89a1131a24fcb6093d71252240c35f90568a4322244bf88ad1c9a16842e181b90846174448a88eb108e4fec23a858f0b02148c450897d0baa3aac29093c312024f5c49d4eab80e23532475c425085217d42f992990af617644be88a12c2e23aa726c4270846131472680fd1d56) (ReplayFast.packedGroup 6 0x2d1a977c2d129e6257a973cc13180a2a14a868a0ca5af004400380b4a05305241b4872907e640a2785c56b1e154b3e91781d8a54b0b6c978524d8b8a10d4855858b0b5614b2918c25f28a1485e0939022a4170b6c1c7831aa40f170404f9678a3fb16ec3f651fb87de51c4a4d4e3f88023f6a714ce411c5214ec71f4eab81fa3aaa8eac5b309ce5b1a8c2c1430ae20a7a8a8c4011dd144b680990fca25318d485450d5a67e03aa85ec5710be140fe1f085c924ba3fcc0e6503583ce24ac4a1502f8baa29c2816c09501c940962b893b09fe75afc63a8fac9ef70f3c96b840c9c2b4cac70a93a89ecf15a427d85ef2372145a211c2830596417421182ac9ec315e41c396c89eb303f43d282569def178c3ff4ee98bc63f6c00781e49daf0fbc76ad4e703b13aa61c383cf12ad39d63d2901d04ae40d43ac4e698b7a042c76a46c582861b1270ac8290f650a9e15182a707890ca619483251e61357673d83271cd9202e03e80770045111e276880b088d31d6043803b001d2f860f383b9039d2f6690896350981216ea1993328ce70ea4756464d820a0de4a1981ba805b00b4339864d10b604249054a718b6217c2002c257000a1b024f8c439015a12fa4bac3cf251a1de44ba49c58bc2475a007c00f204926fe0078e689373003ca3449b5801e593a4d7c00f294526ae00794269337003ca294997801e51f24c6c00f17c1261600791d48d6f003c35b4971801e49324afc00f28b9254e00791fa929b003c8164943801e4f02499c00f2549249e007937a9243003c967490f801e4bba485c00f26d905ae007816a824b003c09246a5801e1a92481c00f217923fe007920691f3003c8964821801e2082311c00f0c45008e007802291c7238c70d84cd1f8d238e26584cf1c1909b601b826c91bb16ec97948d7a3fa0d6411c48d18e3a455c29648c5918a23445e8869317b1234634d869518e9231663b8bdb0d2e3252460c6330d5d099e32e826728a11abe37686ae917f175c9e148b99a0e313435f8d22916f12645c548af89c23fca455c3ef079a16dca3a81c0914713f42bf852a913713ac87b476d801e0acc157808721a91ad61e183bd062d187e02292112446485a30dce5b1a9605fc71846158c2a27d41bd89f08c2b0e041c38b7a885329c4b704423801e18fc9bd42d380164612155c11f25cd08f62a18ed8801f0aac4dc823d001e108c21489c5129a16d499196f105a6427c7b3460d879a54c2007d6a50eda003c4b888b7138a0e1c2da96611ecd179e77493fb1dad13168089670893f13ac2fa442587920de420542d393564e8c4e2423d801e25c20d0c5431d61003e00786b4805701c4075402187ee0b4a00ec57b2c2d005e1fc9084801f185430f800f00421cc400b93c71c29005e30a861b003a187c30686df002e00848658d5d057e24ca010c00f2d2a008200ec00f00420f7c6ae8615002e0fe4842801d240608fa00ec021001e0f7c986400f929a0aac4dc802b2cba005c00781a100420f7c1fb84170722020c934860d042e0d846ae8615003a13144c285f3108e212480e845b084a127c9ac80d1228a08f4291d6770de2442224fc2ab137200841ef88ab1d6a164c2e681cd01fa127c846951d115d127ea8e889a884b242c84688fe8343271415581a11372159c24f842483430aac4dc8021129a13144c2965d005617cc423901d1aba185400e908d12be254c7bd93ed11f206841fd85e5201257bca0f402b80420aac4dc89972dd6400c01588d0884b10942b388c08343185430f87310b26179a010c021055626e42db81a1108e1e94999892683430aac4dc81a109ae148a44ac7a5108e5a82010c02111c522261eb8d6e85a70e2c91840219172228c16982ab13721ad41f081a1084a0084007801d09e222fc05b9443112a494c2d0813724d22224460d651115522fe45183e105a6068400b800f003a13c405b944324a61684378915126f122e635a88a307c20b4c0d086150042003c00e847508e613c405b944324a6168409b88b907f60794a0f953922a20c2c48792471abd22e6007801d016e005c06895ec9147228c2e683e1003a510a451c1a105561e4e27887608edb15ec45b42239de63b646ef82231d51127e4dc86150c3e1cc424f85e51156179e4da8ef6893f1094010801702e215842f342d78f26250c122949485a7003c30682d7042a25349e48f6105a61db475e42d387320b4a16bc2d7093e068415586150c1a003c00e88b9016e4c1410c88a309ed22e616b849f03421854306800f098e086435a88a3873a241437894ee8bfb15bc9a542d7893e17f41fd82ab1372068426b82d68bfb127c1ce860d0c3e402420b871b0bf91c86846856f254517f60d084d7055626e416b93c70e4217f401585d5135d1c8646e8e8d11890b5e16b861b0c2a183430f86df117257b42ec806d0bfa021446045fd8b6e00ac9a28920893f127c0d086f10d69127e1fc839d0c1a003c040827b20ce0862213c1ab034615820d0c5fd093e0aac30d86150c1a109430f8423003a109c48185cf07c240fc0e688a30b1206840d3847f0cfe4c3489491270bcd109e15589b90846127c39082d72cba13043468427097e16bc88089bf124d1c862fe82ab1372127c21384230852173c1f09639264640bc0e688bf0c3e1834390876d1dd522fe270898d0eda183430f8721084a))))) (q (q (q (ReplayFast.packedGroup 6 0x53606193fa82670ad42c288e5056a237c47389c1029a23bc0999475124904ce099838706de2272099c1f503e62a7c1dc89e71296244a00fc60f001a007c31081f3026651ea0a6c9c111ca0ad446f860f001a007c310814d1382239c4a788de91cf270447282b511be183c006801f0c42053446f82b511ca270448b88e70bc2247c27e855f12970fac91d816d12b5247e1b088e511be183c006801f0c4204cc38c90e528ea4b9a48bc361079a102c78587f50e061e9412b80fd204639ea47ec70311f9053638d81312046053247ac4050ec5239e1b088df079a185c0fb86210e6223bc47387030612270478593f12475239e1b082b511be239c81180fd138250cc12b48e791ca239c46f48ef91ca0ad446f860f001a007c310871b0262408c0a689c091cf37ac20748e5856a237c30b86210b0e23d4472838f11ce171427e81270a5a1cc42e2858727822712473c2b511ea237c472838f11ce0d841e6860f0c421c6447789a30b86102c3fa87a5037e03f48728ffd122d23be30786210e320ad447a88df11ca0e3c4738361079a16f420587f50f4a06fc07e90e511de3ff448f48ef91be0ad447a88e506c20e3cb0488e787d24d3c47348e586c2183c310871b1d424de41e688e513463c2c1f483ef269e23ba472c3cd11ca252cab091abaaa61e941d8923e91cb0f34785958f07d20fbc9a788e49d43161c2f085c51146408c0cf92af08a65b6a47acea1056a23d446f4931896602d247ac9c112620fa41f7934f11e924c62e1860f0c421c6c1e6840d2a2a1fd49bc87a512613a864e081f5056a0cb41dc964b269e239c46f81f31227170c1e6840d1d425452357c09d122505360a686af292d43960fc81f323553d661c690e49d431c0c3fa8f5906392a7e0fc81f313630c64b718316929f170c1e681f703f207cc1f18319062e1c0c07e8759110a1eac0e182ac8f370fac54f93de856b237c15a8ea0865b07e40f9832c856b188430b872f138226c415a81f503f207cc1b0838706f60d5c45993a9129d0ad62e181f703e651d4492879b0f4a40743609389211a025434682b5129d1e6e1e681f503f21e6c3fa9375081623d41f4929b06ae0d7c459813d2aa215cc0cc894f00e20e3448654758b86216a750c6210c2e1cbc46f83cd03f207cc4e089b112b651d42e183eb0e521834b3c878f1e161fd4381870d0f4a253c12b80fd063e0f8c49282951d4151d61b7895aa8e313d489a42b587c60ad2a0ac5bb0e1615acb4b53c188a64c629d4c3b906594e5e2da8d8d879e0dec6c6908ca723427cb45527dadb6171493e4425a78236449d48d88829f10941d8814ea6f70b640a74f238bb243fa786c5b5298d3c2ea89840a8e9f15cc394874e9e0305247854e7b879a102c6f5c7f50f4a22cc88289a69bd317842af4dc58aea29c26aed01d2629239e1f783eb11cd24f62ec857b0b6a17c2498c25711fb03f481148d38ae63b5a461c09d037522962bb8a7084df11f4137847a911f16d4a8a46af8d5e223c45246af9186234c49e43299b8a23f435783f907ee0fec1dc8617002a007c31081f903e61cc447a8931065205c41cc832d862e049ca82432983ea0ca41cb8399121a22cc10e81411cd90ca66f483291aba39ba194c32d06523c8a6f4cf57065239ea6e2c6af07ee256a47ec6af07f623d435783f907ee0fec0fa801503e6006c4a7892512b624c47868f01121a23f41ce80cf018637a46f58ded064a3724175819d1b893c060fa81f3043a07f47804f0d8d5e0fe41fb895b07f6005400f81711166050449880150036033ca654d998bb2526a49bc70d129d22ee2789414912f11ac23a85308d5f1abc0fb81f9082a0f12357c9251176105c1f083dd0d5e07d431081f3112e0b5caab8f0d0de224dc4a581fd06fe3c1a49bc1f303ea0b5c238868d001a006c34d8d99126e02cc2604d9983e6003400d80b30e1a3662786c1f303ea0b5c1218da98c2e183c33f48978d5e0f741f089c1121a1a54310958d2aae4dec00681f30036225c0598d999b520a547864d959b3234bc1238d94917707dc0fc83c507ba0f8420a96251176003400d80b32856589430b860f03ea07cc9c882d6a6f34de40a6c70d0299417e7868f2f048e35ca357c6af20bd23f60fa81f3272d22ee006801b016622ec47e46af9d7210541f0800d003602cc3578d89121222ea357c61d0c1e1abcac649bb83ee07e44a3c3df0789225e4a3870d1375223e44b810b111d234e08288d2a8d3220c44387cf0ffa53641d98408a54f171c953545d8c3a183c80183e70d5a441aa29c0c52969509e38182f6a4770fbc47a4425a5421de421248c3820e04244614ed78bba050c76b48c98bbe48ea45ec8bd0142232291dc48924754cae2da968a80a30c8c0284d9387ee4942484d32b1d5923f647e89090c1e188438d870d1b253a7e3868e9ea81b17642ef8d08a7f7503420753c38312354a9e0ceb927530a5474a537b8cfa56329bcc94b0e22268a9b6c3b906a90536385893c80a307d475181f31d2a07d48848243001a00541238d49241e11e4041846508e2396475a81a51d623abc028853b1c5e18c40a6532b83ea07ccb098ea2a553136c954407b80f6081c13852f38cb646ba872c22921c93f96050809f15093eee7f28fab0e7a3eea7f2c73f0e8a3f92518c4eb09c228c2493c2d1124e0b2a978c4eb09c2) (ReplayFast.packedGroup 6 0x25ec4a092f72636049c48d88d907c618349058954929323d441d493989de13d449c85bf28fa25ca49cc3cf0842107c3f78885298e42343818949260225ec90b8938929326b490b89489077108420e841f107644dc83284d709de233c4b189610b7e44b2467d3c9107320e42e185bf119520e6210841f0b3e20e43d6877d22a225cc5b988cea2a3107420f80c509a541968c189b2907726cc83284d709de25dc41d91378bbe26624bbc421083a107c4bb898b0b7e177c896c0c524c620e2832d0651351441e3499388a0cb106c210870b0b761454414888110a646042e488e0a0c7106c210870b0b76445c9d1503f8e0650f2417c41b083a3b64767845323050386090917b0b4e21d206fc41b083a3b64767845308b23b8c6a980e101be363c8d68dde8a8b22d42ee8421083a107c81f89c30fda20bc2a38545027a107c21087ef110a167c3d687ed0fea20ec83183cf07de531c39f840aa0c73fcc832896f20c626a2832c41b083a3b64767825708b203f40d7503f938620ec2df903f1351418e9e488e0a07f3fcc20d8987086a3b3a7f9c5911fe622d241dc5bb107540d694088e09fe716142c58ff3136617744d48421083e47f44e150158e1616ec28a4ff38b0a3fcc2ef85dd131d3fce41785671fe626ca41dc41b0842107c385928510753fce210841d0286151a774c5e5255d39de038837d033530fe1ee9120961b2c3406380c3168d2c3661f80c5161939b615083049b53427c7864c758c4207a2552c57b2cc5270614183bb05c20abc82e803d0029053e4e78ab9151a2ac4552837b029d26fe5168abb2c7a33ea4dcc345068e4cda4dac81f117908761f8821d0581269e20f84210fd9265e1ed90b0931b10d42c785cb02424c8c45990650a0213fc0f980a7101619d424249078b96525c42980fd110a241c83249858aee4a8446e88850b36205c452449d86de0dd41b48a188937127424d4975848a3ca24b8c5e30d6e07924b6c2e90e1a1c74765496b8bea17cc2ec857516a1257e9de85771275256e3549098929b028413f917d20291fc613f94030fe240524a1c53d0a7239f249bc289012524d618e9257036d24b600a8131026e0294afa4925808255b2490c3bf20c5247e73e8e810a7239fa006c00d18e9202e006880a921f00348a8490d801a3ba2485c00d1fe5242600690349207003481f476d801a1db2007c00d001d23fe00689be91df00344dc48df801a26d236fc00d132d1ade006898c8d5f00344c246a5801a1ada311c00d12e11886006895e8c2f00344a6460f801a250a0fbc00d121d07d6006890a82d700340b54125801a04920f9c00d0d4904ce006890280a300344904023801a23fa00dc00d0c450056011800d802a006c028801b11de003400a8243074d009e73682491ced0036006801b92120052006c015048607d46d486f10c2e4e14013813303e607dc802800d003602cc36f847109821abc6c441f9824e163c45940278266183c31081f903e60f9408f802683eb00540fa81f32211009e01394fa826723bc30786210e3604cc4b588df1d7923be209891e916722ec2d58874826704cc36fc01503ea07cc74a8ea3048e3522196c5a103c904ce202801504860e843b181a3034a101430b81f50c4207e43b281330b9207341dc835f0e5e13d498c43298bd21d92139c67d04e90056486827306521b7c19693ed138200541c6896d1166256c4ba89a691bf1c3449a46df8c422704307871b126e3af230ec5c926310ca6194945d06520f7c8838925123d09ce486861d0c2e183c0fa862103e652d4194912d07be0254883868d123e23bc1fd841304e61bb489b86df11be0afc592892ca96b1d94099896ca3431ca475f512d83ee07cc8d083289b1744b487044df8d2a137c2da90208937126c6c5449d9dce126c24e53b98a5e110a4d7c4e121ed007e1c393b8802b183c00680150c42006c38c89af003d528e2ec91faa92b16d4457547d818a574aa3dc4eb2d894a8e2da92a325411dce16c877293430e144d05475a0223662196c3e5065951961bd8994a8b716d47bd53f389fa15fc2af420984124dc29f8c189030a354a9ead211008214c29e0ccfb09622b7a9d4d1a32ccd46062c29180a433016c01b864324314de639e8ebea5cf019c859488b911607920eec05f1962034c0ee965891931a4c464486f8b6a1c34437908ca3bf0e4c399480d8016001c0bb435d86ba20348ef527fa6ca207c8124e4986f612aa6bbce4902fe35da358c6b11b41239627088e49177172c45d49f18b9e27c2780c3f31e013bfe0858efe86970efc1a5462f80b65aea014c62f0051215e2d38856886300d421849c58afe2712451c5c5114518d631896b685e318d48ac41eb85e207aa4a9c3c112a509b631c826ca4671a8c919524f9256516a161c3f1058525c62638970a47f506ca7549b587ca26d291dc3bf2cad452e1e895c0a1cb0dd493f507586ea519280ac3d927a90aee1f882ba9ffb0b8c3804ea186f64fea73dc37b2d1937ae2da8bc6953f15ec9a149bb8a0214b24d1c4e11761253e14193f2895712ac2f8494b85c2054c70149258dda104cac6432d87360cb248fc9bb0651245e1b182d92b9d244e1e683ef0bb2493c20680dd202923be1fc89ba91cf13848a548e5818e41d245ec3d309611abe35788bc913b0ff41af464d879a193215ac5872985)) (q (ReplayFast.packedGroup 6 0x107e0fa93948837516474a413b88724d5206fc0df12ca04ec4b789a920c6270a06fc0df027625bc1e689490b6e108420f89c30836261c3f789731291106e4e1894912e6037c4a485b70842107c900856708351fbe41b87a3108a21ec36094d10be5106e06f83db129216dc210841f106e24443d1884510f603f436085f310a61d6c04a84d70e061a3496a413b883604ec47b93c71366250406f89490b6e108420f856f2401106e4a4841b1292037c2db8421083e25cc900413b9292176406f85b70842107c4e183db1222167c3f789a712f603f43d68885108e159c0e088530eb617cc04a94d10e0604ec34684d7130e4b544d4496592ca25224a0c9771291245e1c595389223037c210841f122123862819456916b0fb4a5e42c58d7e0fd416248a9820a0e0481e48a787de58220f1c55d0df6158206fc0df03c626da44fc3fb0bca250446d48998282576a0f4c5e502d607a2449d041122d078e0f188e091230f24a9847ed814e02b400a44dba17e02f2254c41107724d3a0f1c1e31385106e2bd88b483c71fb420d841f0b6a136c45385cd27da15ec44c81e30ade42348cf81cd1152220c04a83e72912205444984a9113d078e45393ed0b6a159c210841f113215bc84688a910f6078cb068890914f15ec45344db89b61fb24c1c03f2279136e26d89658aea26a226dd3c912de10441e381210b6a159c210841f12ca17641f784db106e04f43f98d7f0361259620883b912ca4d3c47b49778baa25da4b2c56f1365258e278898c83c7179427e81190256078c9b3816b002a113477441e38bca13f42e681e317c246c40b548a78aea229a4a8d0a10be11fb64b288e10fda270a4a0c00d03c91fb63f689b2927f175c49f47ed9292258c47b85e50b6a260c4b7895d07f626a449589410fda209c4a888470d4a17d427389869307418c4c189a927da25424c1c5b506f6583c846497b8842107c2ec920092ef175c4c749738bae26624b1c5d912c525a62eb84d292cf100431081e092cb25242ea89c312c7108420f85b5240125862da9391211912a634d84a892bb0f841fd890892ab1adc9d0432d87f60cb48b4494981be26da4a0c41b0842405249cc5c709e6180a488c2570b8647a247ed01d0f4a095c47e8852921f17849f9490787ce430c05281cd0156243a3f6c41b08424a8438991168d3b1c4477a40df81be13d44de80df09de261c34e89c3079e16fc3f648d98e2239a206fc0df1385235639991a081bf037c2b3858b0d3a418c4d448cf8f4a518a3f6c41b083e13a434992d12601037e06f87ed23b6238206fc0df11ee233c2e29134919f1a7406f88f713524e8ca868887116a1ff494d860d12b9232e338807103f6096a464c435120e1c0ca278ceb0d1a543c880483b86de582240ec7030eb61a34a2747b9a58a35ba34ec7b912de270c34e87ed0bc620ec46485450ebe2072464c5670b86106c21092890e16445a41dc7ed0bc61c8c4d447ed81be23da34ec0df0d3a23da3dcc0df09ae13bc4b789870836107c47b869d0b82027c25188190f5a2dcc4e1469d9206238228cc5f70035136e210841f0b3e1ee40ec40df81be270a20ec4f52301038606293fa81bf44dc0708ff308421a7406f875f083a17244038095137a266428c89a91076261c2df84db119110763f688e081bf03843f6896f01be233c2df85bb1196107446a48cf8842107c41b88c78fe6244220ec3cf09de17148c0946f11b1037e0e98ff312de10744d385bf01be0fbc1e788c70286062448d87f32022504c4c38939131d10761f78ff30f621fd40ec891b0312061420d841d119d24e627785c9230124461c3891a8d3b1fb47f98421083e03f44a4895512721ec480e91fd134e16fc34e83cf118f0fbc1c392ce8d3b231c4b2894112c213bc21a8875016214c42d589110e0651cc1ec869c92ab03f43f6903492933fcc20d841d030605fc467ced9119e3b3a4a0c965249a258248dc3cf26e91fb6210841f0b860f6c41b87ed0f461fcc43d87b104ae35bc94a875921fe03f4381891b1272050c0c0937512ca408c4b3493983b20fbc4b7491b81fa25444bc895c919f11646a948398b7e1a4c7bd44a18e165452070c0e109421d7c4b744a1938603847f984a10a8a16a42e9876310724a0407e883b1352146620d8421083e16ec38585189077400c2a285a909de4fb421a9473217649f241cc4ef0842107c47085c3106e21ec9c4868d28e64a244d4481d930e0f6c20d89bd09d220ea250d1370942207426e84e3130520764b984e913251286210841f094225844b9889f119e45444bb91fd1039128620d8421083e16fc41b88110942128c349809512d2497c41c483b813e2692070d13701c115162e390c481c310144e185450ec613d47f988b5107626cc2b5891b0b8616fc070491b879e108420f88370fe621ec9ba874b298d20ee210841f23064c644d485af25be4e8a070c8b511c2261c07089a88a8b15144e1482f864a3cea2a2c8b50a8a20ec831882f133a246c46a898b0b860fbc210841f0bbe167c3dc9412923717248c084d709de25da417c545116a246c2ef8ff3105e263a48dc5c510763fcc20d841d1272252448d85c30b7e250421a898d1f7e23642f084fd291211342d68125891e04924a0d18312f5246e49c8ff30842107c2cf87ef0ffa2214a6395cb211a1c0c346944f2306) (q (ReplayFast.packedGroup 6 0x3afc088819f034a1fb4893806100c6106c72c8d491d463ac4123880e97e72b545a9c3fb24a12a9e2da83fb07be1aa4801920320ce41a46268ad507b632bc64783f105b21c348468ebd10f65554aa5499389c206e44c98bf9154e366257dc5d913252ace2f99347108a51d457d4aa7a3224d4a3f8c70d19190af606f87610fe20af45538ab3189233c45688b5307ea0f6ca5d8d0495672acc67a4aa7857a037c9e48aa703be56945f5c71d1d792d561ec87ee954f16d49e48b57189a030c1fa963f075d0af606f8b55057a077c6788ad12aca322a15ec2bd01722a9c6c442bd87f60f7c901906719ea139c75986eb1d76313456a8caf191e0f6c04f8b73227a0fc416c87ab05792d565aa80de97af480c6564ba58b4250d25aad3c907f6419c59cc71d11963af2559c4e716ae2b54626809f018644f2553caa70142027c53f4aa797e6027455947f19976334c2738c2b0fe22ce455347f18fe22fac27385b52182332c2fa8847109640743c6908d18ce4c1404a92c719851fc63f88cc29673027c89e80c719851e062ec87811b312b4e08f81b091eb0474055925291870dd47404623820a0f4c46141d5818a177c6e140df9a4a29140ea881101be23a46058ad329ed037e1db8b5503aa037c4088c0b0c464ebc3fa87a527be2b52311c4010bc6101431181e5167204f43fb845b11ea24e41c38567032e03f484080ad12ee41225aac1d510222d3667a884d18152d0e27a87229673431420741d5876e2ce40ea4907920e2d5a59cd00324ad297e1f58cae83ab20440ea88e916ae297c4634b19881a2b4e3f98b5714bf4044483d4131a0d23a61f78b5683ab037c40883b702522b4c56a41298b92241a06fc811076e037c0ea8129189a23a41f684f321c21fd43d28c0b27be0e1cb048ad51a26162c8ed41d581be20440ea83b691d3341c6c58b5683ab313480190e10fea1e9456a910523d2344a094c8b901ae3aea06fc811076e075452f80df19d61ea43d288150fea04a48708c32825322d461d94031795037e1db881103aa297c09488e91632213457d8d8b17f1001606f800480e7037c039460581be18123bac0df0ee91dae06f876a90ab037c42a412994be33d42df884d14fe2f2c1f6898b02522f5a52fca5f15a733d4a8b94b094bf2b4c4748a5f16332ce46c58ce291d32e941e78b091876504c1c388e894bf43843f987f920221e3452f923f1631297e52f8d8b157d2c662df8ba516860e1cb04898b012a2d34a048b1895a7307467a85bf2a2a13d42f1872311971c2c68941d590220edc0ea86b3119633cc4268c089197232c2df8693109a3dec1f68bca9197502c5f941d5919641941e78ba518e62b4c6798b55189616fc061838713161034b048c8d0fe61fe4688812d281240443c6809503aa038c0bf81870b163902639d273174b0fbc1f68b089197232c67988b51895232e2e1920b2aba4384adb83ed0fea1fe463995151ef60e1c3d287c70e061a34b3c8257012a03f49eb8ba511960ac2832cc1d250a2b4c67985bf070e262cb04906519194a1660e9273879e10343fa901d260233d260ec3ed07d62a2460e926387ce25ea408c81114893b9e04f917c9023204466b8ee7076e495e56a91e924ad46561fc83df050646548355257aa1a344a91fcc4d21fa341a773c3b70ebe48fa5a1cb09258e2d0a24dc49b1dcd48fe56a92179a46557467a520b989655746195201890e130a831c4010d520f8c14193cb244650a40579062a3d313bc2c588c8a27b3fe43604811876e44f466b875f076e20445ab8d2324be400c04a8c0b1a0e52fca2983b32bba1e228d8c4690a5520461db91ad16ae497c1fc80951a4633d468385bf0d26177c06292752802302c408828310364e5435c92a8a35b2d5c06a80d71172378c06180c51875467e23d866523a145f606180e90f0e1e2480888132516526a89ed13d076d45461f2897aa27b240c66b51378d7e031c2ca512d8d5202c4a3651178d5251b2868d0e1189943161bc8c8ea17f0fb46265065a7da3442106c28307ce10049e59429041a418e0fa949925dd4106310953290c7211c42888632d0d40f62da8cd7189a43843fd8817206b22bc683501589c224421dbc3b71a4132b665687331fe754fc75f4fbf8e3a3bd226fc3d909bd3ba6066860e9cd3175ca3d4d7fa136080c89d80a70d6e259a675d3df16e62fca63ecd072692302a552c09501fa1c0c34684352a7526de1cb93cc876f34945228761076e15ec4db84e11a0d26de2da85f5136e211c9498c8e938742345eb49bda11a31f24dbd3ed13490ede2da8ad5076e543468983db108e1e9480e86c116e61d6c04a956719e926ce1ea96ca9363175c68343b7a92a341a15ec2bd076d207640e8758935b13ac48849a9879e528a489c9131155269e34a9574934b28dc2c98eb4933b42345484999a0e6211a4c9ca5f16122bec4728b42931f1c34639498d8af616d44a8498b8e1a51923f1d30b0472019489342f98ce20be41bf87e2930f100471f81e502a218824bdc5c924ba073401d897682530f9492e85c927a204a44bb9435247e41124bbc3ff12e2021c7ed497383ee27024b7c3f7072249424b2c5df0d7e032487e90d1255125261f1820505b626c24a0d5fb110924461c38aa4884303dc21048f787520d6a3f7d28d213e3712210c06502ed0846108927327a9) (ReplayFast.packedGroup 6 0x110c24046ab85b60d7a351c6ab0d46006a6e1d56d0fce12026d4d47f2a4a140c2b24d8b9992031c6174d25a1aa17d228bc70b0a2d3446225867708f533ae0528cea9a0b31b498a8cde99fb4a8451f4c7d89c231f263ac40118e92616084898499e713ac2708d0c99e322bc664443f887e5aaa675c0ab02d5334e1418cd299d3140c3804ce3803214149384cd387ce535a665c57519dd330e0528c3299770f2487b4cad90a21ff4abb4c3382be30ca3e9c0a50fa532362ba857b147d2b5e64e8ad7199128be2bd8575145d322e2da85b319f531f62738ce698e732f465c92a118c1319e24986190c221cc262dc4e7144d312e1e0892b11f131262f2840103ce07940b28620988b1624a554c3b82be4ada619c155002930ae05282ac983b055408881b098135514a924bf98b122fe2603c8f907892fe600a880b263d2fce2eb84d925452fae35f8a3497af029404985a520012f2e1b3937a9777018c00a42ab87ce0aaa5d2c33f21ce07d41664b4d83ea0b3a44cc3f311312ce60098007026d2c666cc80c3295d2c2601a96d495f70a24099479d8f3a39da568ca371a41227611a889c957f0dec8d593b695670e1c54ed43322092a462778a5f886a162c23e442188420b2a092d46d117622ccb348124903348cc00d47d381560052253c3cb09d616cc050869715224f142ce84a710321ff43e98a5e95230f2c42388510f961ff452fc29d076653da14ec0a10d2e0a72284c6fb01f21422483c07106fa0662474c85111971ff4ad9488b87fa4bf23f8d07b05cd1ef616c83692aa51e5e3de84f68d3b100414183e714e6185c4b386210d5e2eec0f3461782a2044444544b587a6070206fc5750d39000e69280030c2e1d7c30b88cb07f21e5c06f84b520ce23a454887f091d32a44a488c088df3182c8ee44bb80b205ea25ac90711d2185c46583f90006037c1ef828326064c3437c80af167216349ca907b20f21c6c10b82af096a12ec93e46f987be41ac98683f926060a0c84c82ad0d560a9c95e92370df22a7459c4907a42e1e5a474c90701be000c52f88e893871a34a5448e9938623a46914aa7a4da552a465c0030c2e1d7c46591ac95234f6c60548cb81be000c4658a5f8bc6263e2c885449197000c30b875f1195241e001875f0c2d232e3cb89071a46232c2748cf4920f348c4c788e98c2e037c3cb83db29e233d4aec8bbc9197170c6268cf516ae1a4c773479795aa000c30b80df26364f243cb46178006037c4838cd7079e185c46588e91631232e54885c3079e178c200929b03ce079452f80cb0d5e545420687030fea1e9412b80fd11962a762c684410a612a4654e88e915212a7694d8a5f152352f467a461799ae037c00189070c2e2a4456a931b1a0e2d5c54e8c8e9523178c20081e703ca032c35795cd15a9185e55388e915aa4c6c5a690c10c2e2a44a8a4aa7938604a456a4a9d818a177c7504a7f87b6170c34994792601241e00180df0ec6335c53f90bf297a43443f987f52022241c80e85e319ea24e42c693a31a2529fe66b800301be29fc56a4a898b1a5b6a53fca7f16ae48fc80990d094ff4c6c85f85e3253626f453f85bb1a2529fe548899513160dbc62d49bd88224ca4455c3b9290d185e2dd85bf19d10bbe274917c80070bbc202800285df348466b83cf01be16d4177967511d243dc87a945b111e103426b84e70ace1a343f9901116ae33d454e81db098e03744558ad485df335c53f80df0c2e2b541778c7c8c2f185c4de8a5f1386056436795cd12ce169c088911e8c2f16d430b90c1206a2a446d449bd879e223c20687fb137a205c9f6949515112a76381944f1523323c3898d1295131c2c67e42ef8b6a2b5468388af108e21443d2901d20e61ff412b8f0d07c6103c1778c8e937b16d43fa87fb203a205ca4a89bc94ff40f46904a7387ce57c24c9c3e11325270e6838c0b24ea33d2420d03122ce21024cec6712569264e3678ba526a1263e6058cf526263132407c7ed2135000e06f800319ae203c0ef8c8b131e301c4c9955b15a1264e4828cac931f203c06f83df17ad203e06f880f131e16d41fc9067206a211c3d2901d133a4f7c4e1498f87f24f24833879791961e5a407c5b50ec2037c981880f131e13842738ce312b6025455f86c10f5a221c4de498fa6060a0c1ef83f9261a480c75986ef0f7a4e2c84c480fa6060f7c1fc894f11ea241498687970f7a3acc273898e8f7b0a0c37586ef288a0abc30382168f2f4f245f543598b9e426cae69169014e04443578966857b428445741f98b6a17cc84f92f68007037c15e876119ae000c69080df03f20e641ac8c4c83f3037c0fc879716122f2c2ec83d90fde31149e48a89292251349a593470e061a342b384d7289d1e5e2da879703722bec4c98ab28f5f163c464479795aa131c1ac41f9989a0f7cb3a900315aa07e41acc5b516ae323c3d78d9883f31aa42da80290f62211c6cc85f103f25902014c7a5201d000e6908aa7101e000c1cc8c0b2ab6323a001c80f154e0fec0e9817d20ce105c75683bb14e60c8c0ac92ed26a24e9c1ac8e5925b608c400180d312b21cbc3cb80091b12182c37a87bd013a086475e80291d2929ce6578369191d203e55385b517e60e4c1cc839d06c2203c53f8a731522267454e83d903fa1c3444082d9260d203e1cc839d07c2173c84d91df22d2)))) (q (q (ReplayFast.packedGroup 6 0xf7c46d90c521aa138427584e7285e54f404a803300da4e4458c86a901522cd420b83bf07820abc0f18589101630cc910930f2a96249441f41e3865243140de90d507be50bca9e88db09c213ac9c884e7012a01b458c8b35082e0fdc1df86a92a9e4e346a3805d144e1b9c23c867908e219d49198c3103c6006a513d0030d5254f4a1791470b0211bc8d48a27186236a28a3ceb508f610d45174b358d520f7c01991470826483c59a86e708f219e423886752466006c2818c3108ca1572618c5a123192cd688492091cda562c10b4b1998622c6459a5391961a37528a3c05b282e480c04150d59bba236c96850c5837a3acc2708bb2a1070f0c07d88f8982b37ac60a8b7693df15ec4f74d75945a2cfcb4e8ca2866f140c19b4d11978e4ab453c4685811e1a125bac3fb278e4d641d28416884f00dc1cc842716df085c577c60b2105260e1ef898307322bba314c2b30de60a1c3144aef9bd659f44c18b770be61e044238aef005229424c1d67d1bd617cc423901d13064c545ba878115dd260e5b7878115c5088e386905e837b0ca41ef8243037a105c1e083fb07ee0354b6b867d1a22135c37786eb09e20acc81a82af040e260c040807908d611d422f825f044632344f08a0f2b0e431400c892c93c344ec3e9498386520f7c20b82792c86260c2c48d75107d260e19483df082e590c26b83fb07ee27842c084811306283c96b91469307260c41f49e1abfe49044b58481108a211c2b39011203a4bb44f04d1186520f7c20b83c11a22081480286a921a9344619483df0cfa4e4480186a9291a289c2c09473086a344424686d0944f3acc2708a26a723105c1fd80d518fa4e42862d42d2c5232348625391a5a237729c5c5f5267e03929bdc5030e614c8e67d88bd19314c7e33291a4a6170a140495307807200d429652ef80b2017495752ed9b322c8498a8b5ea42f2c3c6458780961f15ec4f54b05961e4c5458251658e56006a557c503155d31be27084e718dd2abe3958ffc837b06f42c081bd0ace0ca4209839707220e7455784d72dae1bbc27895ff218a44e61ef85e511b624ac0f281650c963cd647c876c955f0ca41cb8eb309c231f48018a279906459456241bd8652104c1ef92ed2dae06f451386ef0de213c489c8aaf01aa192c9834aaf89fa0e5c1c8839d07be236caf692d7141e451c13a8207054202d41e2801904ca4aac9258ee70a5d289e0de84fd06525b5c9768413072e0e441ce867d25de0354a1791c3144e1aa4a46943d10ea22ec8a9916d266d289e75984e109ce31bc5138aaf2aa23392543c8d10a5d06f619496d725da0e5c1c8839d07be58a454384d70dde1bc42789139242e42b42268275040e06f406a95ab0bca3cd20dec8db037944e603f826922714c1ead585e512563cd6625876c950f0ca41ce8eb309c228bc75a4a0fa30e4b5c79a41bd9d6a57b44f280950bb21e042f98845108e40443d28a87038206f41d583d303b2060c50752ef87be179497752fd8ac2140c83852ef91b607940b296d300fe09a4625816b010e0ab2976c32907be400cb6b867d25da173489d81cf0fa6113403c84811d6a260c75b87471d794bb6194839d191a3ad286acc7d1d6543164f08781218927864f08a149e57426486a82ae9e133c2479582491ee54b4697680c325a14bb65a580c7162107a600c800b2b5607a2974c3c50dfe4aac2af4f35a5d205c26bac1b723f212026b2ce991aca35d41238f349acb09446b252df8072190295fce99257e094c1228f3ea57f3e7c1248f34a3ef018402b82788a970fec2f281e511de023c2a5518f85060f7c95f90989acf57f46b38191031e34e26dbc60723ed144e6db8ef50a263b3a8a3d0ad228e1582825c9eb0f022852515c5b50b6628aa610c0c7168130568258af093c317d4422901113c2176487f8c151836261461049e193c22c1a825c5d9209636623f8c3f907be451445687f120f641e48c788208fe30fe41418a21228a004c3f849ef93de1e044ee52db856618fc15646a3a1ce1a8a37fc6ff07894b56b1b92d1818a310a61ac5b50b6630d25ebc28517ad27865878b05130a2782844c3d507a62aaa3aed0890eb91e7608485770f3a17ba963c5b71ade15dcb5152b58af62892954c81f16e54a4e377933d03ed4a2e42588aea50b15d46685273914a207c9de525788f600e4241523f8b464f8a7fbc3e3040a0e34a608ff7241548968c39102a42f120c24086ef24820ac401f9138a4170f8c9f751e98cca196424151dd823621d221fc717087d194e27e855b00ce194a8d6c57b145946ae1f58b268b37166c6e24a878aea29746cc8a8689a7175c24484d909a546462708c82895715d4255517da51215d44a05167a87a5b8ca9351659a1e563c6814d05908e4074682509fa62a427ca4a50f58e1a322286ac03d226543461e783cd15bd43165a88b2116be26144f550bf8072010c0d750a187364f3a834c48308fa18dc22141d187ce1f4c47c811d03a141963788d54a0930f9c0e6503d8bb2580a61cc0c3018a30e2818c6872027023c249449da06212748095031893a40c20b3c16f02ce005281ac2052009310662080c5161d40c61c3837b142d404e50f838118ad31968b28c6b0e163192807c375171140061738613047d3dee1f383c5293e0a0c3684f0d8fa64002773c5a324493a8630386591d03) (ReplayFast.packedGroup 6 0x2b6a918c69b1a55415e2eb8bfe9fd71b049218c129dc3490c051948e94a715dc82b479d97b6282c5b5879d1805152e2a58c370a960a1c5294e478b6e2aea4a0c4eb12823b826c7c12d12f1294e2a58cfb0652152c5298b3f0bca06f46c7895d19ce2fdc67785d716a9363e2a581bd19ce2fdc4728aba9af30e5c13c4af9a8b24422529c54b07ea3fac673454b89ce152a500c5b31c8d24262bd85751405152e0de854b18aa2f3493a8c428ba30284529454b8652152c4848eb50ba217944ae8c8c8ba306f42e885d711e6211480890fd161d24262b3854b037a28042f283292a22192c1fd81e907c22424a43941f24a6023409b919724a128062fa8847203a211480885d121fa25365af92f7160517462d9878115f24c4c5a4454ba46206f405c832911b602fc325894d0a963f946c7454b91b617a42c085d10a9525364a6857b1af125362bd8a01129a28ca918c1bd2466159c2fa88470f4a48c48d45233a4622c3c75a52318b661e02914cf2b0be52dd61038b74a4332d7c8468b20a42f293cb4e8cb6803b40743d2801d15be4bdc542401da48600745ee46898d12124a904c6930d2e2c028d5caa324862f9281dc381207546a6581924314c91a2634483c4a31b308cb4e8b1091e716cc4794f678baa3d9a574cae9299d27861f389e091530f4c4544311862253d2569c39915a50aae1cd82aaa05f15a48174c3f87ee30fa4b8c3ff12e1451e12f9218a27315b4b4950898792422286ac3ef235543160de8002a0cb015c9c64f59850649924fdc3fd1eb1189e835828307f20f7c4fd402d8c4e00b2827c3cb28d13c2e1e68f0a9ecf16c47b3504b87de4b3a3a7c3750e9d10a60be84289fe30fb41f78b109fd730dc8d680c9075d3da61f68c369e57175c5a54f29879a3fc40c09374850f16d467d4285850a0a1c2494e4783f24bdc34d859d24dd36a69218bec9af715ec1c396909af3276c4728a0c9a9f0fb4a7b4d4d9222283261acc110d26304a60ac9111459301e5068feb17c90a36248828c974b343c5ff884d19cd2dbe4268bdc966b413c75b423b850608ea350c2830d425112014d01d00512c663a18fe0960b17643f74ae9821e46f41a2856095cf00e42214a27826a38ea510d2ef260e020a014d2b3005128469558c0693ef0f7c0a549ef87f644e24f2c72b2b3d260e9d9828304ba08ac86c93710fa6565c0fb4973887211fa4add15726c118be53c8bc70c5e1b02435d37b0ac11e5e492867e8c5f2eac04f8a78883f3ca41248f6885930fdc873420d85da391a0dec329037a0a0c1fc820d278e18bcb6b895b272a08343178329037a5b5c4ad83df05061aa415785e90f2e4c0c9e383f905921bac373912f1bb2107c3ffc39d04f11e5e1fc828307be4514456876112b61aa437580a9055e1e5c11dc23304760f123cbc663246254f2317c1bd0c5e0ca448e820c8c5f0ca40de820d26064f1c1fc828307be17a4986862f2bd6446c8c7939508e60b9c305907b0d43085c37282ae8c5f0f7c986930305060fe48a288ad1442198ca2880070f2e54f2106c329037a0fe414183df0bd208342139099055e1a84835935924d20e449ca95710fce1d8437594c90c5d1a861068329037a17a42139099015e0a0c1ef82af07f241ac6248761060a1ffc27086a08fff25cc5a5462f915a18bca9e420d865206f41fc828307be0834835935924d20e44b6b83392bd6463c5d293950d4e1bac37382af083f1f9ca644339915a0ce4239420d865206f41fc828307be17a4835820d18fa1d84350830528524f2c20f90d88d4341ac1fc83df074a1a8412e80170dd63aca350c28321b24dc43729394841b06f4194906b07f20a0c1ef88db18925b5c3ff820d060a522ca14886b2796436437286a10dda1bbc00d803f002e19a423f47ff8bca0fe40f2816511b6032c62487ff20d60a0c1ef85e90dfe0e94669876d040e1a8486c8493113e00fc2d683c50ba2492c2c0853092e728d46878ca70af616d4b4e494785060f7c795447387f20a0c4a3446780be4322213c6a90ec108ee171823512e5078e3888b4e837b0ca41ef81bd03c6135c11d93c70b120354b6b86ef0de2480ca6784672212594c75a845f084e4b44b6e446787be37ac5bb8c15130615d43c0841115d10d760638ae68477078c0de832907be5b5c377823b01aa56ac32585e507f62dd4625940f082d08ee0f196d709e21bc419484d7037a0f7c46d89ef04760fdc934841708e6043c8de83451d7e15842b3858108ea119c2fa95ff0e3a211442388492022407422d92ed160a285496a80712a3e353c6a6835d1ab511ce26b89ef08e6594c8848eb508d6117c01b9229241e485c61a96af13c908ee0de81e309ae0ca4b6b84f111b627bc3778a11299e08eca0b85670b02582caf685f513ee57fc4248413074a39b422d928f01fa547c8254a11837a078c26b83292dae13c446d89ef0de21bbc2399653221211ac22f8d47006e579c2b08b6f041e3ad490b8c3513ca50b49f6923725ae48524f7cdeb13de30524fdc305055927962bd89e488e711d4239965293ef135c27895ff191a1bc482589f708ea505cb1349f78de2419498b823b2c1601c41c48d791afa1cec6bd49e58aea27943c08a10922b16dc48a49c9939227ec94489f683c706f419481e301aa17941fd93c7237e5b4a492c44b0cb215820f1c1bd0652)) (q (ReplayFast.packedGroup 6 0x313a714ca25116a276a6bcc3a90f3a0e9a5f5c8ed1c52143c738853d1ebd2136717850f1d6920e65f58a148ee70e144fe42efa6ee1212153c61506fe45c20eaca49145a20e45268a4f03aa1acc3498eb883ab28b452681d5054e240c4f542a78ee6293a0eac1d5149e1a4c2df877324be02541778a1483ab293c0ea89eb12060a9a0eac28307f2293c34985bf2aba276c92f809503a64e5451a86b903a91dceaae89da854f41ac1b0828307f21a4c1ef89db07b6441c5928881012a1f7c84c8627055a28740fd82a70e1a41da077c3d50ee500160778004907335e45248a25145a293452783cf2602221c3fe90e1142a20e41f789eb025221345064e478fa6430a6bcca2d13b62934aae8a4e8dc30f8c3704d119fea4a52437c72910dd1e162da95ca866b597ca308172850f0a1c546810915610a1e082810718e107e60fc828706691d3e1f987290f090cd619a81f9003a1d3c67a8cfb1b6a211c80e8961274631e49f68cee8e9f07e465f8cfb003a07e467a8db510921dec6888c79066a4fb4677870b0e9e49a46514d11803a07e44b08cf4866b07e4723801d03f20cd467a8d111b690cd60fc8e4706692f7e7d387a28ea302745ef433583f23fac7f78cbf157636d4424877b08b6211c80e87a5108a1f942b88cfb04ae214c07e870312f2328c0a3872906ea066419a875100da086c127866d1af22eaa7fac105070250927f7cdb5108e1e9455d929518f13fae00e81f919e93e9e41690388bdf0ffc1f382830bdd36d62ea90bc9b530e349724d97871647fa6c7c0712a1535d61d584b09a9b300468c4d3384ba4af2692c2890f39344642889c18ffa4eba44ac96118a91b8610290d883f307e4194427781421a5c370829b04ee03b22f7c5ef21ce1a9c0fb81f529d11a463e081368bdf0a0c1ff83e720ba029411d83c5059603344e041f9803a07e4001801d09ce16cc2f7869124d21ccc44a83fb20123afc608c729172922562b885b31822125c44a83972a72463438293ed16a12256578969d17291a462f785d50ae217c4424845b00e218bc1c481991a4a050c593838b1a6518be0a386908bdf17bc39991a1196e258462f45ef8ae217542f88847203a212422d85ef12de2e1c4b08bc68bdf01c41c48d250332050c90c41f9803a17bc7f284e70c5e2b5454285d503f22b7a317c8951fd517beb6b85b3218a15c427385d50bde212422d88470f4a21143f2801d1a9a34443998d751546051c394907506ea03f46c786910c5d363e1cb8fa70dde482a6bac4b116e60eac1d690e5196d344686285b30ae2139c2ea85ef108e1e946a6901d07be0e2c16d8d331a223fdc10292870d1a0c5c38180fd0eaa07fc56f4d3387123d3c69984751e9935366a68d5d95be258454b4d4d96e64c8a692c19b033203f409e832c982b36d44254c11a42e2d7a603c8d5194d2fce9348c82974b235459349ff990644e468149b1a3423272491c729164d23ce0a38143164d14fe29f883690bf17544d8470587ea461200ec705003a31f460a485580e23492382c4a7003a32fa34cc4eb268d1a4603883710331129e63e84a68d033574423465197ee4d2467344a7894e17940de801d17ee33ec8d685b507b217d442387a5203a4ccc9468abb12ba33ba2a5c9ff268e273a253c01d037a2fdc67d8b3f235a339c9a485b5292a0f642ec8d751576211c3f7901d19de4c54b418c790e06363a00ec01d094e152c93a8a4e8a97007451a44a7837a283200ecc7d17e600742d9854b0ca21a041e584a7196a0fac87b85d71a191a060de85b31822301c3fd88171fea2ffa328c5b32a1202fc32880a1094e03a4686878d251519460de8d4c8a971b4c5f981bd003a152c328869107961a02348c54b003a06f45f986d30ca2304c1e7868191e62e92328c5b30572542405f8ba50bae22bc42288471096206c80e878d2b12134c32893ff1826248cae594c70d321a44340885f0e0a21525f9cc7d1b2e36a400e854b037a17945f98fef19be02845004fef880216cc4ae925103ca32341b0813d0bea211c4258849203a1e3422d92f7032e34749ad8109178e53849194bf388022fb45f28c1312ba15ec1ba81e5180a2ffc2fa813d17e621245ee845b29c206640388b6c9b2f06f47f785d71b2d3fbe2d985f3108e1e94b3681f924862b7a794c5d7199136a69ac801c91e7175c4798da910a20fac1b693fc9b2f2ffc562862d1a1d00766cb801d13d539de1e591d49b3721345274d97803a06f42ec8a4f141a253627381f8803f2bfc34d8b5a803b007c00e8847203a06f44a6479d87fa448200ec5e90eca31f400e88452022176487f81bd1b52365c425878d108e40742d9896f24d2366c3ce935b178d36a665b81f917c9365e2e6857b0b66212422d8847203a25bc93491692466366c07e8e77178d26260508a7a803b007400fc9890bb2139c925401d837a211c3d291a910a21ff442387a5108a40440de801d07de3fbc794801f1509007600e88470f4a06f46d4401d89ce176442381bd1b2e49a400e44d98b661364914524b961e17d2919cd9b193136ee1e783cd14c536a66d48aac9b7318541be91709b6b219c95c4d9ba5ee42345ee4a538bb2294a6cbc845108e40443d290ff235526262d9898889bf1afc26f4d83ab7a211a26cc4d9169500b66dc8d831b2e366c6dd8db50caa09240164adb8d2e) (q (ReplayFast.packedGroup 6 0xa48b88c6c85871a34161494189e2160440e493b805225044eb90c51276325c2758a1d2d42211c3d281f90af62a5c2ea8c9912be5a644cb8257154a1b0249dc9d7218a28740fc8a97204a3264423950d191213c449d49d7943a400c0fc49418052275c50e8029192e2f7464c857b1281275e01489d714972f7454b8a3ba692320a504ca9526962f6a4ebc029143a45c40148c6d07c2129c00183fb03f2426c2e7820322d23264a4385b50b5236d4423901d13ae22ec346875b07b22f724ebd14f167225624afcc99152e257c644495592aa272e749912693870b5c9068d54936f2ec49448bac9277172c3d2901d04ae1b04429938901fa0254381868d0986125e2d58496919f16d427589970be61a3442388cf295123961cb831a8fd70f644a0928d15951f963609389012a270a3b3c7671416276449d8a4a8ecf1d9c3f2870b22fa52442758a088fcb280c9ed8a3a8ecf272c4a089d6892f172c21a85328587121cad742bb89c22b0c67f950d1a1500a60149171294217a43b387eb092e43142db968b108e21141f18d8b0576327416d838f255a337a15dc729043a42845cf421d8fca1f541b982c3057608723f5c49717da23946644497a9422ab41f284c70822337c65f8cd109ce4c4c24b90c517d900a601491710fd5209e35f8cc88fd726dc51289b7155a337c0fc92b50fd606f4794920b19911fae66f882719ba4d5c6648d8b09c221545cf87eb24172fb41ec91ad0fde0254a048cd0904f16d427596a11282211c5f68827289643149f080fd0a2e33428d6c4e1018e4d024dbc9b7191b0f742f489db149e4fb464691ad076e129e44f84a6a35b4fb451f85b5235a28b42738496a35b4fb451f870b2006173c50693d12d0603f4984512187f60e2cb0a934c936f07e4b6b9121235a06f43549003000615c427080c710aa29e4a608095271601b433e89b6a35b175c0fc83dd2432227c8d6857b241548660fc85e9000615c490585930ae23ad2905d3ed15be2a1427080c70b6a52541ec9341108e025480e95670eb546b68d68a84a24307e48909003158944860fc83dd22422b1444fc5cf22d2227c0e751ad95be2d545675121800617548908d0f1a062d545ff5121a7da2b120e1c5cb117610d4a3685ab038614ca48ac729196d00a68b88029122a07e42db88af145a4aa48d649158b6e239406388af108a211c3ea96d7122a28345128a4f0d520fecb37838b072e503c51189fd04fa087248ad6d70b6e22bc424845b108e138447285d70bd2482c86286a90ae21d9489092291a3a041c48a951f243148a61fd86a9117651b42d49486a4330254a608bc6a24343142b886a90f4a1b048909217812a51b2905c5b7115e211c80e87a50bae304c1ed92730d821d6c60280952acd00a601481f9146900a68b88cc9146a343c3178571005118be6878a350bd20edc8b3950d1a0500a61ee85d5204a4d2c423884917fe116c014838b072e329c3178bb2a2434ec442387a503724ef4905912119a20e5c94b493b89d624ec9a9520b87b616dc9d88847203a1d6438187a504ae03f4424845b2d6a33445dc89790c5e32aa900c5671191469e1b791a6989b1ccc75f8c230e523132521c57b0ade274a502d243140928de2b3856f146e23245214ac78ade15d456351fd98161ca45f24cf599ea1ca465151d78bae2b128d6c1f9149d46a60fc8a14a34f1ca4a0a51a18ade000a561c4eb09c22b0a8cdc4e115894636019915aa2e310141945121980a4f7c567511d95be5254562489b8b6e0f3444d510795be4d4c6094f438ad233ba3f5c6a929a50a4616c83d10fea0a443ee82f48fd340a43f495ac85231fcc3fa87eb203a0a4279bc1532b093b1e36d8ec69e230eec8d34f05877603ea71cc00b000e05ea126ce39049a094c1228f42849b3c7c1268f049c733ec478882491e6d355e7788d57031a38e2872ce351c4e061c69b4afd80ce05ca576cafd15da2c6a86cc5a903c942f6078911c91af235c1aa50878cbe006a568c17d15a141de0038130850b0a142d6507580ca06d2410c68710413bfe1dd936c822b0b8408a92c8904b16f438f8eff09f602544129201106d41568b0827a9057042c388882b1dfd2b462b98ad09fef0a2c8434aed83fa2bb27f9c7331fe632ca469c4c1098611042478014875b0e1c4694333875a0cca7fad19b06bd21b61df83c305be249a416c20702711c7e93d92c51dfd1af638f90e88d771ca42a4856b105a21b2089c11302460052302c6bd0d76181273ac58323ad366e27d856b11b107c60f781f10fd5285e1ec93e493e7178c5a141c381fa070a28bc4fb0a2d262e27d91fc90c30fb44c547738bb64c9a250c5bf25d507562508a490ebe0752250ca4903aa366c2508a250ee628b21b5c9f306d621824f9c9f306ee285a4bfc5c50a5d1dce52785bf146a1dcc4f5812913b652c43d287ad0fea221c30694a520a2288c4fe94cd14391dcea568d8d0f62404450e901d0fe6531cae5891b0e061a341b0897f0ee5128651684a1144938a61ed8e74894329246cd8a15149e16fc1f68e290b920f9c250898b039a28fc0968a1c9b37366c5164fef877a0a24a214d9b944a366c5064feb8fe64044a568a349f4f45149ca95eb231d028e2e086970146490c93b8e4c9ebf0b6c18f4e7191aa000a3a0cebf20aa3bd43a08efa989f15742b0850320e2) (ReplayFast.packedGroup 6 0x2ec0a3c1f9004a0ba44af82830bd25b5c35490050eca0a0c1fc83052a7100960a3802503f215bc00e8a44804b051c00e80252cea10fc28581f905d2125c51585f1108e40744ef8a0527da07e414f4497828e009421f93ed10f910fe0a3801d004a07e43ad4147892e051cb6b888927da10fc2788a37148510fe44484970ace5b5c27e843f0b96146224bc4971112051c4f482e90a164fb414fc74f149e289445889db07de0a7a4f4c4971112051c4f48a05940a16d45274a0587160b6c1ee85d90be2211c80e8a4f141a5a0c9568703229a276a4f4c9e3268628d224bc147092d1d6eb3a875a9113051c01289eb0bb21d6e5278a0d16aa28fa24bc02513d5051e0a3832883870ff411986aa828f15ec93489e90b6a051c2ec85f1108e40740e196d7111204b4a938003230a0eac3ad87590d1a1c0c24b88ba911316d4b4e85d903b332ac5aa8be4828f49a40ec81c3004a2c9c5f3800302ea051a0ecc9e9004a2c0c1ec8b511e561fba0e1c57b24d25b5c4f48a0503b217642da85f1108e40743d2969d15460f6c9c488530d1a070a0ecc5d90b6a17c4423901d07ba222416d838b255a0764a908ace911317642da969d111249cc65548898bb216d42f88847203a5a7454d870b111128162bd89e90b6a00945149675140a17c2514c9e90b6a009479585f1108e407401289e914ca2c0c67f8852940b211c3d28a6526662c0a4f4c9e924d215ec65b83f32686343a4f4c02516bd278e1f98a2293bf278c4f492f713bd274e05d8a4490fb07e443e801d2cea17c40fc8845108e40443d28a6f13a628b49f591aa93a700745148a0513a529be4f189c72486277a518c3d7291e59fa4e7c50123b927268d19451136f199c2b04889ac522224b4e968314f526962fb86c69347446caf949098d26393243ec5b70b66273a3f5d0d7235d1d9e2d192d28c9307840f2915b25c5152e971803f186114fe832944089a700dcb1143b7859e0b2c32b89528577020caf394de817714dc399913f1d7d009601285e90a650096194802503f202ec0dc8c8c81770aec29b82e912be5b5c3998ebf004a07e451594e1017602fc3249299108a28d41db89470dde3aca1dbc81b0baa152c244853f09a502ee174895f057614dc20081e1076e2034a0d887d017614dcaf495ec8c93138462d462f85160b4212fc25f063100962f480250a6749a43b240258bd21d9431793ed2dae0ba44af9063057614dca7087eb019a0094278843526aa2174b17907e804b0ba44af862f2dae538420093ed20c60aec29b84f1004a2174af490d922010096b6b84f105d2257c31787eb27da418c012915b2855009631782bb0a6e10d4b6b84f10ace0ba44af94e108021cccb1885cb092a1b4c012880d025e07942d38c310a661a3437681f30e0611fc32490af2ca61d9c77287c51d991fae15d82e912be5b5c831840103ce07842d48537283620349f680b329091d9e2ea8deb0be2211c80e8755134518be15d85370bd22692210c6770cf6006a1dbc3c308410aee001801d05760ba44af9033019603344db42bb865206f400e83dd094e0aec27089092c5244842f8862f23ad0aee15d83b700390aee5f18003218a0ca4174895f2066032c06689b705d2257c05f83dd094e242415d876710aa53843f542bb946213ac15d49b78b02549c14991908fd724242fa8847203a1e944e489b714de1fac9a993bd16d51fae53b87eb14cd29be5db8bb51cd22d924dbc9b714dd464608d8014a067236c194486b90d615725f1c01d17c528be14490329213242451793492c890a4e27e82929dc34d246864d43945a48044ed48a187ae3b823a7c5b50b6e27622f5d3eb0292404442292992d16165c2f5874e858322846a14147828e3962112c2250581070e38181c297c707e452241d9982607645424bdb8cfa120a550c5b309ce25aa0eccbdb1809001600281d891131764b1485f1108e1e94b4e8ca917c622245505121908e1e9451a8d03158a22245ff4b37a51a2cda850cb5d1606137c5a5502596961afc5ae4e93801a06d2685cb0314ca4f6c5af4c6f98de2c0267fc7031e560f643f7801d287a2d42637ca6326922d225f3c12d2a4d28a60fc8a28903f2d7c581862d14c90ebe2d98bb0853f0f6c2ec83af053e17c440f800497b70f6c3f74bb189ce1e025d6c5751a052d8604380149587331c6608b5517cd1c562da85b714c51466278943d086a1c5499e8518954b16d42d88b4e94e313ac3c0404f94e2340a002c04f000a06fa4c9d20318991da60a4876892bf00a4352451983e61462352c0d525a237521dbc4f11d650a8e15182a1098100a68b88029076e3064a508c2e876f5b5c014895f183246a462a8a150b6a17a44c983b70d4a36d44238aa50d522a2cb37838b18992a962b885d515164d2c5e646a58d4a4484626499387ba227c0de8a8b179a4d24621495f805225568b88c2e9277184caac45238e662552014c523037a24ec014917118da0fec1ef8003082e480c8ef89559d7e1ca462f4523adae00a48c8893b12be4f1c00185d50a4600a454b934717b9148e4af893b00522554637899307c22d4c1ce9459154a1f8c29181a3034a0cb2552cb61170a4c4c5be49559276257c9e383e107f6185c01485cf2b9a426c8b480a70fda2554357912700c246441f08b53073a51642918b8693af027c04e8bd092bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40405084e714022cc2080c04f06520bb41b188e880e70d8c9428363065201cc38e8c650b123de2076cad7280a2e7a039c91906c6013c84882ed02fa0ca4001859d0be2211c3e587dd203a4bdc632887d0c2e333c05084e717620a7c7b38a2907a20404616842d00e6336ca028b9d01830dfc0fe92fe80e7139c05085f110961e3442387cb0d2e139414e80ed01d20a040f780c100e524660278363197d23a6b088b2918c232f42ec89508ff718ec38d47e98e220da43f4459d8baa176459742f587a207f417a4363923216742ec85b306c623a41f78cac86c716cc2ce83630ff524662ce83ef06c6013c1948bd12aee1fcc808941317dd23a627385f28ff70ca4b028bd28b3b217c1b1c59d1cee0d8a2cec32905da17f44748363164216cc05084e72b661fd43fd8813102e17cc2ce84a308564cd4550488f82c2409a1b1c8e9009e17f41768329167e17641f78363076a1c0c4478c7706f625ac9fd4575818a339a1b1c9190bb2013c194857506c616c41bd89b727f50d8e194857519960d8a2bac3cb18e216c42ba9174936f03146704919809e0bb459f48939126246224fc5d5093d25ae0628ce486c70f2c1f7836292330facb4748e985da59d419482ed009e23a449487f3202252b41e591d519cd23a659f8b210b66139c474449f8ade39220a4cc99029232da1b2c69519f5013e0278bed0bfa0d944b1832905da013c682849f2c9222bc4db449f966252545954365809e3374176804f266251ec66f404f809e0bb4581832906ca1fcc80894ad17ba4e5c5fe4365865245e4b19404f86ca17f424f8abf06ca24a43f990110bb21fec40b94ad175a013a24fc9290fe64044a5687fb102e000c48c856f093e258c686491992521fec40b87f3202252b48178d0291972464817436586ca17f41768329119629ec19482ed06ca17f47958b2111d2258c55248e991d217ca465c8cb09c22d2a465c5b10a1625ac42888cb164129ee270896316810d962fe82ed06524bc41b28a7b06f639ec20780030fea407498a8b4f157f0484a934a7b86520d9447492dc86cb2c7458a8e69163d0bd61b282f4940b0ee4ac149b5a1422c420a9c3f5185d04560a981148bfb17f45568cc926922fb22fec2ed0bfa16dc4da8a05160526d62fe89130bfa0bb49a48b4a8bfb2a142fe89290fe6223680894ad1589217e1768b0286c71764724414986c60522328c2ed095517f61768a6489570ca459044a9a2ba04e2220d4a9216d0d662208c7485db12ac176800306b231f425485fd20ae24fc54245fd90be4d2404e86511402343a255c2ed00064d641ac82ed0956000a176c9b50652322c1768bdd10c22232176c5fd06b226d49948411012a0f1c9e485d50652322c63e8a7b157e17cc87b8847109621441d983eb0f9640743c687fd052e03a420782ed017e5a0c9a88cb6957f32fc66f9275199129ee6418c9924ea31e24dac3590bfa21ce4b196d690c3139c5fb45fd90c217f463e48618bfa17544308873127f16dc1948bf717ba26d42f94873950a21862ea934710c117f61ac85fd10c221cc26b84e10f5e2ff2439c8610b6e17f4439888d8baa1c8460948738bfa21be1948bdc90c32a142fec5d5065217f46ae41258b1e049242fca85158a2aec93a8ade8d5f19948d7458390de2b7a255c5e502b6160c27e855d22fe4c7ca1e4359895600a41ac8d1d1a06311c2da85d709c21c844308b6489570d6425585ed1a3a3014681927519dd185e6358c7325ee2f3a2f6d5cd0bda054482086ae8bdb10044b381e50222185c2d38f0486b30d648b885ed278e223465f8bed185e4c4c66f45ed86b217b400147738baa33ec65b84e7147621cc97d45ed8ad217542d88c7d0bda211442f92a319f6343c244877290bf0ca45ee8c8318f224fc64c43598b6212ac19485cf22e20d6429b93c7269e4d6455f92851e522fb466483b9193a1c441e884e1039a0b641b485ed01fa360a1acd1710956173c2d883290006217cb1f84fb06b200a453d916901fa23746878eed09c25a7a1acc35918da29ee66f8ac31991166eab087a5108e15d42cd88d894771c4453d44ab947612ac54dcc052692340a51dcacf095712ac51d832915361e94423902f0b62000c9e38cf0957f31b49e38c8e947712ac1e685b106522a6c51d87a5108e22bc55f8bfe94770ca451d8bdc953755849db8bdc895712ac19491d7155a4f1c54d44ab958e12ac5dac3ed15152b1e194888d10be2a6e5638a9a895700a41e491d70b620dec255486f8ade21ba5b2ccd1278e344a57ac72915452b0e27092a295372a5c56f919b254529ee1b495ac94ef344c68e963f195621be1b4886e89bf337c6648cdd09be2fb2537c9530d15290e091807d036d1926851804b0901152e0f2854b0c9128de1b9950694571a6453244e58d2e139460a85ec90fb21f4598432985d20ca44af481f903e2cfa514ccd50bd6326a502d60517fd27a661a8bf693bf0b6c9dd41bf87b61e9480e94db037d26de2ec8ac291631764a3d8adc90fb2cb45aa8af48ba31744b0f8af68653009443e83990651222627080c5207905260a4904a90fb17a4a9c87648eb7468c4db823e8ea338a4423451985b635846928112892f017ca7f443f8bb23caa15bc313056d0a7e2d8902f09f646ea127cf2f1ae6093c7c040bb813e1d42012c02505d2257c8058025218a) (ReplayFast.packedGroup 6 0x257c545927f142901260df82250a8e366480888450f621e9402485cb075e4314001910709fa16d4a4a9601158a159c71443af875e0fd42da96010f021c1426b8d4287eb0fd424f4547809e43142a3804f218a08946cc9011108a0fd4995849f95be16dc4448d0e844b06fc112849f12be28543408c548a8f22544af4225844a163c8628d99202221143d8901d009e0fd4255893d153e343a255ca4f262a2872112c4ab1b324044422804f0652089450e893d193108966cc87b31062116c3da87d70186013c1fa85d910be15c438281432686165c2da8547120e304c2f5827f044912ae0df84ab279206fc023912d009112ae80183af19f626a465f449f809e21cc9e490c502a6257c61b8c2f0b66127a0dfc4ab037e207454541bf895658a46cc96010f6206fcb1496011b321ec43d28acf26a630140de963e837f40742b485770b1e43140278a4f037e4a844e644ab8956257c62a8c4711962614862804f142912ae25583f51b32404442282950b623474a4a8d028b6317642d888a5111228d2255c01d000657fc255860592be31544658c4689570ebc7a19600809307e451683af1429011e0238b5d0092431402389b516bd012602384ab008e13ac3908b5e808f011c4af8c53125e01240238c5512be314c2758720809343140278bcd142a0124621404787ea1814023884b0b6e16c456e8d1b10e629342bd93431a19212e1fa88891a19011e6cc87b50efa030c2ec8a71008e13ac2cc957f1a1d18162ec860518aa257c61b89b318a518161d78605008e33e2302c3af19f50bde2da84eb10c617ca179d0c1009d0a56801804e81eb03d409b401d803a06f4027413f89c235ea04cc961218901be0278a0b269228ca024c3d109d65a84425878d108e1f744229011070215ec2ec80c526862624a2981d7076205fc0378049013204fc17982f70eea0a5430292f48d470a0c1ef86a3213127661418fa69387431402747218b6a1c82340c681127926de4ec859b14791d3e62080c701862d2215ec74f13b20af44e8498989c20314075498395ea2b524b5d3332ac230124a6cc21160d24fe0a18dc892330314474c0e924b6075a46ccff90969234e70b8e110a72382a1b1c05902e502ee05d836286ef0f241bb8406919f45dc93381ca916330cc9888014913f0eecb3d487d89f615bc46c486f8e523272430c5d5114a16c438891b92b89217e4b08a4e893f0f2424f47e987921fa2415d13f148920764af8c472b1e31521f8cc2f07e232723f4c3ed093d1c862ea87208fcb163c590477987da55dc3bc93148ea30e3c28c41bf8b8606fa38ac24313851ac62e588d28d330f4c415462987fa4c8228bc5bb0a2d185e2de8dd0894f0f84253415387de054a2cec3e1113d051e0be81468b1f0ba44af41f982fa07e2272d05d0c51136e1f38982894b1994750421195161afc56240df89ce4d145b9404f8b3a176402780df04224f2426d84a48883163c21a9689096a03f404a8617282218ec22044db8d32139406f82110b1e10d42ec85b709b617cc45784d711922ff226dc5cb108e1e9480e84db18251a6627285b701be172c17682111602459c21a87af0b1e000c26b84f10baa17cc57f88cf0ea11676108885e89cb084402780df27922a12108c59d042213942ec8c7d268d167627280df0b3a163c27888c90ca34d2468746178b1e504443a84ff0e3517f64b080028b3b139477084e50422176434c44e58422013c06f84e50b3a4f242ec894d1575167606f859d09e213941ec858f0b6a20744428817009e4f2410885d9233617ca2cec04f01be4f2410888b109c915262ec947a89cb037c02793c915bd136e3f28e28853b1ac474c421181be163c26d804f27920bb41948211073a19f4040827b22c2121426b84f116be3cac9a38a5b24ea2962108c651009e037c9e482ed0e2a084414e908d110a1eac9a9429d809e037c9e482ed18dd084619480df0b1e0844328804f27920bb4531829d14a2295c1bf81fd07263c1a26dc04f01be4f2417684db009e037c1768f2b279228aa26dca6126922d1a177cfbb1df90766177867f0909037e06f8c0501be07642ec886f1b8a211c80e92a1182512965428861127d076642f80df8652013c06f84a509b632242ec871d09ca0e744828d1d03b20da44b644e587c20ca4a2c83b59a3a0ed474f44db81be0bb45a844a581be0ca425293491a02556c63d44a5ac522a3c56682bd15790ed664481fd1771037e17683290e3a0ed4252858901bd129664c83d9160a2c821dac04f05da000c1da84a507b213662ea87ee894b2d7c817884520224fac4828cb6876b000c25288cb0baa15a41da44a5800617542b4934b15bd10b68128b10876b0ca45aa8a0886c7262454c42f5ac0e3dd214fce93036d0a7698a88810fbe1c3417a8a7885031c343888d1c83df34743f48cb68203152462f40ed86fe07f43388f1324c23ed205ec5eb18bd01ce078817a809f0d8c5f683630bfa0ca40398101009e176448c85b303de02842738bb10be6211442390110f961f74409856f00060ed499a8703085602f46318c27018203b20f7c5b30bb215bc00193350856028427385f3108e204c05e84a50d2e3312027c1010bfa01cc1b1804f05da2ca4050856f00064cd42158b2b09b61362080c10103de139c0508a0106c6331c27380a1018a4d020f7c2ed06c6)) (q (ReplayFast.packedGroup 6 0x556c501401d803a46820a3c0250af60af209fc047013315bc4e14047808e051c09f8099028f051c2db89c32762211c3d284b5012a0f4c0278025005217a411d82252132109c9e0423b828e270c9d888510ffa258466f8891196d051e4e180250b062a8a023c047027e051a112c029218a0f7c4cc93b0827f04fc11d90c52aa2556c506413f949e04fcb0b4147808e02660128adf004a276c8eb898c808f011c0a3809904764314001822526b2244c1fa8b5e847749fc42f40998132051c4e193b1108e1e944e185b7004a42244b084412781051e012908915be2ab42da823b26b217f204cc2c30132270c43e89611a3902661618099218a0a540a385d70f5a221c1768d0f130a2a6a176ccfd149d0b0e0128acf15be261446589c313b50a5686289c30b6e17c442387a526ca55849a58a02847745d45324099a4fe0262112c025155a2fb4794934a828f4314012962912d5026643e8a3e808f00a448e804e804b009402381471906138404c891118d90266023823b004a07e40148295028e320c2eb894f17ba026464c8003292a0f642b888490fde116c1128c88852b011c012814703f2325c8018c8317ba39a464c423b808e00940a38b210052009411d8047028e0a540fc894f17ba24a43f99011295a320a14ac047004a051c636857b004a051c01481f90476253c0238bdd193216d42ec82950be2211c80e96830e060b0ca1e80028587011c0128147193216d4b4e8c5f0bb217c4424845b0286363c4b78b86852b00940238147164208ec2ec8029004a07e44a78047028e32245ee8b55193108ee11d8047004a051c0fc8b21192e15248018bdc8477011c01281471931011e012823b008e0a544b080030b6a07e47559526852b009402390151a1d08ee012804706f20a544c2823b1a050a5668785d71a3a5984452423bacc25252112c3e10b9e45a45a98203227603f41b0942312cd06fe3ee81bdaa4e56fca1e4047804a05f402381bd12c2204404c80250b6a05f421f8681161e25420dec047213e3322023ccdf027e011c65b81bd16be02647384047804a15ec2fa88452022011c001809916be343c062885512de2f1a023c025005207e44308d1d008e2d7c3878d0e837b0b64012836703f2173c7918a530f62404468e87dd108a17d42b88435218a000c9b08c13287a03f41e89426808f0f846bf4025808e009452784ab110a205ca4a8a34817b0e44abd4047808e00a4027869d017a400c59f40bd808e270c2ea8029009e1a7414185b309ce17cc423884910a240743bd87fd017a2ccc5af87850d1a06f4590900b206a2c9c9d58af0837b1c844e140bd809e1a7498193c9120a2c845a88a3b164d011e14a8c8b008e581463e91191a1d012614183fd21ce07d40244047808e02f44828cc8817b270c01481bf26064f240de80bc837f32fc64e84e70ed106f602781bd138629dc465877280930ff411d9084808f270c44484e1018a22bc1f99637108a011c2448cbf120a328a023c81b0baa20dc2a08968805306fc11280470132000c0248895005106fe0df8049008e00a454588bf188508960248954837f06fc4e18049142906fe0248537037e2854024804f07be264a0dfc2c3037e08940248a15009e01245458047005216dc62188af108e1e9445e8c37096a025488b42c3844a011c2ea80490052314c6178a8b05ee31520dfc1bf044b012411282f3142908960248604837f01240238029188e21f45454099a78e129a024c047005201240fc8099130a0f540df8961218a000c11291670b6a07e488e8847203a40fc3ac422595362b3a0dfc0470052026402481f905da011c014809907aa01240df82250586000c3bc85b503f20ebc66442c3808e00a44b08098844b011c014809907aa01244c285b519a2089468141bf808e00a404c83d50b6a01240df90c509be08944d68d0c837f33cc0248099008e00a44c2854707aa16d40fc85d51b6a06fc4228cc91b16337426f881b2afe42c405882c28a8f33444d68d1a85db16742fe40998092011c01480990a8e2b7c93f90c505d9151e0fc859d2136000c04a8571235a343a176c6511825026602480470052337c04c8d0e827f1384687409987da0f2409f40498132151c176804913b6011c014958f147e217c8b38a448133011c01485470132013a176c2ed0a8f0124527804f0a8e431402380290fd216dc8cd8e7a8a8f013c0238cdf07be53c49018bc7008e1f8ca188cb6893f2f1435f8bb28093011c01480490b6a0f542a382f3093e15a42da8225146915a6512909b146a0254457933f11cd151e02380290092127c14a8a3f11964a845228887094e1ff45128d4f2006283224fc04905db011c014801d0bf9012602482f3149d06fe1f68cba8093011c0df8048844b175c1f689ae837f400c1768a4e8093011c014801d2bfe000c3f4801d0006011c0148cdf1a3a293c4828772808f011c0248b10808f012402382250b1e06fc53283f593d62c840fc898524fe2d448b38b56844b06fc024804f218a25843f240478092011c112858f13d62c840fc8b5f0b6a26141ea8b5112c2000c5a583afa92a211c80e8940844b012402790c5044a2d4443993c9167e2ccc2738ff121f206fa112c04f037a4314024902f10a21ff40df90e1166624145d241bf96be01260df82250a8e012462a83af000600748b38a8a875f) (ReplayFast.packedGroup 6 0x77a0e8c01d077e10fc20881c111ea400c027800327922414abe94cf15de110c10b95a50ec20fd41b088f520060f9c20982f703a211040888155240a420c94982ae88830f9c47c87d305590fd647a83e7183a49445fc83c118550bde00e815f05ee01dc0d7905f01fa2e9c5c78b83177e16fc96643bf887e070447a804f00064f1c9d28c3b077e0fd44584411838223d40278003278e10fc14881110822013c6228002887f013c2c48002834f057c0d3805d039a168cb104411802a0fd606a8bd686533adc3a48ebc85ef113403b8dc2852329cc1f381cd0392330c77341dfa37a01aa0e8c3e70b4614140e886fe83831d9408ec5c9009e000c20e8762821b1c6c353954a81834c6c13f404f803a013c98d81de809f0704060810d009e400c94080fd279232645ee8c890ad60ca4a90404f809e070408683e1261a1d7c060811d170e32640f7cc79192e2f743388a16823b013c0e0810d07c20fe49408111023a497c98693c90ebe14dc141890520d606a40d289330fe21fac83c91f31d0104fe64a8b1f190e2e1462e86710d75043606081c1009e04fc2f681ef0ec62c8464c83ef0a6e0a440868522852350ec644413f81820a4417b813e876b1644a3842f799322dbc63c413f8522030409f429183821d8c02890c114e607042c884f500ee54f4031906883df03046364149963e2bcc58a9275162504fe6358c6118c649d45e740ed8bc6261a060c0c12792013c0e0928101fa240c076813f07aa1c3406f8cab16a20b641b487db205104fe0f78b5e81db4a0407e83e1261a4f243af891d07261c7409f870d01be346c5dc80ed180904fe6958bc71a3a0bdc60940c18ec6030402781c1076a05241fa870d06f604fc86089f321aa2c9c1488b02827f0dec208869d0bda04fc1f591a7180a1e0c677413f97ca04fc6514411964e469c5a843f583820fd42c68b5f09ea476a1faccb7082234720a4c3b50a6e1d8c060873302920fbc1bd8537133e3634b048ebf0b7e32ac4b18cf4876b030443781218a6e04563998ebe81830fd40e08763253610fc06090c1021a045459f8b0324ea2d2a08ac3ef06f6363448d85bf0fe615d480893f8821b163409085c90229030621f81c1076a1c341bd929b0da617245a884fb01be15ac2dd93a3282a03f4086888111061c9c43481cd0fbe20a43bd87cf012a0f9c28a8753160604fc06087c4876b0fbc02781c10e3a10fc1bd85c91b1a58244b685bf072a33bc4a78c05119e0ed221fc1c125362d7c1bd85dd01c2343a1fac7630382337c1fa90c117da332493a8963197d0fd638683d5009e4a6c2e483f519a22fb406f928d01fa22044418869039a1f7c3e7809507760ef40608b9f072a49946b0912e822b24e408a85a72b5105261e485dd0291104651d92c311210fd61f381cd01fa037c66843af803a2f0217cc01d16b10bde388856b05f10a461ea8291081104fe34d80a1209e4bda080c01d181d013e09f82f72636306417b813f009e4f24481931b120a0402027c2f7263604fc027929b07ea0ebc20881210585104664491a718bd0fd609f82f726363262027c2f7263604fc02783af079e10421d7c2f7027e0eba027c3f505ee4c6c09f804e82032c84a4987b310620404644404f98d62c7c62e836f009d10460238b2087eb0bdc09f83af07ea0bdc98d813f164245e402343f585ee04fc861809500a2057498d8b210bba030ca4993fb0f6a0d843c680e300da0f462c881b4875f4c6c63643598ad60ca49d143338ad60ca688a851685ef04fc176c27f057b0074649404f8e520ccc027427f803a077a09fc13f05da1a9413f81c125360b0c07e812105790bce60086950d262fc2176c6a50382240c09f82c30242334209fc6a5038209fc09f82c38b92178c43488ab03990af61ea870d112632aa14ac01d19650706a6e81c084ff3154352823b0bc6263c352823b052a0af41f683c92536178c6098cb719f609fc16c8d0f0bb612244de8d1d09f616e48e442bd8b924a6c1f390c1039a0ba438e85370e6632dc68e837b0e5215ac3888fe703523ef214ac23b0d4a4a6c29b8733120626c211dc01d1a5108963f99011295904569948411024204543f6815d035e016c78841c1804a00740e041f9803a03140618c3c838314dc4828ff2828f0074aa0413f81fa037e27d856b11b902662b5851680df0074628404f87da48bca4940478bba47ea014c01d1a11009666c801d865200a400e8025149500a60378029008e007450e80df193100a602380250052007454b8c6d143a16dc1e681f91906175c2709349115e4b1c5ee884719121aa43d292170381011e023804f00de007464c80990449011e03785b70052013c00e8c6d079a320c45788470f4a5934a58809518f21aa464c804728da3222023c4d9138500a60148047027e00740128a97192e28749ed8bdd01bf43142b882248053270c2ea80470052013c1ef813f0b6a00740128a97192e41cc275966a808f011c00e8c9718da26b450e40479386175409f85b5008e00740128029152e325c63680df09d6265c489889b18f217cc3468b2107d6211c62f87a5203a04540ac82570d82214c07e80950e0656bca9d85a906b104fe00e8c9880df009400e8a96808f00740128c89152e325c275917d19310076023813f028e00742bd859b0ade4314001823b22ce01ba11dc025136e))) (q (q (ReplayFast.packedGroup 6 0x5a9c5d448bf8d2a1a4c5b1469b99f22da434d8bc2917b0ff47fa48b1814202742db46b7851e1ada457c8a30086408a40bcc97020a205a18bc397062d22ae2bf89c52bc24aba452c02507da01ba328c1070ca11126287844891370fd4a588574912b0f344be935c896b347425a8ade91273f544498fb90db63eca449cfd511261b647d848938dae3f5235fc6bf19f1209e4138cdc91233bcc6ac81871cc922262d1921c910b0e1c80746ab8d5623da43ec3e31ebd21ce18f82db074d218e1b59173143121864a18f9a90bf14e429d8e8e8ad304d42b44855aa1a337a428c73310973afc424cc11177906360c88e6082ff4394424817f031a3982424cd53030634fa423c45700ce4d52422c5bb13411afe61b86bf19cd209e4138c2e8b4b1694830483d9dce4c6240ec3812bed206e08383ac902f325c0848aca902313f42828136800b1774002480f8d7e329a403c86f19ad1fc668389ff1a1d1fbe2a98c670b5919ae1fd83df082e19ac5ba47e9879a3d823f2c3ef202d1f762b687dc8a33146497247dd86f2042476b47dba8a241d411f47d785e6300a3e2c6d91cc91e163a891fe8ebb170c3ae4783a06e4e223c0c4e92bad063e6c28db1031e36f230dc60721b9062e30d8d3f0316389a160c781058206440c78d348f03350473f818d1c551b7e86789a48d6f3f9404e8aba86cb27a435b869706c91ade9188cf88bcb29f434a8ab88b3b482457b86951679007e00f8b3a865b2a0456d8ab682d3240c35b83e107f605a42f281e519d607249e3859d03aa257449588db26b20a5411d86a717960af4804832d28420ebc03886270fc6358c03746b782d2240c2ce85ef8aea0404014927504750cb636f808d232d093e01a803324a5088e18588ce82d31e14001804f07f6240c1f08169224e0cb40f285a1100e00ec35b82230bde3ba4310870728321e0408b9177058e1d0c38e905f0f0617a2111c003009e05a489383fb03ca16844038087065a240c06989cb00c225144b78b5300760af411d83af04461c34aa4956d049d088e2fe83af044615cc876963a84470af411d8223075d1ade481876082d3000c02783fb07c205a43e295110b42201c8b4803b0d6e02241e291eb082d1f16001804f02c605a440781d5120623fc93487828f0b240c15547838b262b443a18fbe8f030fec1f0878103ca03dc1e2478187f60f842d087c122d11dee1ef94b28ef319f413c4773877654023b6c2632459112622490970af91da6777853b1db5091e6a48ea32ca6091c74a956f2ada58b4af64759879a51ba00ec01d2b25075600e81d4888f00742234753803a29023a1c01d2b491c9e00e95c28e4300745034705803a2c2a2bec01d0af91b1600e8a388d77007468a46a7803a345a350c01d1a3d1a7600e8d208d07007458d4681803a286a328c01d1909185600e8c688c0b007464845fd803a29222fac01d13a917ce00e8a468be3007460645ed803a2fea2f5c01d17e917a600e89f88bb300745c145d7803a2d9a2eac01d1735172e00e8bbe8b73007455445b7803a2ad22dac01d152516ce00e8ac88b63007453a44ed803a13b22cdc01d1581165e00e8ca48b1f00745d74583803a2d122bdc01d18fd15de00e8d268aeb007467b457194ca2b54b3889da8adf3d1c79082451f6915a61d48615085238c2298c58b0a611526033805908fd151e23f86010901148e06586b684e7120c2b7847e840f09ccace82070a460f7c3b142e3819625c2103d59d0dca0ff413982832b3a151c0fa90e707be4ecc17190471eb208a4158820700220064065867d0a920e5413485690ae23c440b9876519d213d48c1871c8ae31cac37591af090515a681885690e5646bc375847f0eca15be2c592408ad30b8c788856902e61c74674456985c63c44898922b02e515267ac959d04e6151c0fa83fd05c6081c0088019019608a44f28e03280a05ca103c2730562081cace854703ea0b8c7ac82290ad21524701456984e60ac4ace82690dd650aa2a4c6b720a5151e35395b084e73d64043827307ce151c2a482090091151e13983e70e0e1d8a139c54707be09cc3b142a5810e561a139c547054a3d6404382292b0e09ca2a3cf59010e0a0c2a38549055e00f405a45498d4e01222a3d59d1eb208a4141808725ae565489995870eda081c8e6863304e9148e141868320b9145e73089a31bbd14562c285e10a8913ae0fa84e792a60b42270c5dd028615b43628e150e7e3b5226fc5e31fb64d9c48644d98c66473225ac3cd236a4412255c4ab14ce028453644ab813a4e1a253c3b924250da600e8cb306d2324a155c01d1fe501d6028804f07360aac08f800305ba4c1453980a50fa630cc03a81ac887f17249e8441180c6479a11ece5d047a3afa1fac01d15b10896112892883c7078c58b870b163d078e38681e2877f3ad43a38eb68603177c070429185222c643a18fb50e8a3fa2148c703107a1d0c7f1874b1f6d077e00e8aec83a300747a78f511e9238f4224850f214901460e088f5009e000c9e383e700a20a0c1fc930d120a463c0528c33087e27640ef81d10dca41c4157829106020f120efc3f90dfe41ec3b090711bd1074630586130d4101460e088f5009e000c9e381d10b0e01440af92b703bd0bde17b8bb70e1a2e0217bc70b0e222e120efc04f0006057c0098011188a113403b8bf901aa) (ReplayFast.packedGroup 6 0x1a0e2e293610c2b17842358459111215722c1d619223e0e822bdcda31b0e14ec6cf45398a7614e4748411d823a009217cc6b306ca1adc6d34025834606ac0d28361028e0e3c1c9807d03820be49ac86cf0006169c88f89670b060fd415e88a51b36009420386a70fea21d444d42f986c2051c1c783930382160c17c86150d060fbc2bd840685f3051c1c982f900490dde3b48e6285f30ebc17c83ef06ee1fcc80894ad0051051e4328399023e483474a8399028e218e9e481df8e3a1d0c75e414784760e6408f83af00da04040fe85b5013a051c0ef9480828f047c0d193c7224e477c0a388628203047c080486584fe0e82431d18d1b551dc62ef89188d131dc434444eda1ae13b241ec16905f11e162c3883c89bf0e3c3c2412b8256137a351c3f90d451b8e1418fee8b7f1784455431787ba0c5a2a9c5bf121114660be8db88a130e3c28c42e385c638fa26cc6e309b10fc6b4283f08707154c284427789d209da1bcc24315f104964b181248277001c09d436d87060de41b68b7886d70dac43189f490bf17244348035205520662c5888910e91f5600990768f9b37d4af28dc88b6716ec2e185b28f933d347638f528ee3217c74585431fc508f611e88f08def3f3c7e48e870ac214f400146899d0a3f0c29e8fcc86bb1a242d642c5858a0d7457042c5818603145b842998b3a0a642718a348533075427781d520062834527829913fa1d7c526869524be0f640b482c529c23dac50e870d21763dba162c9eb012a285497c87c90faa0b1451a429983aa400c506925f0532025494080fd07c2090c37b8a1d28b21f340fe86951d3213cc52646f7a50204b451f85bb03aa400c506870b0b3a1a544ce429983aa400c1f092810b3a28d45118a0d09c6293c34a9137142a1c1c4fe92b90532219450e901d025a548451f459d8ebe2932257c4af1425007e2ce801e8d6f3f9435b44b9955e1cac37b9337091e059a208c9970c0509767b68999119506468a0918081631d9c97184c30abe12348b2407588a61164a15819126de011433480690c8a0974043801500ea02c4a1f841109661dc485944118a0a141c2088818816301149b7819104ba01d425c8069010e02c446f916080eb075439b8075226526667b686d90db63e124cbc66900d21784859425d88b2114ca9e4191a6de09740c88eac88ab3d3c0c38e6e8323114c22c953d08aa265c0c88eb4932f265c22984592855265e22a936f04ba11646b393f1001a34fa35bc6b717ed19464eb8650932724a46a042bf857e313243bc7330521062e02c94ed10ee05ca0c1c1b71ace07520c0c1830302062a2eac1af0ba926361b9900b1b7125564aa8eb6924b249499d418983122ab2426c84d1d5d0b062b983870331060e1608d770306061c69d4823884209ea0c4c10719a106060c08189030a34f2276d0af235e0b2a000c4ed088e208c000939a93131b4c1769551117d261e2b9903a8af71fcc80894ad0af52616082810717a925f638590f492e31b9c8f3848292db479c8a490b292d70dcc7564885a83620340594337866e07ca30fc61f05610dce4428389070a0dcc50f4885910a58724b4c06723cd258656885fc92bf023c5dd48db84fe236a4aecbdf1add255675986d91d75254e2668edc92935654ad1492f87e652ea47ccd252b75001620687f303e2170c83687f50f4a404475480050fc923d61c689488dbb1a5c27486dc8d8b0ea483e46519fca2a322facfe5156202745f845d582fe07521b8c37118ad0df62ea838306fa18522eac5d506f2176200ec01d0bea1a0408586c4803b007432885b48aaf14ec76f426384c6155c0aa88f50096019447c8955002923e647a942b010e54f22abc345009623d424182630aa2155c242806511f2432c49784390966254c0b2816b0c4228ba4a9c34500ca05c488d80da925f23d41a2806512a625748c38171003224ba4aec8f50096098c47c834500ca25748654953809623d41318485068a019447c823f2196254c4aecc4912ab470ca15462f89261a1c317495384ba0d1403281712236036cb2f83e713c250749b8492f816a50aa47cc8f504c6012ca9a48f58346474c02592570ed91ef638e874084c742bc025826309051a76032839d082a54448f590d284c70d140d182632a9e5b7a1b4c08300ba11ea0d6c5cb06fe181208fc11f2d2a06fa0d3c3df2ae247c4319892e823f23d49e483df00a2013c08f93050732000c05292211866005456981ad1812069a0dfc765037e0fd41b482ed0bfa17b6aa8823a86d34f1c15541bf87ea0be414a85ed04fe0af43de86a7133e1a7416c83d306d21c9ca06802903b652ec3d881bf0ae917b606280288b1f0f746cb41df83be03142c7857b03fa17b2382c8f9192d16e62c381ae8b07160c30a83cd0b69160e1e483d30b7107e606a8dd503f21c14063858291371e9444d495189e20204ac048b181220f122f5c0b91b123f9445885ea915342544544943811e146a4a0c105013a38bc8e78d8890430f0ca35409385124d7c04982cb20f241ec410493d86ca0bba497d383002d24a6479913e92473bf47c486d71ee1244e23882909223248c5ab49078e222b32481c60b2da123fe49d884291f31c343888d1891ef0b2c7fb82ce91cf5b6474b48dd8dce1d8246dc2bd06fe0eba465cf7d0dae3dfa45fc23b0ebe34aa34dc69b117e)) (q (ReplayFast.packedGroup 6 0x283404e884101ce0a6c13e806d04aa07ec4fe827b0d3a0b322cdc5fd149e1d7c52683fb0bc624acb5f86950b622832066c5fd0ebe293414c89db149e0f6c2e183fb0bc624ac7d68a15146a20e4a4380d309c644dc810808d141a1a341ef82b2815307542fe8a4f0532276c1ef909920e6025405780a90f621b043d6888710a613c42cd89eb1f5a5afc47780cd0b6311cc8f5906a8b37278ca098a3489e3293c48b870d14390b261dc9198821b132c2668e04805301bc759802909ba15d2037c4f509e223c4484891b03aa17bc086823b00de515413f89890b6a16c42cd85b707aa1c34038940725821e22086c23b03aa09fc2f583df050606fc4c482c90b6a043474645ef921217bc375890902d213d40fc491b921213d408f827f09e2218c2f548f191e217be27884f50bdd246692996b1026d23c627a84f11212246410381bf0dd71bac478491989ea24241ef814b055607e437789ee921313d43b248f182d20fe414193950dde4262468c4752a8d232e07c950291570ff41418dd88c3f187c26044b78b8a256c811404987c64f2c024437186e212dc29e85431c1912de25b8dca914b0bac72943719c1e387c29d8dce86cf0dac1b88b8906ce2dea1b8d17306e1226e036953c911b2e645358ae5173a2e245cb83db125d220671195291b7d219643287450e7a381a432ce250e963822430cebf20b63b2c3a28ef4909b446c09c404f809e000a3efc0d52bd914261f185088f2f0a2414180b28ed31bf439747358b0e424a37bc5c509fa4abc4af85ac8d5b1ca465a469981020092344c0d501a6017cb5f468389960002311c8fd150918364948ebe8b47041c0de458383fa1a622b5c69517fd14e648f85391f22150c7d745398a76218222ac4551a950da61b48484894f06048fc8484881748448f1938f214d0f662b98d8e86672b7c3118c12837b0ccc94641ab821e49e4a0b847e83470f6c1ec8a84827f13bc880411d8dea421a012c025023a1d7c1cc81a503460e4c0d5817d027e06f429b86830c2a1c1438e83d315de1e5c7bc8e431eba11247c043d38ac2117c3c241bd8356068c012811d034a04fc8ef81bd0782087611e8002837b1d7c1cc81a30356000c382871d037a1bdc2328740837b14e44c88fe6827f04740de8671081604fc1cc81a3035608748ef80030e3a0a0477a8e790a7a3e2a10ec025023a01dc03e839903460e4c0d5875b07a622243c288eb15de119410e43d3823a06ac0d18399072601dc3ad807d08be11dc2b08aef043b085c88441bd834a009408e928114f2068c012811d2d7e2bc409f811d07260d841e98bc7172a414416c888125b2267caae87df1772000c0de8baa827f009408e875f0732325c09f8671170d04fe08e802507321d7c64b811d0732068c01296bf072606ac0d2806d0da6102c10e84a7027e15ac8ef8aef0a2a185449287310c3241ec356825c8ad7477c22f84ef03560e4c0d1807700fa0e640d292810bc223ac4358413082a141437f8db7101628440448651118a370209fc6d3081604741cc81a3004a0e4c0d58361027e117c3448561191d04feb5f878500061c7409f856b0e163f82253c6d308ca11c423b888911d6000c39a8bea8817047401281a30356069434191df0782000c344847108ee47d21e0c45f08b247d210ecb1718b2443463d414d878255cc253411d843a1d8c0a6811d004a068c0d581a506c213d44448583101618342d1828923ca1da41c7884d0b8e102c28987032a520bfc1848ebf0f0a0f14403898307d2481c7858b3c909b06940d5814d043a00943b1860d09ea22248f28769071e068c20e80030e663afc11e846516691da638e851316a118360d580250ec613d4444807d043a05340d181a508b21854001823d12061ccc8a0838f11a225fc3b445a3829a08740d281a3035600943b184f5111201dc08e83610c1a168c1c7884d1686180c0f1871d0b5e144c5968b4f1fe22652426c5a10a5a03540f1871d1bca144c4a6460d89ea206443245a389ea22242d185a10bc214b444645a386c22d0c426840b94ba2cb43068b22843b1d8c08e8025034606ac0d283610bc64a6c82281e5127202fc02b83e908020ed45a185a3111a45fc30a87252a52144c6688c47159e0f3420587f3116a328410e8ba2911b000c3998c4d1d7e08f4403898308b242cc45a960b19de144e719851290cb03546ea884d129918361f583cd0c1a1fd480e9207166e2cf23b4c1e30aaf3bd42ab8e66829b047401281a3035606941b0806d0ed2000c2ee886509ea22242c1880b111a05341808d0e829b05341f7891b0fe61fd480887a5295a4fdc05f8ac50b4a481c3c786c10d1a02549538937186d223627a8aad1992337c0628875290232fc5f680a90d524a9a432c11d10ca2ab40d5811d0ed2219456e81a307de000c1b0840f06021fcc808888d27d1219643283cd03561da400185dd03460d84887904b0fe64044a568d0d111b000c44d8ebf111a240c5d9919d0ce20dda44dc53d1d6921964328cdc911b117c22c8465233d21963b48003034606ac5cf8865047a3afc23286711dde14f47314865973e1da403e91930e66240c1c78217233a44223b4c11d004a0d843b4851500da219465f8cc910eb027c06284dd01ca1e1c3c490110f4a35d4a09486587de145488792070fe64044a568ce68ed32ab4353c88d2989) (q (ReplayFast.packedGroup 6 0x3a546c08d9504aa558c6d240ad81de0a52028d41321fe165a014d31b00a1007600e83ff005204ac4bd9359077a040411482e309da01bc33e807f12e609cc13a40299a1e00a49ac80e2805300a40a58159035a193404e80ad17ed06b60568ab882b302b463b40298052337a071c0030052052c00e85e307fe3f9426e80e318d62aac2b985c111b2535468840e382963f9464c864d15bd02b600e84f302b2038c17180ad10d200d4a1541599932052c1c3840f0fea1e94199414b803a4a6c0544101803a178c1ff929b283e0b0c5a195ba81c700742f183ff03ca058c4958fdb253624e43f6864b0eb900a63af801d8eca1d8408087610eca0ffc0ac811f278e00741c880e304fe05a4014814b1d5a152c44f86f112064564194401d81c609fc3b28169003a0ffc0d68159023e0e4c3b080292baa152c74a86f12db20eba0d6c7610eca04060b483f5131202a2071c27f0eca05a41fa801d0d1a038c08081ad047606ec0ed85e88377079c33741ad8eca1d84071827f02d20fd400e839300523ab437787af0359040613f876502d20a3c08f81bb03ce109c0808d89129238ba080c76502d20fd404f857481c71d940b483f501c604040dd89890ec104063b280e3020106ee0ea84270e41038e3b283910d1a05a41fa83ff07ae027425f80a902b2078405f80e30fa20a6c0fd87e11b1208bc114895881c71eac3bf81bb293a038a25fc76502d20fd413f82ed088f05f4147894080a717b41fa401d8ec214cc25f805326b20072029c3ff269e111c0278052888f52843b2405387ea173c2d981590da60ffc3b2811f0d9e1f842e990af0e3a1d0c429887b000600a47b28e79092a1504029883700de152c7b786ed0992111c7c045cf8eca05a41fa85cf0be2047c4c485f28b9f1d940b483f5013a1d94934816907ea4d6435086bb0e3e18122c9c591015100763a1859312c200721aec5b506b914661ee839720120814b32856322850dc6968837083fb1a040fe8720825705a40958764897f05a43b2412b82d207040b4812b12f60db61d3896a82570db40b483e5025602b44bb839f12d504ae1b684ef07ca0db484083b90bc60794078812b22aa0ef437590030b9e145425f436d8d8a0db413f836d22a214640b4896a8a330db48a886b089ef01bc27b436d83aa05a41b6839f06fb1464756436d83aa0df41b680710dd6178c0b492630ce62d0c1d485190e3a1e0a1b6c6eb1a910d9e1b683668f3701c41d7478385ee3b2a339c6b31a923ae4038869a86fb05a40ea837d0ce51d7692e83b90bc617245f08869121a250c815412ba1c6147409544bf898212fc24688c128ce1fac23f46eb8dd60164218938d10d11bae2f1904503ca015c1dc94208d8b05a40e046b182d20e9a0f3c1e707e905ce96b959502e51ab670f873f1c391a8ea2f8c3e8d3b133c2658dda8d2321cc1d44623a03a4bdc311466bac3659c22f7c451215e0d5a2c1cc6d19ae2fb4556858319a117964838a948b6f17848d193a911d516d645885ac8b631a6c177459d890a42f40c1459b8e663afc6af88488a471ab469144f1959e2b7c4228a78865b0cb454286970bc91026083810914a90f2e566810506f7321c0838a948417116c4c341e7820a0bb200ec71d003a04d472a41db8d021c840ea824303fa575474a416b82ea506c1fd85e3283d033624688c081930a0c1fe900b0d2102be1fc828307be451400b93952bd6417415683051a6502a607380c9019a27ac0548a250bfa293c0b58a0d03b6079c50e9151071a276c2e194911ffe216c381870b142a02bc51f820b0a45079e0b58a0d0152293c06689eb01ce0ffc2fe85e3144a07541bd906d0e1a103c4ed87f5203a079449593a32216452c0b18a3f0d1a29343f684f30d61076e0548a2513fa0e140b58a0d149e039c06689eb03aa17f42e394a50fea1e949ef89db22a2233c3628a1c82d702a452780e7144a17f40ea900313b641b450e88f513fa52943fa87a5203a095c36093a301fa02549268a3e81cf288c0548a2507d60dbc2fe81d509de03344f585e30152289452783cf08121fd480e93a30e4628fa064c0e70bfa03344f585e3015228940ea816b141a400c4ed83cd1c7e079c50a83ff22221fd480e81db149a13cc52789d3274603220edc0cd13d617f471f8a150da628d441c80d7018e378a0b5ca4f015228941e585fd019a27ac2f181d50b8e38fc82281e722aa28541ff911114461fd43cd901d13b64e8c5f08203014e28fc51a816b27da031c415873307463822073c5fd019a27ac2f180a9144a079c1ff836f1445033652780a9144a0f3c7f596328193460c51f40af815228941b0837b070a0dbc50e89fd13be288a054c0a9141a28d42fe80af13d6166c2ce40af8bfa075428a80e68153032405780a8819303344f585fd0ebe032452640af815e03344f581d50d52293405780c981ae285451a80c903a620e406a8df8815f1a3405781db13d502be14183df03aa039c62480af0cd60ab20edc1d50bfa293c14c89db271221ec808828307b60f7c51a85df018a076c59281d70762278c04a813d122e13c43518235055a287400b81fb0cbe1d741b0835a8b3717f414c89db09c6031404e913d149d039e2fe829913b6293c3af8a4d1f5a033451a84e30b361e0c33683db0b86408435c938911061f3c3c680bf07f6178c49596bf0b62) (ReplayFast.packedGroup 6 0x4dc03a88a284c301440078229057a08240fb876f0c3217844a785c919c5095602886190bc2253c1f385c92d36338c3e941f780a20824007822b0452334c01483e7025217240fb81cd00a2178486382aa83ef014410482bd001e08ac669802907ce15fc0fb871d2b321f4c09b969a841301448618051001e0af416c8129045200a40ba894f03aa08ac66980f307ce17243e9820904aa0e8c0c9425580a208a43b684f508220952104c2e503ef08b40fb937104c2082402881f50c021bca172c50705ca1c0429280fa85b308a439942bd81e61d8a157d2cb00a10aae408855e801f0144014800f01e60e8c24e8eac8537078c1d68c64850b0d9c1b5427f8dca56e212ac49d039d093e02883e7259508ee2c2805083fb000c3998f5702ea24a473741cf800605d43998538801f01441f385c9001e07320c9c185050904468618050801f0444028800f0156430a052ca9100a1003e028802901e60ea402883e70b92073c052828307fa439c01482cd0596003c1ad835505c2032449680630b7e4702079c05107ce0a0c940875f20d6400c079896f0326566c83c91cd246e0aba0c9c3e7050603cc19f906a81e701440949003250203f4835836101e62d7c5908b3f09422c9a079c05101e641ac01483a506c20fe492f8095250203f480182990ebe0a0c0fe88ad017e08ec0c9889918bd064e0c98ca3196a13a4ac8944901c908ee64c8193196d07f6028925f014a0fe494083e705061f0412a419382820b640c9832f0f3107e63a28efc83bf0fdc8069202837f36dc8f6414785ae55ac6aa411f84ea42b4241405392ea3d32028c7650ec2014c0a38051023e17ac13f895103bd051e3b2805300a206fc1c9832880a701442fe805305d901463b2816900a207e2056c0d51ba901463b283e102d244ac13f8051223657ac0568919225e015c031805f028e1d9413f802304760af43868d5a828f1d9413f871d0b9a45a4292814705360aaa0a3c7650e3a17348b4852912de07f423e40ad8eca008c9e4839d07261d0c38e81471ae501463b2827f10c61d843b283f904fe0f848958051067222b426d83a480a317f43b0876507f209fc1f0912b07ea5034037953d049e1db416782cb0dce09f41bc83af12de08ec15e872700a202b43d843f5907a1d921e8c5cd0592499457d81cc866701bca9e41cb839607341f381788653236c75642e38f8204c4020803b0ee50a1669f93c308a9080e0ce88d082df15cc7304111a006081a011c11112de03cc011804f0f3602a2088c16901e6008c02781750ea63962011c0f304fe008c2c080f303bd008e079806d07c205a40888203050a05f41718707072258b46b3818502de008c13f860f2b750b8e142807101e60eba161c06321390a3e138827900824c72142c11100da0a140544203822203cc036926912de07f4a9e411181e605a40888203279209fc0ef420380da13dc101828f01aa41ac057942b225e113446e8482851f13dc44d420389ee0754036942b2cbe51840b882a082230f84147811123de05a41618203218e019c079806d086a1e4c23e42c381e609fa147c0f304fe47bc84d80f3051d0a8675a81871cb10a3e053828f0e3a04cc226829bab8e1582147cebd287a1d0a088c0f32792131c0ef40f380da0f8492f92810b9200ec079829900524c6c02793190c0217ec1428111082613bc139d0ef28860224139411181e60a64036804f0b924c6430082850bf61d7c92f9281007600a408893c926360f840da815f1866080c04486b30e3a00ec877806d04e60fe40e380d71d7a140c1c185510d160a6c221801b0432120432e8e9510460a3c17b429b80da181c865804d0cf6487c17b8e95051f094475242738dfe16b2079c5c9051e161428a841d0bc209cc038817d24be4a0401d8169053603cc0c290c7229e3ad4a3085190af22ee214dc17d1d6a061c72c90c7052b00443f7865281e70a3c2c285c90bc2104c28a827302fa497c940803b00da0f84079830f05fa0a5475a93791d790a5625287310df60d72079c137102203cc1ae428f84e605f40b481750e66000c75f89291cb109ce038925f250200ec1f0816907ee09cc2c585850006105c0be839107161c7417b914f15e2050c73342739b260e2c1c885c900e205f492f9281007601b41f08295051e46042f0841d102209cc75e82f70a56114c957834913890a56940925f02d213bc053953d01a22ce40318a5e851f000c2b98eb4831b15cc001418580da11540c2818c850b013c1c9887884e700ec38e851f04e643bc2d64273850a2a9a0fec1fd00de09cc037936a84e715dc2e585d90e1a269c2eb41fd87ee241413981fd07c249440ef9003277e5ac40ea82a120de3864907847508be158410e427383fa49440ef9003277e07540388d4908ee1db488441fd80de15dc13981fd0ce201c475b84771a9109ce1f0841a84ab334c1158014845f45149c088ac8407426c8f78203014e03c48a7801502be013a0f3c08f010e42aa0f2c63d15cd076e6f386c08377141447541ad82c201bc2c481ad06b61bcc8d9883e835b05841ad872d253616240d686d10c1242a406a92d11b7d06b62f084fd0b8a4da436841598ec205643b1858902c20f441e9808129ca1e520acc3930ec5052e0f1897d0bca052c64087111a01052e43a8cfa82033e4c2388f8c81df078c3858c3881c7))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c23b845f004a3c3c080835b05d60d34303845f0ac201bc0c880250c2a094c7c88f3304921d1c7cc91b31f2a4694799864f1cfa1894191832120f21b348e38f96869b0d6c22f81bb1016158401281b100de0e942a2847703222724a728289069a0adc32386b3123a1d8a15bc3130e39094e1ad845f04a60adc3a68f3a856f0d6c22f81bb1016158401281b1020206444e494e506a20a2415b820284a7094c312835b08be158403781010322086c32784ef0e9a0c8c741832120f2080c3668fc7236621648db8fc48c2b117c23b8eda856f0adc38e42eb86b6117c2f58503020211dc0c8802505d63f0c7c987190c031d2c7e544ef8bd6140c2b0907104a61d347e384ef17221d2436a8fc923663f12277c82f1d050bae1ad845f0bd6140c0808191004a1c6410185f11f21080e3a6860083230e941ad845509fa080c2f44101820211ac22a41018072040432284ef032104061d2835b08b211c40808f191e2e151496f87471e3504061d2835b08b210ac01282eb1f2204042a292df0be31d1c7cc42eb8c3a185423883a506b61164012846b0a8a17c42c892df033a05849d4831d1f96393c1758f3c8c3b1d3430ac3a506b611642388fc30a8a4b7c300c7491f910bae17582452d7117fe05980b90116171a18ac3a510d50c364468ba9171609ec5d141238d3612ac6d341138ec60d6c0918465089a0a3408981af02b60344a9e428d86b61b9c33c83a50a8a048c232865b001a16cc146801b062a02340d7855911c20c342ff43158246196c33c800d06b61b9c146801b08ca0e942a285b3036e06d42ac88e1062a17fa24dc2b1093610945fb4123824611c4301803f2855048e1d2835b0b22156c3008aef08aa0e941ad85910ab644a432c81230c02003439886fd0c2a11f4012831d06360f8c92a461587364f9c49a412386b60e9409185910aba067423e86038c6e0642300c35b02c216442f5456389c633e226cc8650d5a3802183c25520b109ee1f5883a84f313f42f441a984f201d413d41a58bea1c44328400d835218041ad84c904aa0694302845503520c1c376847d0c66076444785630d6613642c8858d0b6606d4006860320d61d8a301c35b08fa06d40aa85d9111e163485680d5261601ec5fc400d82aa0e94006803b038e0aa405a94fd2cca4d7c85641a5899211540d4830706b612140d2819d0b4a46cc0f2c35b107d06a62648255035218140f2835b08aa06a434c91b3009907960d4869906b606c4264825508aa079430186058dda36dc04091ec8c0711ec2ac8290835306a422a941d285506a61ad81b70992095424286ed1b6e06a2300c4c908aa0d6c34c819f0b4a47a418381a909090c1e02190da83534e14376839d0ec502361c781a90b220e6c0cf83a50aba1134089830b02460c1c0d285a523d215143988aef032212149c2808c8bff50ac05c8089200902362d9808d275a17f605c942a811b50a4046808901b517ee2bb931f0a0d0afe16783a5057d17e62b1887683cf126c5fb405183ce01420ddc1bb00a106b60d68050805300a402845b78b6e01422f9c62300a116e62dc80508b27164c02845f18c2a01421e0c3c100a117b6b56805087a70f4c028440b881601422f5c8eb00a104fe09f80508bd3479402845e38dee01420b5c16b00a1178634480508bb31cd402844b7896e01422ebd26300a1173e4cb80508b9b206402845158a2a014214cc29900a1172e42f80508317062c02845c9a14e01422e3d1e300a117164bf80508b7f22bc02845b38c3a01422d2c78500a1165e8a88050832306440284591911201422c6c5a500a1162e5448050876b0ed4028443f887e01422a3c54700a114c6298805081db03b402845899686014220ec41d00a1161e4c780508b0b24e4028458192ee01422bfc8fd00a115de48780508a8b15140284575a30201422b2d2a700a10ad615a80508a9749f40284541a49a014229cc9c500a114ce48580508a4b3bdc028451b9c7e0142283c8a300a11416b6d805089ef408c02844f5a5020142279d6bf00a113beb67805089b73eb402844c9a6320142263d25d00a112fe92f8050894b3f6c02844a1a536014224ed04500a111d6434805088ab460c0284441a2f60142213d14100a1106e8b58050882344d402843f58e4601421d7d0ab00a10e962f08050873f17e402843798afe01421b5c58d00a10d9e2c5805086b7161c02843398b8a0142197c59100a10ca62f1805085db1d7c02842e589de014216cc60300a10af63008050855717fc02842858bf60142130c5c900a109562e38050844f46bc85782ce80ab015432a8226849f01442e386570dbd08ae48080508413555c8d841f7992e29a45c28b7d14fe2dfa07ac5ad0a3603d2094c0510b920f9c0e6805104560f9c141812907fa1f04723412980a207dc01480f3075204a4104828500a200a40fe422b80a200a41278b3901e607dc0078233050a0e7c03482090252162c0e7420980a20f9c2e481cd00a2003c0148209000e01a40328b39102215fc475420980a2391c02881f7001e00a41f3800b0026141408c80f10412032411f420980a2178433386690ac907de028800f00521724669822904560af44a782090bc207dc3b7861904aa09842bf8ce3026d0986028800f045608a40948029057a08240fb876f04aa431c281822d234a334c47582610882) (ReplayFast.packedGroup 6 0x1403b82ed1666011c3d19011000a0bb4a098cc8808f001417681c1008e2ab40adc00505da4f7c66f404780ee0bb4599825505da06840e0806f0bba2ab46648bed28261aa43d88cdf0d820254a3684c319a2121c4c5400585da070486881a102b6011c00281a8808f08e41f781a105da070420680470fe62a2c808940527d62a8a11cc2ed038208e453c83850d4d08e61f781a1000a2f1c1c284070fe64044a568d0e835306843f280c51a1d00161f7943b0009056e03b82ed038201bc6dd815b14ca2bc45af8385081e1fd43d2901d29624a3459f87af16a1056e176807700de0cbc040867d02b612140d481c1072a0e6c86a8a6516be55e4590407785da06840e0806f065e023419484a1076a16141fa87330b5e0a3414f808100ee01f407683f104723afc6268983122a201c42488b5112a545467780fd0e06144428996270c6e2b9a14fc28d076a16bc04684a10e660bb40e0832f036e03f41d0829f0a363afc4c18807112a31321d0c06f28550a3604684a100de068417683610d321ccc0e0942b1d7e02544c18915100e50cc36041a1811a000a0adc06f065e02045ed414b8562488cab6411383423afa046c06f065e115428a808d029606dc0da82030ab2044c24280430c820a42089c32f00de052c04681b7036a03c42c8815b0b1a11542d983a505da044c0e385208407120c23e80430c05052e037832f0b2202340ad851508aa16cc1d2807d020211142f5855b02c230cca948203051a01b40a58ebc82b717644c084450201023628a806f08aa0cbc34c815b0b4a023425083a115de121485f8442811b01bc19784550d32056c2dc808d0b220e9428a858d0b661484aca81c68a43036caf5884c82b7145403784550d320cbc0b083a1090a120c2ac815b238619043a0415b8d3201bc28a8455065e05841d08485090615640ad87410c8257ac06d43a180de0bb433e811307410d56399865f0e5e1bf41aa450f84c21072286c4dd0ac513be2918ebe89bf137c26e84e91a19137e67c84e319cd12a62d9804e88eb412405b84748343068472c449b82ea14940bb449988122d42224c10714a910ce07e82ae841b08347d2442f87f605d21bdc37b05d204241e543d38672046c4dd4253aad243a41cc825286a3092c135c2c51bc508461088adc81e703541a883df07f20a0c9ca80f304d647c4ab8426b85060fe4a9c91f1281d03cea7083f906a20a0c9ca8473223657ac079913320d609acaf1877b20f50d461ef80d521320a0caf586ed055a189c90d8871002d034603080d0869b0ea41538d4a864f035c43f88bc864b130424d432187fa23da189c3cd20950bae4be85e4856f412408c8f0c829b0ee40a642b58dda1302129c7c32c1509161d28586832302040c8820185da079403e8101088a0d6c1d285910aba0584101419188d6064434c807d00ee0404222835b074a06ec2f581b10556202c2d5828904021d6c61f8905095108061ad8699036211ac0c8807d048a2414100424586b6040422283f9278e06b4a974203874a0b642c8847b084e2bbc2ad41e581020404222835b074a11dc2c8855d0ab6058460f41ada5fa17aa080c081005d00de2dd8754805f0404101802f006e0d6c336847b089601f42c6800d0b8e16cc0c8802503ca3b0c3e48ec9093206b20f2c35b03ca1d3477141e586b619b423d844b00fa163400685c70b6606443a68ef109321b6c0d6ccf9004a0d6c026883f0ab242a438e91a50362190c18981e5035900de0178101004a0d6c760874d1d9d00be080802f006e3b420f2c35b004a06c44e4875129c900de1ad82030b220e94122803708ca07942ad424588ca0d6c1d282030b2204040c880250ab615747c68f15219a44a40ce8f391f820c7412282f6805f0d6c1d282030b1a040400685c70b2216cc0c8802500da01f401784650ab626042ae9129033a079418e814b1dbd0796ab6863902260bb48ce402f805e0d6c012847b04a649140f2425386b600940d8824d8ab20132017c35b00fa00342d98191004a094c01784a1272605643b1891d0bfe093435183130ea1093609c911b285d08061fe894b0a4204e2017c00d056e094c1ad847b0b1a171c2c88191004a14dc0be85b7005e156415a824d040214342be8833100610cc21780311e3d08062c685c70b2216dc15a8fa91e3a3d041228200856b3f647cf92bf1e7e3a241928b9117161a4c5c9424d85d6080415a824d1e0639ac24c832519f2138c64f42eb9f623ed424c9153112633e215ac201048a09342b7849922a633e436b8f4484030bac67c84e3174100be1ad85910b6e003415b83a505b2009429b817d1dce067415a82011c6e143c01742019f523c747a08fe31fbe091419388b6805f00bc2198805101220d43bb857d1f523c747a0824504010ade318862b1e3d0ad67cf8fd1257e3cfc7ee8e51064e143c5c642539dca0d6c01282ed08f6112c03e858d001a171c2c885b30322094c0ce83d3056a1cac0d694e5061a191c15b84df0e390c3600d81f514dd06b677f81ad09be252c09c42b5804a0644a9481e484a700941ad9393056a16dc12982eb89323be2129c2d70619083610688a48407117c23b82031db605f429b835b004a04040ce82530e9a3b62129cf8d1f223e4c2248e4484070d6c23b845f004a06c4129924504063e442f88f928407080c3008fc284a7)) (q (ReplayFast.packedGroup 6 0x14006804f07f20fec9d6927901aa02e40808122811300343998659001a00141c99203036e06d41ef835301c6240c33f404b8112012a071d269051d0226006804e8097196c006804b25ce06d2025c45d001a211c22b800508ba0e74129854b0b1a196c9c285c70732003412895f9216500a6491870520be2f12006c08906b6003419c812708aa13f422e8469041208ac37a8506801b012c077800d07260e6428a83a504c212fc1f084a90052104c139404b811200140068399073a1af40608089000a07940068399073a0e4c02580ef2ada1af428a93c70202417c05f80f3226606940718d2e80971974025823f2bf216e2077c005011200341ce83990d7a0e4c0f2835b278e001c07792612bd60304080804b0eb5040635e807b23e60b3a077c005011200341ce83990d7a069c060839d06b62ba40028089073207949e3824681830bdc75e407ba73a417c077874e801b022400281e50a2a0d6c9e381b7001a094c0df81550cb2197408080412bd60bbc060906b00f50406044835b02aa196432e80050a2a00340df81e504a6056490f810082b302241ad81550cb2001400681e504a64f1c83580f3039105560028089001a07941ad8253036a05849e3867f0c16055483580f30e6207220aac089001a001433f86390c160d6c0f281b502c21f6c28a81bf04a61cc4080c24b0b610306125869a80f7035c1a8824b06d500361ad8089000a07940da815502c2057c0db8515001a1acc014851920d604e4a8d807a801b0d6c044800503ca06d40aa81b70a2a003401483df0a3220b48a1400d811219ec002851506b607940da800d0706140c38c893c801b00341ad8089000a07940da8155036e14541d28101017200ec87780c1038d0406044835b001a11741158677000a07940db81b502aa058428a83a5097e1cc408086190926002409c94e1053d040615585ac801b001428a835b011207940db84df036a05541d285910b1a00341018559020205641b28fa103f23f4a0acc519038e4852080c00506b602240f281b502c214540db84df0b22080c32d81010ab200349e391f304a60bbc34d906b01e60b141b58e128203090c33f85b70c723592044c35b033e04041f0802904c20914a2184bf0112518427a819d286a009460e80c1049a4f1c1d2808102b21d6c97483f90e2a0b144404159800a05640b081908203067c012824d020211141ad8197036206ec01a835f0271065e0cf802504020d6c29b817d033a065c0e8424d820211141ad83a50672049c27e8e750bda0674543420188d60802012c39d0049067e1ad824d0732067c1c78ebd0e3a455c22a84fd08a608aa1c7c35b077d0dae35f8bc5093e1a4c62a419f86b6067c126839306d616e424085fb253e3af21b5c24d06b612041c9839d0732067c2fd82f7049a0e4c1ce835b0902468cb29419f849a0e741ad84810732067c2ac82790e3a00141b58ebd0e0a19c417b436b9f023e0c39e8f72849b14541ad81b506d60934240436b86b606dc8fc883e86bf54e414f430d959e347468d955d19dd0a7ea5086a4852f0a343998f771eaa1d147c4428d8e663afc13dc8b90e52148c4078c22824f0dac09395b501b2094406f83990f86290c13d846b07a609e414b969505190a5e1cc83dd21f60a36a5084ba84f70dac06f839914861f0c1ee812701b20944ada83390822132413d90fb2caa12ea13dc0df07320dac093833909920364128906b2d2a1ccc02942518baa1a640d842399b6e26ac35941979d6a1d3475b40df800a1d8a06cc2e50b99033e0678d031a1e036456293c902d20a6427a93ed169615cc07e8c8302860e0438683d5103a065c1d887a081b3036406f8a35016a343c68693db2d2a2ffa06fc0d91a1e55445f940d98a6e301a067c0cf194e49a46418d0f01be03f408584f51589033e29b832311a902d668780b505da001406780d9016a0014054823900de0ca41fa42399a0e0f3c68187f104f6168c6538597158902d606c806f000a115468780a91a060e1c13d80b526b2329a06cc2ed1991033e6838cc9146a343c7548b4a816b340c4538b4a80a70bb4197804f019e02d402f80d92a360ca4a5083fb0a8a105c1ef80b90d6650ac040920d02463a5426f8052816b033c027832f09b602d40db80f102f6019c032847d047209c49be81c884730bb419784db04a6072696884d8819f0cbc02640b582ea0cbc02c84bb0032033c04093a12bbe38e427a82ed1c4202d415f8544816b02d4a1741b38a060c3205bd0b905a24d7c1de80b7039106a680888c6834311e42a2415b800a02a20a9c00503aa164c2c24125899e37f206ec4cb09a237fa04ccad515be2b3c9968a96811b173c859806706bd01de06d84591c5a15ec06e87cc808f18c43df8634800b0bb403b80051666011c00282ed0342023404c82ed19bd02660e09647197e1b043d187ad2022221ca4993eb185e3274316885320a22fb4381850918d9023600282ed03822ab2023c00505da337c1768047000a06a40a983f3193a50145cf81a1199203140e08aad0bba0ec41d583b3065e02342e1823917da056c04e948114621e8c3d487a700da1a3480887cf105204940eb829719a204f412880990b0603f41c781b284730bb4a028b9f03420704556825500de0cbc354900b18da1c34412837f19a2553407e88b2835301dc1768b32808f) (q (ReplayFast.packedGroup 6 0x90c01e80e908b201d4b29403d848603a406082e501c6113c01e84850d32579a01ec2430c0e112c227803d271e118c076c2e5285500f691b82e504aa106c61885c7247e00f416c848f042e0854197801505f639b407d8341085e0e9a071c24305ca038c07480c104aa006c31f841b1862449416c832f047642cc8d780ed215e03bc15188ad1af103be31f841b05ca090c89280ee81db090c12a82e501d20304071801b0c7e106c61882d9047646bc8598463224a043c07680ef8fb20c2c157966881db090c12a82e50c7e30c416c832f01c6083c1d482ed09b64e7c365825d1619038e12a80e281d30b9412a865b08ae18e400d80e3891a17dc9c785c88183090c060805d0086579a060c0c105ca121403a8d548187264c6be40c188c608ec8578d5481770b9420d803d0bfd02ae09a80a385ee10a4721408985060f7c239833f2bc650e203ec089001a01f40ea4091aaa233ea044c00d004612fc0b480ab02522cfc61b80c31a9254646ea408197560e5c03ecabb19f6554463c407b8456000c1b1823c809f1acc67685f505e63642025c04b00de013c67c8bf127b633b2027c06f1a36557460185c109ae1a5c92188a1109e1ea413e80bf10ce136c36e8b5118721ae4941404b80de012c6668cb917d2028c660404b950617d402584d70f521e943c687f501d258cc20680bf16a20fa4252404b896233ba022c4e9013e379c0ff4043800a1d8c006c32f001900a626f825505b10096935926d1b6e01f2006c0430b0e00a4012800d000a01ec06b804507be480c14b404580520094142832900f60354a17800d009e59a4022873307ee480c1dd804b0102235a025c029004a0034021807b053e011447f8733050a0ca406a942f006609542d4952d06a6012c32c915f0e2a0b146df404b8052009400680450e660d4c021807b053e23fc142832901aa50bc01982550b5254b4002872f29fa012c41f404580520094142832900f60354a178033001a013c0598019053e022425d81df008a0204b5440458cba0112044c029004a0a14194807b01aa50bc019800d009e02cc00c9669053e000c0d8823d02721164859893b0a9501f6397829080f700341fc80430052009420b906b2a720a141948255009e001403d918d140a0b2443f866320f241ec36f871b122501ee0068043005200948359539050a16a400285c90aca42ec37c861b0e5e244a021c00d00520094002807b00860ca414284df285e0354a9c906b0d6601f4238826d053a079a03ecfd711fe3e7203dc00d00520094001804f2b2a02e415283df09b6480c39984bb047a01ce232804c808700a403e8043001a00a40278025000a020403981270b1611dc03d808909563f943288cf906fe4b82044c3df029a105a03dc073024e003401480251b5e23fc026407380520204006802500e60224048873300f502460148025000a49a438e8daf233a4e0c0ef4089801a00a4012804f000a1adc1ef9215240618142fc40738052020400680250006013c481807300f6022405d8a37095502261ef88cd25b501ee6d58da30e8a3672039c00d005200944818081009e00141fb920324d23cdc1ef871d02724834359864709be11dc74c820d0ca23682021c00d0052009401c847100860b642c584270c82240c148404388d600a601480430ffe0034044807b012201963f3859a80870224048807b0052019427984db07f6055c0a880730fc6400407682c700860f1420a81b680e70e74a78905480cb0224048800d00e60e747f68065036902461cc835e80e7003401490af0906000c04482e50e660aac048823d00cb01940394091811201ec00681b7035e38e4032924702f6181c49d80f927710226014800d072606d404482850906114485781de811301ec1c981b7120a49a402181b501e204e428e815d002a480c1ef84a107ee001418385270172427404987de80f700a4240800d215e01ec1c9879508a2077a03dc0290902003485787ff090a013c002807b07f213b4141906705160b9405c86b32246089c30381230426357a03dc00d0052120485787ff022a001406b88490a4609ec84740538c32569a022c93b052100a600680290b4e000c33680450726477c2a280528097182ca9b4045805200340da81b710ae02244304029801a0014025808900520fdc25083931e6e06dc0da804f02ba480c93483df008a02e4a1582ab050a16b43ef909d012618ba022c2e5014a04ec09c402980960224336800d0052000c0228053801a013c0028ebf0a46260c48a83db27ca33d2022c089073a06dc0da80f1001a013c17280a50276014ca7081388053012c0448005012219fc30880e3008a0294833800505ca07643f3800d0276161c194867f0c264e0c8898253009e030430d85650052456c42483b700f503060068005034e03cc146807b04d501160488005009606fc060826106720aac83481d9007e011415885fc8183022400280910cfe184407190670c264e0c060828503b21f9c006800509be59dc42540c1800a094c16c82090b5a404c24984db01820024ab6810081c700341fc841307f606dc0da80f100a605ec155828505ca5b32048c0050096094c30386090c6e18e4319847d05560a14172852b0122104cb3280e2812314ac006804f20ce03bc2d690130926024426d82cb00f60302077c7db0c9208fcafc825081c7) (ReplayFast.packedGroup 6 0x15e0cb817b27b21fd43d294b10fee116c3fc878d156601c4a8f80fd00ae02d462a80e3018e4f4a02bc17b032e4f643fb845b2a3e040c07f80fd1b1e04f43fa87a5296240743fe87f30d4a2acc1c48071032204ac03780050d824f7c4299389012a025c38187090d1a02d40a28cef04aa00042608767238a055c4be83e305be515c956831f01f60e9c1a190df03c2015c6b64145a03a214c38193890b860f3403786d3067215fc464852f00063da427c85db028a07c42cf877509160cc20cbc17b10aa01c40bd86a500de064409580b5032e031c66f8cd11a8a2324b234197985a30a44648c25013e13740ed416d8d4a0ca41ff816d2a1207a432585e282f7065c352812b176a13c40c8817b0d49065e352812b15590646352812b03222ab42c9819106ce2154668419183220d9c352815b070e2a745dc819d07da065a0cec3670322056c1c38a9d188d065e2b38387081e1fdc22d951f020a0f343fa87a509622a741b3812b096a4f7c785878f0d821c0c3468095070e0d9c095806f19de32240ab80010ece106c1f1945708da13920c8c6a502562ed41b384f083170ce427e8a2082f701bc1948504819b03342b440c3874e0dcc399817500e2030a0b0caf1178e3aa45cf415f800a50241d4837c82bb00fc5b0415980fe01e400a415797da301454e8a8482ab08ec77a41518bba050c2b981070b7a13841d581012d921cfc4ae40b184aa4714261816701621cb499b414d87fa42cc85a84ed078622720a3c0b51a190136228804c82771ccc277412581ae41ec1fe83b6821b42bc2e7855e81bb02d40868f8f01ba3e8a086c10d024a3e5a09cd2690e65048e00680a8822700ecb4080b2821f153c85a4033807623e406494368017002c01985ca821723ec95841018f72185a07cc0671b6503be28085e881db042408589c681d303f421f40e39a3a150467d40d18cba0ff42758aaf05a20ef41e190b926be0b64130833904aa1c74aa195ec819b090c038834c81831d8c6af82430002030411d8003215e3a6c00283a7068e0402060c48326c609542e790af0972468a000c04301520004837402780e202a2000c2550086090c17280272a9e00048df857503161272017c2431e12539447640278486010c17280010a2a030402a91bf0006553c1b180b5005e033401c846f245a0dc48e0948d2422009a066c0c10486010c17280010a2a01548df80032a9e0d8c369802f092a4b446f88dc90a8637dc6fd91c101990156172847100a9030612180430a2a000401780c101a2038caa7836305ca11ec21a80d7000602a40748eef1de61b6477140e98ada2d440a183770f8a397a071c0430a2a090caa7836300022c3401780d1237e37d46e48df10a76000a068c0d101820b944aa800101ad03461218043000246fc23780c105ca00bc58680d7092a3784066cdf91bde37cc3418df0818311c417284790182033423c80010486010c28a802f20ca4674aa7800306c60dc2066c47908e2038a02ac6750cf203e201ec035087200cc92b89f12896033426040279d4e374c26696b28003000401c8243005e010c172922d010654642378437059e01640fa80ef000608f419087388003090c017804301da0b9412a847b06ce08ec00080a905da009c8328057007a130425f853509e657a48ca92692316186c36f8955102e1c14721402780020bb4021824305ca009c9da938d285d009e121804305ca00bc00080ed08f608ec013822f2115009e121954f09b60d8c05483f905ca0954260800300664e3491693b51bb222b4164879705da13d420b8327044623cc0138e94800300bc121804305ca03b423d823b092a0154260803320ca4e3491682cf0a9200048e088bc80030e9c1b98f511e923d2c6f68f4d0f9213340004055805e090c02182e501da11ec11d82b901a2044c0918057007a579c20082d7074e0c8c08783bd06120b3437284951d2a03a491a88010d9a01541248f2f10fe1cec798405580aa3d8a087c02f0486010c17280ed08f6034409180572bce0b5c29a8367021e1a42091c043048600bc07682e508f6034408983670592048c1d382db0272020c08784d28273090c02182e5005e03b423d823b01a2048c1d382cf022615248e081c28247034416782c9005e090c02182e501da11ec11d82d72c6a4e3caf388ab08460dcc20081fc8227090c1d4814681a300bc121804305ca03b423d823b000603440898243008603b402d83a92bce5b6474a411380b614d4af38113063a1ad431d892710da34b2089d193074e04061a2811281a3090c02182e500b64e342e485a9245a002429a95e7005e03b423d836701a2040409183a7046a0902091c31d021f18ec38c41018486010c1d482a711cd015602a8f2c81d303a47ad40ed85ca11c408080ed021e0b3c133865d07fa139a087d0650b9216a40d041018c661304832938d00b60b3c33c824e81db07d4127403d80a2406a017c03d08b200bc07640ef84aa15d2074c2491e4903062c683ae807b00bc172942b075e0b94231858c805f03a401e802f018203a401e802f01de357a017c24305ca111422c8463006600bc1b440f984aa03e2074c4570cb60b9412a824301d203e600d85f70d3e19fa077c5cf0a8903a6230845701c70b9431980e2805f1a6401790af05ad038e6188544818308ec8578d5e80eb00342b980a8807b)))) (q (q (ReplayFast.packedGroup 6 0x199427e83a507ba0ce428a84530baa141c8d2830307ee0d7202cc33900b217b4032c45f0ae9016617693ed000604e40108ebf047a04ec48a89832aba33d422f88c880af14ac2988501009b010caaf404987ba2392005c2ed001500f60768448804f553c1b1400b80d2002c03780050092013401383a50476145422a81530b3a129c41f4027809a012401e806900ae01bc001805900ca009c23f806b046608d480592491d36038a035c06f009a01a401e804900ca009c241836700b20b6c02b83fd00160014701835705a6440c48190a92c5501960268005007a030c4e94059809a012401e806900de01642418485004e468c0324059809a002c0028367019a164a026c049000a00f4aa7804d06c601ac02c82a71d5901ae01e80052a9e01341b1800300920dcc399860d1cb5016602b800507fa489c95289e70aaa1bd415d404d800a553c024800b00d20e9411d818b02a6529c8b78059009a026a024c04900ae00141d383fd075201ac14186a9281d01ae01e80490a2a000c071806b0b2601c46a4800b000a01bc195885d285d01ae024803d000a145400180e30002184c1d483a705b6015c1fe806900de16342c29447081601ac046823d241e120a035c00500d20e9c1a391088093012400283a9074e402c02b4049800a002c01e806f017201ac00580b900de50ba01ec0570a36032c002803d01660e9c02483a88167015c01e832902a600144c68eac81630ca4927403d807a002c05c80570a4a01a40378005285602dcaf38e9501825b6201ec0570a36032c194858908321494200806900de1454058803d01662f640638e952db202da063c06f0162015c20085250652106428d85890196145401e80b317b2030600283a700ae0ca420c834500d2442405bc00b16da52e453c40b380ae100429283290832146c2c480cb0a2a02c41d0803d8016015c0028885287e044c05984ed216600f41de960b0d2102ce034800b00de0014059885d12e502c6194858902a6015c292800b00de0014354861f20c64e34066409b80d201bc00291cb090501a603480b7000a0db2034c6ed00d202c403184570cf2015caf5912f0296085404d40b780d202c49ac92f2816301a42328332813701bc3768324812f179c34e89531bc501ae195942a80d31b9c05a806f1d6251dc75d4055a13a16b2013c05707fa00148578027134625a449085ee804f42bc02b83fd000a1aac70186650ed1002e130800b083a025a005c05704c2002c01380c1083a00f685790b523ce18a2013c0c10016015c0028067089e01a42268227012e0ff41aa86aa8017143c0018005004e0754095805700de002c04d805508fa120c1fe86e7016202dc834803d046601acacd95c902bd02deaf5803f00ed00f602b812b004e143c04d805507fa01bc00584830dce02c423e800503aa41a406380b70302446c0ae803c818f001401381d500ae04cc08c82891266057a058c00513460b4c24b8db3016d026e005850f004e04ac1308057000a0d9c04b80c101360b4c8b180b102520cd2058c2610dc602c2060c02700ae0984371800507520f946bc409b80ae025c01382610dc6001404d82a701630f943ce409b800a009c0ea812b0006396c6a5814300e22bc204bc003000a009c0ea812b074e0dcc0ba88f31cb5002e2878003000a009c0ea812b04c2015caa78363012e0d9c37185cb0016072c0bc81c5131a03244798d791cb5025e09580050656143c02b805507fa025c37382d1276a0ef4a1040978256143c02a80050656009c130805700de495c916808300220b24455944280ab001404d403da8120ea2013c12b00ae01bc002802701620cac04b823b00aa030401e847b245a10dc5a640c1800a116402e844b271a07cc20d40b180ae009c1d2812b04c201bc11d80b12a6a120c2428437066e031c2d684b30586036a058c02700de04ac11d83a500ae098433a86790dda1b9c06385ad018211f421c80b0818f16ac0d940b1804e0e94095806f060e12cc2ae90530162031a060c23b074a015c03782c3059e468c4dc80d0812f009c0958057000a553c195809708b201743f6942108360ee41de86e505a1025e002823b074a140c183812b00de157401e81671a8d009e02b894f025601bc002800301c6000430980c10dce089c013954f08e24ed43f682b4804f038c05a806f000a009c04b40c180de015c4a7812b0006038c000860b01f6037406040fb8fb24ce410a40e382c202d400280fa81bb000c02b894f025602d4002954f06560d8c06e80e301f727744fa822513d9038e05a8af1018a24fa06ec057129e0004305861324aa04ac002832b016a01bc07191d1288e116406e40e38256001419580b500de0d9c231800b01bb48b474a841f1ba6133479382491ec5031e0378005074e0dcc06e40c380060014061885081370e9c1b981ce812f35ac6b484cb1ae1015e176800500ae06440ea86a50652161202bc06f032205ec02b8b9f178e2ddc55983ed297a2ee44648baa80af0e24038817b032e2acc9ec87f50ff21e9480e87c700ae15cc00180c72aa21b0412b93df10a615fc04b809b01fa03fc381874704b2096c0f681fb03d61eec3b58221043e306c5e4887d182d031e02b85730006065c9ec87f50f4a05ec1e686a5156601c4194806f032204ac0028c552782347421a816d031606ac1d38d63196d) (ReplayFast.packedGroup 6 0x1c09191fd013a41343b88143195d01de1d2800702462f74647809d02861dc2035c70f0286082c3d9403389c600cc033c00706520f7c1f08d0a80670ca41d2800702462d5c3948b27001e2c841c083f70ae6004c07e8063072200cc57895d100e2547c3388b030f3e1e343e380eb04b202fc968821b1159018e20b80068067001c1948391247252dc5784013874a001c091832916ae15cc27a8a65020a366c5a883671c81003e934800781be001c1d2832900ce002c035801301aa268c00783fd006608a41aa4013874a000c0548067016a15cc03180b3018a01bc0a1800700260e7c6e68e231c22114447140138026019c05a8063074a0314003854d238202cc1cf8e228027019c05a80a900c60e9400180130e1e1ecc41887b50efa0314035800b0286001c19485d31d5a003c01982292af60b241c086b90d8619843928903023a0d3c636958920720c6c65f8cd124b20292009c06b00ce002c03180a9074a000c0a180072ce21ecc22d83870582004c03682290ef101ae03180a9074a000c0a18007065201da033c06301520e940018143000e0ca4035806700ef05d43998077070e396a03bcc9d10de230a035c0a9000e0ca406a80d725a201ac4138de280d70e1c009406780ce02a41c3806700c602a41d280030286001c2e985a919ba3324271838107121c3c6368b9f0f621ed43d9900b045227ec3e5878d10ce20c45f6872504ee40e465f8cd10ee2025409f406780c602a41d28003028616a403b806b00ce1c9443f959d0cd633745f68cc909c603143b890f3012a028427d8cbf027e334203bc0a9074a0632035c3fd000e0e94194806704524c944fd91d906ae0b4c4d182d505c23d6483c8363043209c2033c3a50006018c054814300ce01c40858199018a1e642628cc880cf018c2e98bb301c22e7a031c00706522ccc0548061870e3ab2019c00b04520ff41d28329264a0d5c4d1834a80270ca406a92d11bad003e00583a506524cbc44589a31041001e003832900262d4400783a50006299459980a9079a04043858b5e80270ca4007800706c20e9400180a90286004c5678aad0ae21f7478087b3152e2a8c22d838d07b229e2009c3a50006050c2e9815106263342007c007001e1d8c037800b0cfa004c0198bd7022250741548061073e09ba030c00b0cfa01bc1d285a10b9e09d42318079233e237c3de4033800e1d8c007806f001619f4009839f0dca002c33e80b500de0e9404b85cf057e0e343de919f22c24dca009c3290b42446caf5902b283a5322007c007001e0e94194817506920e7c3b1800b0cfa0e343de400f8b52168400782e5097a130c0538763073e02a40058007074a000c19485a10b4e004c22c807902b2237c1d1871d223e03f414d85568027002c1d280030026050c0b7401382fe4a7c1948b510ada398477a88f3071a078a007c285001e002c3b1400f801e001c1d280030652169c009838d073e1d8c33e86f300660ef4932854d23823c44086837080670e9419485a1039a131c59c803312da019a009c3a50b4e1ccc1d1843f07ca0c3c17e81170616131ca2b8013074a1ccc19485a7073e1d8c33e86f312da01ec4b84013865201e4a3093710806527c210839f023d003e00383290b42035488d95eb205644bc043873700c211d400783e706164dc2003c3a5000616a42d085a7000e0d9c983876d050a1d8c00580b50cfa01e41348013117625b4379806300d60adc9f683a300ee46242128e2d09ba2fda03bc3a506520f44033c54d23820dc2031c763050a001c005867d00260d9c1d2807912da11ec37985a9117616842d3930700060ca4031823d0e6647841c685c50262252488d807680c70e9419489a302e650ba009c0070ec602d41428367074a0ca42d38013134649642f484590dca025a009c0070ec6002c03c80b5050a16842d38367260e1db41d2800306521b94009823d012e1ccc1a1952f01a9004e1d285a10b4e11641e090b30a56184c18787fa800f0d9c1428007011a019c1d28329090612142e78435087a10ec2ea8ebf0a52023c788801301aa018c8d7889d0c1e0992009cebf074a000c194801325a2377c29e8dc6811f0d841d28329074633d440393ed21aa481c4c140138b9e169c7fd8ffd03ea1d8a003c08d00ce0e942d485a10b4e1ccc481834706860cf41428483090a043c33286af0026001c21a884303aa171404d800b071a04c4005808f1ef64e62047c0b51122023c2678dc71bbe061c698409b83aa137c047cee31cbe061c6a8408d81661d8a033c3a5065205d44d1834106760d141a48067011a023c1b3828508fa18dc04d80b38cfa002a04dc08d074a000c26f88d301360494167409b86524b42047c329074a05d41a0833b0692019c052808d874a196c046406780ce0d9c21a808e80cf0d9c19483a513460b4c2d082850906019c57e8db3003211d40b980da811f0e9419485a10b4e14b407c848080d70e9419485a105a649641b1801908e9005619c8127074a13f4035809b016616b428a829501e2431c00a808f09b502ce22a83a509fa09e427b83dd067216b4256818308260bfc1ae409b825e10f413c406b89fa0e941ee833907160fdc16d85b502ce0a4c097818280b3049c02c806b0006048c04d838b0325026e09184f3022a24a469f8071030a0e5c424406b80b201a622a85770bda)) (q (ReplayFast.packedGroup 6 0x66c2b380a7011e038461b855318a9004e0a88173014a004c0a340a5801a018c4e8401382e6004c00681d302de008c25f8d4929c6375496880cf011e02940014013815a343c0a88013150a2af434a870b1d7203ec75e401382e6074c01184f51a9204a492c8013000504a668780ad025215ac75c41298a2a035a056c16f0252074c96881d3015904a6141812902e613d425f83f92006520c08b831127ba09fc499417399921014050416f958a05460a88d0f028e55746734151814e0cbc054823b00060d9c0b781510eb233020b7c1231a1e543468780971a0505b6102831682c30b946f940bf8246050c387952b017d03ae075800082bf0f5c3c0415d98f22a5caae80cc808b1244065400f8b82027c5b987a30f521eb441b8815110e13e4251885308561c0c0224005800a003a003c0070315056e0028238809f00140274025800a00920abc00506190556002926a82a70014193414f800a14320a6c00509bd052e00281f6828b00143eb413f800a148a09dc00711a104de0028d4c8267001417c412f800e0d72049c005012504ae0028704824f001440b4125800a0cb200fc005003d0486002861a823f001c3f7411d800a084208cc00503dd044e002842c822300141b2410f800a36da086c007189d042e00286f88213001c6254107800a2c32082c0051189040e003892a8203001ca4340ff800a49b207dc005231503e6003904281eb001c1fa40ed800e157a075c00520f503a6002907881cf001466e40e3800a34aa070c00518a5037e0028d1a81bb001436340db800a1b2206bc0050d6503460028b5a819b001464b40cb800e16b2064c00515b9031e0028a608187001406b40c1800a33e202ac00700a900a6002800709ae00a2047c005000e098437184f5097e0f841fc8417272a00ec3e083c5232e41ec83c90f1026e04a438d95e305ce03d429394610a0e5084047833b029902fe011819509e902de00290ce816b001c28240b3800a1a1c36340a7800e151204bc367012d00561bc8014814b001c2578454814300143b1409b800e110201fc007007e24c204bc2e51191023e3748480811b08ec101408787b6168a023c2e50a7d00c6018804680f70d9c1e0400b8016307a03bc23b124901d6005869a8087010ca53406f86ce273a035c37904f1019e1bc85ec80c7003414c4061801a0702022c3390a5500760058aa6800b001c03783f5003a0bb40228c9d003a0bb466f815b000a007417680610006018c6688b332272165c636406399a216ec385913918da10fc07e81bd07563852030c06f000a09842ba4005803a0bb40028a25003a0bb455682ed003a337c00e82ed00c2062403082570f5a221c00e82ed25123342030c0070b1100760038589000e054c037801d0aea01bc03380610e3a1014002826104aa0bac0a78eeb09ba02d2030c00b00c60e34030401d8006019c031806b00ea2d44567801d0b2e1c744be8ebc80eb3aa468e406b800600749d189c1110d00761c3806715be00745af8957075a0f1c219401d80c6019c56f85d70b2e0072033c00700c6002c1e681530b12019c11d800300d6040440d87e90e1604f4b398b5e80d70e1c68e85c32aa2216c64488f51809019e003806302a60e1c2c481b90016001403380030ae63b141c681350e3a38d477a810712fa0f2a033c0070b0a018c0a983870b1206e49ac80670af22d441f7920719dd019e003858500de16240a9800b000a3b8c762838d026a02d471a84dd050d018e02280631546001c0a98589008a32aca868cb680c7001c03783f5008a00145118045196e01142878003195644e41ac80e918bd011617683231ce2143c003806f08aa01141b783eb000a08ec2c289bf240e2b3c41d8ade808b0c8c00280e7000e018c022858919a1018e0378323100e337c22a8cd10e1611542ba82610312525c55640458af2142c191804500063afca948cdf0e160552022c323024100ce003833900a6147c938400f80660ba4007837b0e3a003409a87111c7500ce174800f06f61c74006813519da346456683810b8200cc5db82811152392c1c88ca8806701c4022400faaa22b3c389810905d21c740068a26800f0e7c1d2800300ce003c003812306522d740a18063028e0314019406785da001a031c075000d00ce003800d074a0ca428b400f874a001c00780cf1a0d003e0038123001e03140468143000e00341d283291cb2268c6ea401382863962007c00f074a0454033832900d62c0c00386d300660fe4031838b07222c84578801324ce5742035c0070da600cc1fc800d065211cc1418917164204a4171801280670ca406a80d7085a4b446f1400f89c6001c0918033018a023438787b50f1a00ac1948007001a0e94019807707be021c046800f02ea048c0a184e3011e01ec1728e72801f001c09183f7001e018c1c8806b170d01ee00383a519ea01ec5d5408f813e514a046c3a50005021e003807707be00cc06284e3074a048c001870f0f6a1e340158087097e008c8164087800e0e944c18a7900f70fdc1c8806280ef00cc06284e3074a001c09185d30b5201dc001870f02861ed43c6802b00f61edc47482372a46025403680231576260c53c8a8b075e003c1c8822922c209c203dc007074a2a148fe896f16d901de0dc803309c60e94003812300f6003c03b806b088e302a03dc4e3074a) (q (ReplayFast.packedGroup 6 0x401f91b322521824b0580dd16a215e411d94f90055011e050803f00421c7411d817d000e1bd449d873112de00340be803f0476008438e800712761bd427e807f22ae17a4178805301ba1fec000916d0276097406380d12aa2033201fc02111fe003402383670142008439983f70dea00040be82db0e2e0e2c2aa894506c6009c92c80190a0203bc03784f502da056c01f804d8ba2007c0c740478142008439986f50e3a011c2aa8944808f0284010871d07ba1ccc37a8001069e49641a4947e80430004050817d008e00c41fb804d00420d8c013925905c20e441ab8231228e163c38e4021809a028400080470062008438e404d808e01341b380f508be0872026c367000205f41b1925900ae03ba023c0470a72117c07a4047808e08ec38e804d009f15847738064809b0284000823b02fa232c6a3822b072e01ca023c0a107ee401c38e4031822a0034488402d801a25bc5d280028057003400080c72a1a0342000c0a107f6040c279817d005a000428a804f02ee03dc015847302d500ae00080510061000601880a109e605a400082e902fa00b403f916d09b600141b380f5005611ac23b88970006016407780ff127615cc31080db29f100c605084f302d20004174817d005a01fc8b6838109b600c4152800501820d9c07a802b08d6000c077857329da27dc1c88fe51b5900c605084f302d20004174817d005a01fc8b6809b0a2a013c38e812702561ccc09f8e56805b000417480a109e605a42188031005a026c38e8127025638ea016c0a102d200040be84db20ca546401c8031237e0fec08195e709e610c41c082e9000a03041b380f500f600ac23b80032bd215cc8ca8fe5005a0d146d6403182fa028426d95190072553c279843100020ba40b48031000a01341b380f5005614c40748477000603fc2b994f8806305f405084db237e13cc28a95e9232a0142000c0a109e6136c0be803100c2546428a80472bd246fc9349195021600045c34061814213cc018804f02fa1454a7680f72836136c2f094e1019a11cc028c0a1014e11bc23c82e509b605a48c684c1024202dc4aa404f814213cc26d8163014e05642378050806302841fd8031009e402405083fb020613cc0be8367000e10c4af3858f2bd1013e01880a109e6136c0b4817d1932013c1b380072bd246fc0a591950231013e01880a109b605a415284f302fa0d9c07a807f08d645b4298806b01de03fca7689f707220414328818e806300c405083fb00fe402401882430142136c0b482a507f63264066803707be105c040955d04d202841ef84f302d20ac4156868d0212059404c4037814205a406b804e8063028426d8169054a05f4a8c803701ae00c4027c1050ca23642018c0a109b605a4152817d09e610c4a8c83fb0206579c01c803700da163c406823b0062003e0508169024a003c0928137009e057c0a2403181ae01847788ed31d3a36442bc809d0061018605080d702d22a14567857905e900de00480a109b600dc31385e0806f02840b48c99019a01f4aae84e90d262a3c1758a692572407c01b405788d603d2026c3670672015c026871b09fe17a202cd16d00a614c2015c06b096e116429c402980a6404a00ec4fd067200742bb8341067604ba00ec343067a04ba009c00d0186044c448400f8af21a3a006c00f001a0074073400f815a00a2006c01d117e004c00e802b018212240a78029001a06e42ef950d02ae0d9c007402b803a00a400688bf012e543406f401d8026138c014817d018a074c00e82e50a2a377400189a325750076006801d005205f40dc80a1137e33ec048815d06ce004c271802902fa003406285df00b204f40eb87b10afe000c2b980608053048c050401d801a004c04f9453297e1e241d593f4801b00340158084801b007401480a9001a2ab2015c02b0052004c06285df044a0fbc80c8a85060252fc1e48385012a2a5c3708a78805700a4064401d805203240528029002603142ef81d315be00740eb87b1203a018caf5802b150a068c8ad86952a4204cc3ab903f159d00ae0098029015a2ab456f80c50bbe00740eb87b1203a1ed43be84e30f1a00ac53c808501661ae40e983f907be02bc20b40b38026138c01480c50bbe13542cc908d29c22a5a031c0290026138c06285df003a075c3da878d005629e40568aad010a1ec456f80a500c615e4567833909fa02f48a288ad045a02cc06540bd8be6058455d40858052004c06281d301aa030c08e8de2803b004c2718029018a177c0e9801d01aa2a2c0318187010900760148013015a2ab40a08aa3003a04f456f84e3018a02fc54286950b2a1ae405e8a7900561e4495c40bd817a0e44410888a817f0fdc0e983df0506245c05f80bd07225674ad0911b01e64c948fb937f1e6902fe01481d314f203ac4ec401d87ee00a40098adf03a62aec4b292750d262a2c5428283122e0f7c1038a9713b20074386827f1f0d0296001817d0052004c2b9814300c2138c0644061802603140e980611346018e6ef82bd1bb9018673082bd1cbd00a60098063029a018401485150ace02fc00140618026018c2718061014a02a2031c063014102b600980c50bbe0e1c9fd40a58026038c07381a92959018e0308013018a074c01184f507c212fc03180fd012a03943c387890f164044409845b282643f41f4841706c2) (ReplayFast.packedGroup 6 0xa102460284000823b00060d9c004800709ea1ccc75f8983122a1ca40438caa8003028400384f5001205f4002800102fe029c507800b2bda32c4233847280170034050800709ea0014053881e800b029c050800709ea002c002800f07ba0f7c05c8036801f028400384f500160014000817f1ace004c0088015006e0e5c6ab800f00e201d200ac0a109b6002400384f502fa0acc4a383c303b90046050801300220fec15584db0002001c0bf8d67001205f406b8155021e09fc34280f9002a07741e18773060a0b9a00ac089002d004e05083fb09b600040038d67001213d405c81012b2a11cc4a38155021e09fc17395e32475004605083fb09b60004003817f1ace13d4a15826301720404842827f128d002e05084db0002001c0bf8d670672105400580110b8a00a40654011867202841fd800902fa16ac27e80b080170ce405083fb02060024000817d002a2034058941b2522266a004c009013600040038009001602841b38d6707be3ad42b9801d0005002e004800700020d9c06c80d70222355a004c0a1000e13d4000800909b6002c00d80191ace0af4a158581287e004c00882710452192a00cc0a100160e4400c401b801602844fb80198e3a028400384f5000205f483780aa80230e2400840138e3a028400384f51d960bac0958e31130a4f6c1bd40118e3a028400384f50145002e93480a080130284934800d00122d44050800b00220e44009800d0142001c27a800114a201c469c4013801a002c2bc8007000238d469b807104762b8c6cd8aea802300345a8800b000e38c2005c00d0142001c27a840880130284934800d07022d44050800709ea2954a868c98800f003400580a1000e00240be80110476004c5a88579003649a4912401384760004050801500d100460508009000e49a4018400b801a0024003812d16a215e40509269006208ec75a400782fa001c050800b097e00ec40882610012000411d85150196023c045801302ce047c8a7929d0a71002e0be8135000e13f419c80cb000e05f409a84fd06721f5400480a10002026c4a480550fbe0fe4049862e800f00340018573014200240188001000e27dc57880710022003400480010e3a078c6ad4007801a0024050800102fa001c38e81e3026a008c6b940078016000c2b9817d0032473c003801b854200046b640198142000c2b98001004600461b38d6c8017000c2b9800902fa0b4c8a783671d690026050817d02d2136c279853300be03c4005813522da026c004803301a616fc24d91950265002e05084f302fa03c426d805f001602841ee84f309b6017c29983fb02d200040be9359002a08ec28a9103217a002402080d30c4e538400890eb0032023406b8001084a2a14025950d0af258ec5b5401980021174a154011847614542a384850ab21544155812f05fa0c0c148400ba4d205da003c001057a50aa000c0010042006c005800700fe05f48a781351022098409d8574800300340508021003608ec000800b16a215e40038079072e004425f81170a2a25bc3e9801f01ae2c9c1ba8faa80230284003839707ba008400d823b001601fc00c817d0086440cb2d82dd0376004409d80ed250e0c64225845908ca3e740a68731021602ea010c01b04760004005800700f2028400c817d00420f740248da9072e43248b7401b801a000400580070142006400d802503c638ec00680a100020064003801b004a00b40058498804b0f746d48030803702840008007005a002c00c817d24b2006c09a83dd002200c200dc00b000e0004050817d072e00b409a400b801603d2008c2db04be2512005c00d06ce11dc00c800701420004235850700620e4414880030ae60b944fb8139004a007c0a483811f55001e00680a1003200040be954f00160ce41b380070006009c2b9803107ee006c0158039006a14d40989519002201741f084bf24a202d404d8af102a64ed411e833d08ee510c91e802e8073002c00c889701e900ae02d922d0a6a00e4298401b806200f44a2805b2c5d002e0be954f01420064000801b001600ac4bc80312a0608ec027402b801a0004050801916a2006c27a802b03c6008423c8efb0ce22bc2005c00d00022d440508019003613d4015800b007e11e402281e3008e19c47c04047801a000457840458036002c0008019007a028201fc01901420004010803d92f200c2010c00d014213d40008b510af200640be802080170034050801b09ea00045a88579003205f411d800b0043078c01e8e54801700340be954f0002028400d801912f2540c1ee823b16a215e427a802b001600fc01c84d305be1cc4838807705ca008201fc00b000205f4aa795030476006c041805d062a197c053800d00022d442bc80a109ea00ac010c10f29f1006e006800116a215e40be80a1161210c401a85352a3248b402e8945006208ec2b08515062a04340d6800b021e044ca7c81071c350066050817d004200fc11d80470032001c00d8431006a48b44a29528803705f401f823b0032001c0108047014242a4321858f2a5100660068047007e08ec01086f5000202840be839700a21c5c029801b0032046c16e806f2b0e05b406b804c803713f419c807902b2015c022801a80af112c396817100cd014e09684f480a3028401090a915de25bc00680212152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34165 : (runProg 6 (evenMask 217) (s34165,get4 s34165 0) p34165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s34165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R Z4958 u103 103),Z907,Z907⟩,⟨(R u93 Z1593 93),Z5490,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2478 128),Z7121,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u100 Z187 100),Z3876,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u29 Z1050 29),Z5098,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1868 100),(R (R Z5630 u103 103) u126 126),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2682 49),Z7351,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z469,Z4280,Z469,Z469⟩,⟨Z1341,(R Z5220 u126 126),Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2942 u125 125),(R (R Z7489 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z568,Z4604,Z568,Z568⟩,⟨(R u60 Z1429 60),Z5345,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u100 Z2270 100),(R (R Z6889 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3339,(R (R Z7675 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,Z4997,Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5530 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z7160,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4088,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1127,(R Z5136 u126 126),Z1127,Z1127⟩,⟨Z1945,Z5673,Z1945,Z1945⟩,⟨Z2764,(R (R Z7409 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z498,(R Z4364 u126 126),Z498,Z498⟩,⟨Z1359,(R (R Z5246 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2174,(R (R Z5856 u63 63) u127 127),Z2174,Z2174⟩,⟨(R Z2997 u126 126),Z7554,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z595,Z4660,Z595,Z595⟩,⟨(R Z1461 u124 124),(R Z5382 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z6974 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3437,Z7707,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z5042,Z988,Z988⟩,⟨Z1756,(R (R Z5564 u103 103) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4136,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1169 u24 24),(R Z5167 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1973,(R Z5725 u103 103),Z1973,Z1973⟩,⟨(R Z2809 u63 63),(R (R Z7434 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z518,Z4447,Z518,Z518⟩,⟨Z1392,(R Z5285 u103 103),Z1392,Z1392⟩,⟨Z2204,Z6768,Z2204,Z2204⟩,⟨(R u60 Z3060 60),Z7612,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4730 u63 63) u126 126) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z7022,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,Z7738,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z5069,Z1019,Z1019⟩,⟨(R u100 Z1852 100),Z5599,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2613 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4187 u63 63) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1292 93),Z5194,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2039 8),(R Z5789 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z548,Z4519,Z548,Z548⟩,⟨Z1413,Z5314,Z1413,Z1413⟩,⟨Z2239,(R (R Z6806 u24 24) u88 88),Z2239,Z2239⟩,⟨(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),(R (R Z7653 u24 24) u88 88),(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4923,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),Z5449,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3569,Z7820,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z4962,Z922,Z922⟩,⟨(R (R Z1628 u24 24) u64 64),Z5495,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z7126,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5109,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R (R Z5637 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),Z7371,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,(R Z4306 u126 126),Z475,Z475⟩,⟨Z1346,Z5229,Z1346,Z1346⟩,⟨Z2133,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨(R u60 Z2957 60),(R (R Z7505 u24 24) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z575,(R (R Z4620 u63 63) u127 127),Z575,Z575⟩,⟨(R u60 Z1433 60),Z5352,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u100 Z2277 100),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3393,(R (R Z7683 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,Z5023,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z4099,Z283,Z283⟩,⟨Z1140,Z5143,Z1140,Z1140⟩,⟨Z1949,(R Z5691 u126 126),Z1949,Z1949⟩,⟨Z2776,(R (R Z7416 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z502,Z4396,Z502,Z502⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨Z2182,(R (R (R Z5868 u63 63) u126 126) u127 127),Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R (R Z7570 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z607,(R (R Z4671 u63 63) u127 127),Z607,Z607⟩,⟨(R Z1465 u124 124),(R Z5388 u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7712,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z5050 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1789 u36 36),Z5572,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2575,Z7241,Z2575,Z2575⟩⟩,⟨⟨Z320,Z4154,Z320,Z320⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨Z1978,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1978,Z1978⟩,⟨(R Z2835 u127 127),(R (R Z7439 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z531,Z4455,Z531,Z531⟩,⟨Z1396,(R (R Z5290 u103 103) u126 126),Z1396,Z1396⟩,⟨Z2212,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R (R Z7633 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4905,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R (R Z7056 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3527,Z7779,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z5075,Z1029,Z1029⟩,⟨(R u100 Z1856 100),Z5603,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2617 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4208,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1307,Z5201,Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z5796,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2872,(R (R Z7464 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z555,Z4539,Z555,Z555⟩,⟨(R u60 Z1417 60),Z5323,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,(R (R Z6820 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z7661 u24 24) u88 88),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4935 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨Z2435,(R (R Z7083 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3579,Z7840,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,Z4972,Z930,Z930⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5505 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7145,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4055,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z5121,Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R Z5645 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z7395,Z2742,Z2742⟩⟩,⟨⟨Z486,Z4327,Z486,Z486⟩,⟨Z1350,(R (R Z5234 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨(R u60 Z2962 60),Z7517,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z585,(R Z4628 u103 103),Z585,Z585⟩,⟨Z1444,Z5359,Z1444,Z1444⟩,⟨(R u100 Z2286 100),(R (R Z6941 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3399,Z7698,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5032 u103 103),Z971,Z971⟩,⟨(R Z1735 u36 36),(R Z5551 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R (R Z4117 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1144 u88 88),Z5158,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,(R Z5700 u126 126),Z1956,Z1956⟩,⟨Z2783,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z506,(R (R Z4418 u63 63) u127 127),Z506,Z506⟩,⟨Z1382,(R Z5266 u126 126),Z1382,Z1382⟩,⟨Z2186,(R (R Z6733 u16 16) u80 80),Z2186,Z2186⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7576 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4690 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5395 u103 103) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6987,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7718,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,Z5057,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z7266,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4160 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1198 u88 88),Z5178,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,(R (R Z5737 u63 63) u127 127),Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4467 u63 63) u127 127),Z539,Z539⟩,⟨Z1404,(R (R Z5297 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2230,(R (R Z6785 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7637 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4913 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),(R (R Z7068 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3533,Z7797,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3861,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1036 u88 88),Z5081,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1860 100),Z5618,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u60 Z2646 60),(R (R Z7333 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5207 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u100 Z2068 100),Z5802,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u128 Z2883 128),(R (R Z7469 u16 16) u80 80),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z559,(R (R Z4552 u63 63) u127 127),Z559,Z559⟩,⟨Z1421,(R Z5332 u103 103),Z1421,Z1421⟩,⟨Z2249,(R (R Z6825 u24 24) u88 88),Z2249,Z2249⟩,⟨Z3320,(R (R Z7665 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5474,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7109 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨Z1659,(R (R Z5520 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z7152,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z250 8),Z4071,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1117 u24 24),Z5129,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,(R (R (R Z5652 u63 63) u126 126) u127 127),Z1936,Z1936⟩,⟨Z2751,(R (R Z7403 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z492,Z4344,Z492,Z492⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨Z2161,(R Z5848 u126 126),Z2161,Z2161⟩,⟨(R (R Z2993 u124 124) u126 126),Z7533,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1451,(R Z5365 u103 103),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R (R Z6959 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,Z7702,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z5037,Z983,Z983⟩,⟨(R u100 Z1751 100),(R Z5559 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2552 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4124,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1148,(R Z5163 u126 126),Z1148,Z1148⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2787,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z510,Z4435,Z510,Z510⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨Z2197,(R (R Z6752 u24 24) u88 88),Z2197,Z2197⟩,⟨(R Z3051 u127 127),Z7588,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z671,(R (R Z4708 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1484 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z7002,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7723,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u24 24),Z5064,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u100 Z1848 100),Z5591,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4167,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,(R (R Z5746 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2846,(R (R Z7454 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z544,Z4496,Z544,Z544⟩,⟨Z1409,(R (R Z5306 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2235,(R (R Z6789 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7644 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4919 u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5439,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3542,Z7803,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3868,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1040 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1864 100),(R (R Z5624 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2666 100),(R (R Z7340 u24 24) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4252 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R Z5214 u103 103),Z1333,Z1333⟩,⟨Z2083,(R (R Z5813 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z563,Z4596,Z563,Z563⟩,⟨Z1425,Z5340,Z1425,Z1425⟩,⟨(R u60 Z2258 60),Z6833,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3331,(R (R Z7670 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5482 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2467 128),(R (R Z7114 u24 24) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z4959,Z908,Z908⟩,⟨(R Z1604 u127 127),(R Z5492 u126 126),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2483 u80 80),Z7122,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z188 u72 72),Z3877,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1070 93),(R Z5100 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1869 100),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2708 113),Z7363,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z470,Z4288,Z470,Z470⟩,⟨Z1343,(R (R Z5221 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨Z569,Z4607,Z569,Z569⟩,⟨Z1430,Z5347,Z1430,Z1430⟩,⟨Z2272,Z6910,Z2272,Z2272⟩,⟨Z3341,(R (R Z7676 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z959,(R (R Z5001 u63 63) u127 127),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z7161,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,(R Z4092 u103 103),Z267,Z267⟩,⟨Z1128,(R (R Z5137 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1946,(R (R Z5679 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2770,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z499,(R (R Z4365 u63 63) u127 127),Z499,Z499⟩,⟨Z1360,Z5251,Z1360,Z1360⟩,⟨Z2175,(R (R Z5859 u63 63) u127 127),Z2175,Z2175⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7567 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R Z4666 u126 126),Z599,Z599⟩,⟨(R Z1462 u124 124),Z5383,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6975 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7708,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5045 u126 126),Z989,Z989⟩,⟨Z1763,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4138,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1170 u24 24),(R Z5168 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1974,(R Z5726 u103 103),Z1974,Z1974⟩,⟨Z2817,(R (R Z7436 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z519,Z4448,Z519,Z519⟩,⟨Z1393,(R Z5286 u103 103),Z1393,Z1393⟩,⟨Z2209,Z6772,Z2209,Z2209⟩,⟨(R u60 Z3061 60),Z7618,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z696 u13 13),(R (R (R Z4731 u63 63) u126 126) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1493 93),(R Z5413 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z7024,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,Z7776,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5071 u126 126),Z1023,Z1023⟩,⟨(R u100 Z1853 100),(R Z5600 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2614 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4188 u63 63) u127 127),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z5195,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2040 8),(R Z5790 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2867,(R (R Z7461 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z550,(R Z4523 u103 103),Z550,Z550⟩,⟨Z1414,Z5318,Z1414,Z1414⟩,⟨Z2240,Z6807,Z2240,Z2240⟩,⟨(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),(R (R Z7654 u24 24) u88 88),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4928,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5452 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3570,Z7821,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z4964 u126 126),Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5498 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7137,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1885 45),Z5638,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2731 u125 125),Z7377,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z478,(R Z4308 u126 126),Z478,Z478⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨Z2136,(R (R Z5833 u103 103) u126 126),Z2136,Z2136⟩,⟨(R u60 Z2958 60),(R (R Z7506 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,(R Z4623 u103 103),Z579,Z579⟩,⟨Z1440,Z5354,Z1440,Z1440⟩,⟨(R u100 Z2279 100),(R (R Z6936 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3394,(R (R Z7685 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z968,(R Z5027 u126 126),Z968,Z968⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z7177,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z4100,Z290,Z290⟩,⟨Z1141,(R Z5146 u126 126),Z1141,Z1141⟩,⟨Z1950,(R (R Z5692 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2779,(R (R Z7417 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z503,Z4404,Z503,Z503⟩,⟨Z1374,(R Z5260 u103 103),Z1374,Z1374⟩,⟨Z2183,(R (R (R Z5871 u63 63) u126 126) u127 127),Z2183,Z2183⟩,⟨Z3041,(R (R Z7571 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z611,(R (R Z4672 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1468 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6980 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5052 u126 126),Z997,Z997⟩,⟨(R u100 Z1799 100),Z5573,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2576 49),Z7245,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z4155,Z340,Z340⟩,⟨(R Z1195 u88 88),Z5174,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1983,Z5732,Z1983,Z1983⟩,⟨(R Z2836 u103 103),(R (R Z7441 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z535,(R Z4462 u126 126),Z535,Z535⟩,⟨Z1400,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1400,Z1400⟩,⟨Z2219,(R (R Z6782 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R (R Z7634 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4906,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z7059,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3528,Z7784,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨Z1030,Z5077,Z1030,Z1030⟩,⟨(R u100 Z1857 100),(R Z5606 u126 126),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2626,Z7314,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4220,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1321,Z5202,Z1321,Z1321⟩,⟨(R u8 Z2050 8),Z5798,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u128 Z2874 128),(R (R Z7465 u16 16) u80 80),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z556,(R Z4546 u126 126),Z556,Z556⟩,⟨Z1418,(R Z5325 u126 126),Z1418,Z1418⟩,⟨(R u60 Z2245 60),(R (R Z6821 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3317,(R (R Z7662 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4936 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2446,(R (R Z7095 u24 24) u88 88),Z2446,Z2446⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4974,Z931,Z931⟩,⟨(R u128 Z1639 128),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2512 113),Z7148,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4063,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1113,Z5122,Z1113,Z1113⟩,⟨(R Z1920 u103 103),(R (R Z5646 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R Z7398 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨Z1352,Z5238,Z1352,Z1352⟩,⟨Z2156,(R (R Z5842 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2965,Z7519,Z2965,Z2965⟩⟩,⟨⟨(R Z586 u16 16),(R Z4635 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1445,(R Z5361 u126 126),Z1445,Z1445⟩,⟨(R Z2291 u124 124),(R (R Z6943 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5034 u103 103) u126 126),Z979,Z979⟩,⟨(R Z1736 u36 36),Z5553,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2549 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4118 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1145 u88 88),Z5159,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,(R (R Z5701 u63 63) u127 127),Z1957,Z1957⟩,⟨(R Z2784 u126 126),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z507,(R (R Z4420 u63 63) u127 127),Z507,Z507⟩,⟨Z1383,(R (R Z5267 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2187,(R (R Z6736 u24 24) u88 88),Z2187,Z2187⟩,⟨(R (R Z3048 u124 124) u127 127),Z7579,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z615,(R (R Z4691 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1474 29),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6989,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7719,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R u100 Z1845 100),(R (R Z5583 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2589 49),Z7269,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4162,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),Z5179,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,Z5738,Z1999,Z1999⟩,⟨Z2840,(R (R Z7448 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z541,(R (R Z4468 u63 63) u127 127),Z541,Z541⟩,⟨Z1406,Z5298,Z1406,Z1406⟩,⟨Z2231,(R (R Z6786 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7638 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5435 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,(R (R Z7069 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3534,Z7798,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3863,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1037 u88 88),Z5082,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1861 100),Z5619,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2651 u36 36),(R (R Z7335 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4248 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z5209,Z1328,Z1328⟩,⟨Z2070,Z5803,Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R (R Z7470 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z560,(R Z4591 u103 103),Z560,Z560⟩,⟨(R u60 Z1422 60),Z5335,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3323,(R (R Z7667 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5475,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7110 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5525,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z7154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z258 8),Z4072,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1118 u24 24),Z5131,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,(R Z5661 u126 126),Z1937,Z1937⟩,⟨Z2754,(R (R Z7405 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z495,Z4347,Z495,Z495⟩,⟨Z1356,Z5242,Z1356,Z1356⟩,⟨Z2166,(R (R Z5849 u63 63) u127 127),Z2166,Z2166⟩,⟨(R (R Z2994 u124 124) u126 126),Z7536,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1453,Z5368,Z1453,Z1453⟩,⟨(R u45 Z2302 45),Z6964,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,Z7703,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,Z5038,Z984,Z984⟩,⟨(R u100 Z1752 100),(R Z5560 u103 103),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2553 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,Z4126,Z298,Z298⟩,⟨Z1161,(R (R Z5164 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2790,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z511,Z4436,Z511,Z511⟩,⟨Z1389,Z5281,Z1389,Z1389⟩,⟨Z2198,Z6753,Z2198,Z2198⟩,⟨(R u60 Z3054 60),Z7598,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4714 u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5403,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z7016,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,Z7724,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u24 24),(R Z5065 u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u100 Z1849 100),Z5592,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4176,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1281 93),(R Z5188 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,(R Z5748 u126 126),Z2033,Z2033⟩,⟨Z2852,(R (R Z7455 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z545,(R (R Z4510 u63 63) u127 127),Z545,Z545⟩,⟨Z1410,(R Z5308 u126 126),Z1410,Z1410⟩,⟨Z2236,(R (R Z6790 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7646 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4920 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R Z5441 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3563,Z7805,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R Z1041 u88 88),Z5090,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1865 100),(R Z5625 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 Z2670 100),(R (R Z7341 u24 24) u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z455 u77 77),Z4254,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1335,Z5216,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u60 Z1426 60),Z5341,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z6836,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3333,(R (R Z7671 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z883,(R Z4950 u126 126),Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5483 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 Z2469 128),(R (R Z7116 u24 24) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z4960,Z920,Z920⟩,⟨Z1606,(R (R Z5493 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z7124,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1870 100),Z5633,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2713 113),Z7364,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,Z4292,Z471,Z471⟩,⟨Z1344,Z5222,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R Z5823 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2947 60),Z7496,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z573,(R Z4616 u126 126),Z573,Z573⟩,⟨(R u60 Z1431 60),(R Z5350 u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u100 Z2273 100),Z6912,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3352,(R (R Z7678 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨Z960,(R (R Z5011 u63 63) u127 127),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5533,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z7170,Z2522,Z2522⟩⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,⟨Z1138,Z5139,Z1138,Z1138⟩,⟨Z1947,(R Z5682 u103 103),Z1947,Z1947⟩,⟨Z2772,(R (R Z7412 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z500,(R (R Z4366 u63 63) u127 127),Z500,Z500⟩,⟨Z1368,Z5253,Z1368,Z1368⟩,⟨Z2178,(R (R (R Z5862 u63 63) u126 126) u127 127),Z2178,Z2178⟩,⟨Z2999,(R (R Z7568 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z605,(R Z4668 u126 126),Z605,Z605⟩,⟨(R Z1463 u124 124),Z5384,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6976 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7709,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,(R (R Z5046 u63 63) u127 127),Z991,Z991⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4140,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1172 u24 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,(R Z5728 u103 103),Z1975,Z1975⟩,⟨Z2820,(R (R Z7437 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z521,Z4452,Z521,Z521⟩,⟨Z1394,(R Z5287 u103 103),Z1394,Z1394⟩,⟨Z2210,(R (R Z6779 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3062 60),Z7619,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z714,(R (R (R Z4732 u63 63) u126 126) u127 127),Z714,Z714⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5414 u63 63) u127 127),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2356 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R (R Z5072 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u100 Z1854 100),Z5601,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2615 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4202,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1299 93),Z5197,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,(R (R Z5794 u103 103) u126 126),Z2044,Z2044⟩,⟨(R u128 Z2868 128),(R (R Z7462 u16 16) u80 80),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z551,Z4527,Z551,Z551⟩,⟨Z1415,Z5320,Z1415,Z1415⟩,⟨Z2241,Z6810,Z2241,Z2241⟩,⟨(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),(R (R Z7657 u24 24) u88 88),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4930,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,Z7824,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z4965 u63 63) u127 127),Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5501 u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7138,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5118,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z5639,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z7380,Z2734,Z2734⟩⟩,⟨⟨Z479,(R (R Z4310 u63 63) u127 127),Z479,Z479⟩,⟨Z1348,Z5231,Z1348,Z1348⟩,⟨Z2150,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R (R Z7509 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z580,(R Z4624 u103 103),Z580,Z580⟩,⟨Z1441,Z5356,Z1441,Z1441⟩,⟨Z2281,(R (R Z6938 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3395,Z7688,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5028 u63 63) u127 127),Z969,Z969⟩,⟨Z1730,(R Z5540 u126 126),Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z7181,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z4104,Z291,Z291⟩,⟨(R Z1142 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨(R Z2781 u126 126),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z504,(R Z4414 u126 126),Z504,Z504⟩,⟨Z1380,Z5261,Z1380,Z1380⟩,⟨Z2184,(R (R Z6716 u16 16) u80 80),Z2184,Z2184⟩,⟨Z3045,(R (R Z7572 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z612 u80 80),Z4679,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5390 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6985,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3458,Z7715,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R (R Z5053 u63 63) u127 127),Z998,Z998⟩,⟨(R u100 Z1800 100),(R (R Z5576 u63 63) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2578 49),Z7254,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,⟨(R Z1196 u88 88),(R Z5176 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7445 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z536,(R Z4464 u126 126),Z536,Z536⟩,⟨Z1401,Z5292,Z1401,Z1401⟩,⟨Z2222,(R (R Z6783 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u60 Z3072 60),(R (R Z7635 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4908,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7061,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3530,Z7785,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1031,Z5079,Z1031,Z1031⟩,⟨(R u100 Z1858 100),(R (R Z5607 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2628,(R (R Z7320 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4224 u103 103),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1322,Z5203,Z1322,Z1322⟩,⟨(R Z2051 u36 36),(R Z5800 u126 126),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u128 Z2877 128),(R (R Z7466 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z557,(R (R Z4550 u63 63) u127 127),Z557,Z557⟩,⟨Z1419,(R (R Z5326 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2246,(R (R Z6822 u24 24) u88 88),Z2246,Z2246⟩,⟨Z3318,(R (R Z7663 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4937,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),(R (R Z7107 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4978 u63 63) u127 127),Z932,Z932⟩,⟨(R u128 Z1645 128),Z5509,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2513 113),Z7149,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z4064,Z247,Z247⟩,⟨Z1114,(R Z5125 u126 126),Z1114,Z1114⟩,⟨Z1924,(R Z5648 u126 126),Z1924,Z1924⟩,⟨Z2749,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z489,Z4336,Z489,Z489⟩,⟨Z1353,(R Z5239 u103 103),Z1353,Z1353⟩,⟨Z2157,(R Z5845 u126 126),Z2157,Z2157⟩,⟨Z2982,Z7522,Z2982,Z2982⟩⟩,⟨⟨(R Z587 u16 16),(R Z4636 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1447,(R (R Z5362 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u45 Z2297 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,Z7700,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R (R Z5035 u63 63) u103 103) u127 127),Z980,Z980⟩,⟨(R u100 Z1749 100),(R Z5557 u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2550 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4119 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨Z1966,(R (R Z5704 u63 63) u127 127),Z1966,Z1966⟩,⟨(R Z2785 u126 126),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z508,Z4426,Z508,Z508⟩,⟨Z1384,(R Z5277 u103 103),Z1384,Z1384⟩,⟨Z2188,Z6748,Z2188,Z2188⟩,⟨(R Z3049 u124 124),Z7580,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4692 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5399,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7720,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨(R u100 Z1846 100),(R (R (R Z5586 u63 63) u126 126) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2591 49),Z7275,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4163,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1200,(R (R Z5182 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2001,(R Z5741 u126 126),Z2001,Z2001⟩,⟨Z2841,(R (R Z7450 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z542,Z4491,Z542,Z542⟩,⟨Z1407,Z5299,Z1407,Z1407⟩,⟨Z2232,(R (R Z6787 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7639 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4916,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,Z7800,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,⟨(R Z1038 u88 88),Z5083,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1862 100),Z5621,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2660 100),(R (R Z7336 u24 24) u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4250 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5211,Z1329,Z1329⟩,⟨(R u100 Z2073 100),(R (R Z5806 u63 63) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2921 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z561,(R Z4592 u103 103),Z561,Z561⟩,⟨(R u60 Z1423 60),(R Z5338 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),Z6831,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3327,(R (R Z7668 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4941,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5476,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7111 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4990 u63 63) u127 127),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z7155,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4074,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1119 u24 24),Z5132,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,(R (R Z5662 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2757,(R (R Z7406 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z496,Z4348,Z496,Z496⟩,⟨Z1357,Z5243,Z1357,Z1357⟩,⟨Z2171,(R (R (R Z5852 u63 63) u126 126) u127 127),Z2171,Z2171⟩,⟨(R (R Z2995 u124 124) u126 126),Z7546,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z593,Z4651,Z593,Z593⟩,⟨Z1456,(R Z5371 u126 126),Z1456,Z1456⟩,⟨(R u45 Z2303 45),(R (R Z6971 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,Z7705,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z5040 u126 126),Z985,Z985⟩,⟨(R u100 Z1753 100),(R Z5561 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2554 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4130,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1164,(R Z5165 u103 103),Z1164,Z1164⟩,⟨Z1971,(R Z5723 u126 126),Z1971,Z1971⟩,⟨Z2793,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨Z1390,(R Z5283 u126 126),Z1390,Z1390⟩,⟨Z2199,Z6757,Z2199,Z2199⟩,⟨(R u60 Z3055 60),Z7599,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4719 u63 63) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z7017,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,Z7730,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z5066,Z1017,Z1017⟩,⟨(R u100 Z1850 100),(R Z5596 u126 126),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2605 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4184 u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1286 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2034 8),(R (R Z5749 u63 63) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7457 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4511 u63 63) u127 127),Z546,Z546⟩,⟨Z1411,(R (R Z5309 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2237,(R (R Z6791 u16 16) u80 80),Z2237,Z2237⟩,⟨(R Z3183 u61 61),(R (R Z7649 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z767,Z4921,Z767,Z767⟩,⟨(R u93 Z1527 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,Z7806,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3874,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1042,Z5093,Z1042,Z1042⟩,⟨(R u100 Z1866 100),(R Z5626 u103 103),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2673 100),Z7344,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1336,Z5217,Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R Z5817 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨Z1427,Z5343,Z1427,Z1427⟩,⟨(R Z2264 u36 36),Z6837,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3335,(R (R Z7673 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z894,(R (R Z4951 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1590 93),(R (R Z5486 u103 103) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 Z2473 128),Z7119,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z4961,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),Z5494,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),Z7125,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5108,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5636 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7367,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4296,Z472,Z472⟩,⟨Z1345,Z5228,Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2950 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z574,(R (R Z4619 u63 63) u127 127),Z574,Z574⟩,⟨(R u60 Z1432 60),(R (R Z5351 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2275,(R (R Z6920 u24 24) u88 88),Z2275,Z2275⟩,⟨Z3392,(R (R Z7679 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R Z5021 u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z4095,Z282,Z282⟩,⟨Z1139,Z5142,Z1139,Z1139⟩,⟨Z1948,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1948,Z1948⟩,⟨Z2773,(R (R Z7415 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z501,(R (R Z4368 u63 63) u127 127),Z501,Z501⟩,⟨Z1369,(R (R Z5257 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2180,(R (R Z5865 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u60 Z3007 60),(R (R Z7569 u24 24) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z606,(R (R Z4670 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1464 u124 124),Z5385,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z6977 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,Z7710,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z992,(R Z5049 u126 126),Z992,Z992⟩,⟨(R Z1788 u36 36),(R (R Z5571 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2574,Z7240,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z310 8),Z4147,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1186,Z5172,Z1186,Z1186⟩,⟨Z1976,(R (R Z5730 u103 103) u126 126),Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z522,Z4454,Z522,Z522⟩,⟨Z1395,(R Z5288 u103 103),Z1395,Z1395⟩,⟨Z2211,(R (R Z6780 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u60 Z3066 60),Z7620,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z715,Z4904,Z715,Z715⟩,⟨Z1500,(R (R (R Z5417 u63 63) u126 126) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3512,Z7778,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨(R u100 Z1855 100),Z5602,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2616 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4206,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1304,(R Z5200 u103 103),Z1304,Z1304⟩,⟨(R u8 Z2045 8),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u128 Z2871 128),(R (R Z7463 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z554,Z4531,Z554,Z554⟩,⟨Z1416,Z5322,Z1416,Z1416⟩,⟨Z2242,(R (R Z6818 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z7660 u24 24) u88 88),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4932,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7080 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3575,Z7830,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4966,Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z7143,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4050,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5120,Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R (R Z5642 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z7386,Z2736,Z2736⟩⟩,⟨⟨Z483,(R (R Z4312 u63 63) u127 127),Z483,Z483⟩,⟨Z1349,(R Z5233 u126 126),Z1349,Z1349⟩,⟨Z2151,(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),Z2151,Z2151⟩,⟨(R u60 Z2961 60),Z7513,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z581,(R Z4627 u103 103),Z581,Z581⟩,⟨Z1442,Z5358,Z1442,Z1442⟩,⟨(R u100 Z2283 100),(R (R Z6939 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3397,Z7697,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R Z5029 u103 103),Z970,Z970⟩,⟨(R Z1733 u36 36),(R (R Z5541 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,(R Z4116 u126 126),Z292,Z292⟩,⟨(R Z1143 u88 88),(R Z5157 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1954,(R (R Z5697 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2782 u126 126),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z505,(R (R Z4417 u63 63) u127 127),Z505,Z505⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨Z2185,(R (R Z6719 u24 24) u88 88),Z2185,Z2185⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7575 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4688 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5392 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6986,Z2329,Z2329⟩,⟨Z3460,Z7716,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,(R (R (R Z5056 u63 63) u126 126) u127 127),Z999,Z999⟩,⟨(R u100 Z1801 100),(R Z5579 u126 126),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2579 49),Z7259,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4159 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1197 u88 88),(R (R Z5177 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,(R Z5736 u126 126),Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7446 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z537,(R (R Z4466 u63 63) u127 127),Z537,Z537⟩,⟨Z1402,(R Z5296 u126 126),Z1402,Z1402⟩,⟨Z2229,(R (R Z6784 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7636 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4912,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z7066,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,Z7794,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3860,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1035,(R Z5080 u103 103),Z1035,Z1035⟩,⟨(R u100 Z1859 100),(R Z5617 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u60 Z2633 60),(R (R Z7332 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4226,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R Z5206 u126 126),Z1323,Z1323⟩,⟨(R u100 Z2067 100),(R (R Z5801 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u128 Z2880 128),(R (R Z7468 u16 16) u80 80),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z558,(R (R Z4551 u63 63) u127 127),Z558,Z558⟩,⟨(R u60 Z1420 60),Z5327,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R (R Z6823 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3319,(R (R Z7664 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4938,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5473 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R (R Z7108 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4979,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5514,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z7150,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4070,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1116 u24 24),(R (R Z5126 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1930,(R (R Z5649 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2750,(R (R Z7400 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z491,Z4342,Z491,Z491⟩,⟨Z1354,Z5240,Z1354,Z1354⟩,⟨Z2159,(R (R Z5846 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2992,Z7532,Z2992,Z2992⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4644 u103 103) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1450,Z5364,Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z6952,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3424,Z7701,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,Z5036,Z981,Z981⟩,⟨(R u100 Z1750 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2551 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4120 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1147 u88 88),Z5161,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,(R (R (R Z5707 u63 63) u126 126) u127 127),Z1967,Z1967⟩,⟨(R Z2786 u126 126),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z509,Z4434,Z509,Z509⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨Z2189,(R (R Z6749 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),Z7583,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4707 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5401 u126 126),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6998,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7721,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z5061,Z1009,Z1009⟩,⟨(R u100 Z1847 100),Z5587,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2602 113),Z7290,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4164,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R Z5185 u126 126),Z1254,Z1254⟩,⟨Z2030,(R (R Z5742 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2843,(R (R Z7453 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z543,Z4492,Z543,Z543⟩,⟨Z1408,(R (R Z5302 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2233,(R (R Z6788 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7641 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4917,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3540,Z7801,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3866,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1039,(R Z5086 u126 126),Z1039,Z1039⟩,⟨(R u100 Z1863 100),(R Z5623 u126 126),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2664 100),(R (R Z7337 u24 24) u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4251 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5810 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z562,Z4595,Z562,Z562⟩,⟨Z1424,(R (R Z5339 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2255,Z6832,Z2255,Z2255⟩,⟨Z3328,(R (R Z7669 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4945,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7112 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4991,Z942,Z942⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z7156,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4087,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1121 u24 24),Z5133,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1943,(R Z5672 u103 103),Z1943,Z1943⟩,⟨Z2763,(R (R Z7408 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z497,(R Z4362 u126 126),Z497,Z497⟩,⟨Z1358,(R Z5245 u126 126),Z1358,Z1358⟩,⟨Z2172,(R Z5855 u126 126),Z2172,Z2172⟩,⟨(R Z2996 u124 124),Z7552,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z594,Z4656,Z594,Z594⟩,⟨Z1460,(R (R Z5372 u63 63) u127 127),Z1460,Z1460⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6973 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3436,Z7706,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R (R Z5041 u63 63) u127 127),Z986,Z986⟩,⟨Z1755,(R Z5562 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1167,(R Z5166 u103 103),Z1167,Z1167⟩,⟨Z1972,(R (R Z5724 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2797,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z513,Z4444,Z513,Z513⟩,⟨Z1391,(R (R Z5284 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2203,(R (R Z6764 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u60 Z3056 60),Z7606,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4720 u63 63) u127 127),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5410 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z7019,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z7734,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z5067,Z1018,Z1018⟩,⟨(R u100 Z1851 100),(R (R Z5597 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2612 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4186 u63 63) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z5192 u63 63) u126 126) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2038,(R (R (R Z5752 u63 63) u126 126) u127 127),Z2038,Z2038⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7458 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4512 u63 63) u127 127),Z547,Z547⟩,⟨Z1412,(R (R (R Z5312 u63 63) u126 126) u127 127),Z1412,Z1412⟩,⟨Z2238,(R (R Z6794 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u128 Z3310 128),(R (R Z7650 u24 24) u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z768,Z4922,Z768,Z768⟩,⟨(R u93 Z1528 93),Z5445,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3566,Z7818,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3875,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u29 Z1044 29),Z5096,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1867 100),(R Z5627 u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2676 u124 124),Z7346,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z460,Z4264,Z460,Z460⟩,⟨Z1337,Z5218,Z1337,Z1337⟩,⟨(R u109 Z2115 109),(R Z5819 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z567,Z4602,Z567,Z567⟩,⟨(R u60 Z1428 60),(R Z5344 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2269,(R (R Z6886 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3337,(R (R Z7674 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z906,Z4957,Z906,Z906⟩,⟨(R u93 Z1591 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2475 128),Z7120,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34165 ok34165)
