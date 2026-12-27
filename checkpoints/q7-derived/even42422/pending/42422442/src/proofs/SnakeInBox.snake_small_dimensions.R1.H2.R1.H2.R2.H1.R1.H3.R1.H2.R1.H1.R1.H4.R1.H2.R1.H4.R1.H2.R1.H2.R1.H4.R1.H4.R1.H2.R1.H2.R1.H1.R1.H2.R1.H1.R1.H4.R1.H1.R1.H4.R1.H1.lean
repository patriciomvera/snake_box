import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s33061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 81373255860236) (lf 57349)) (node (lf 855771350710796430) (lf 1008898686447255592) (lf 1153040265150922822) (lf 855771350710796430)) (node (lf 2056383) (lf 123155503644696) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 1135012667535753280) (lf 1843421) (lf 1843421))) (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7969876223440722624526) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 963875879145463872) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663171) (lf 10469605404) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3441021) (lf 129753513033766) (lf 96217938911371)) (node (lf 1581231) (lf 85767007469584) (lf 1581231) (lf 1581231)) (node (lf 128107668906121) (lf 7379517376979811090472) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 1130538757407031332) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171548823) (lf 734173611149213724) (lf 8707691955289546227748) (lf 118208171548823)) (node (lf 135802505339063) (lf 6641530511643681980440) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 8264961095818015064110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 140754334679156) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1597575) (lf 3178789) (lf 6125057699778824273932) (lf 1597575)) (node (lf 55528894275589) (lf 1008900885470511148) (lf 1153051262549065832) (lf 55528894275589)) (node (lf 8389107741) (lf 6346436651858344083484) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 16912449612) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3408215) (lf 135249863294996) (lf 110511187370119)) (node (lf 11745468587) (lf 622627) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 6641602572536254922782) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1130538756333289492) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080250834952) (lf 107213658325008) (lf 129755526299716) (lf 1225023080250834952)) (node (lf 31339638579237) (lf 11274616848) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344237589254090412032012) (lf 8265105207707556298792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105581) (lf 1130531062167699512) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 900827138327379996) (lf 9076770951952484466724) (lf 13745439023113)) (node (lf 3825655861) (lf 6346436649659320827928) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 138550143057966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 91268592222216) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 8560226075896518934540) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 107214463926324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 9297933718055750565916) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 1130493675550572552) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3514795) (lf 6789140491931134230550) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 14362894422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 8264952079822667284510) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274537) (lf 16845684774) (lf 7047274537) (lf 7047274537))) (node (node (lf 10182836929063844724740) (lf 117653516083216) (lf 135253889826896) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 1135002771930857488) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761491) (lf 9297969755648862617644) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 1130522267014070342) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280490633) (lf 774708756708950046) (lf 8560181064089500958776) (lf 119307280490633)) (node (lf 94298575369917379513745432) (lf 8264916047727113371672) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622509721) (lf 1008905279020564532) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 6789149491433807593480) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 114358739402766) (lf 1543626759)) (node (lf 57728185999399) (lf 12214362166) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028284) (lf 9297969746852769595420) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 1130484879725854732) (lf 1892515) (lf 1892515))) (node (node (lf 85771370446980) (lf 3211631) (lf 101166076067876) (lf 85771370446980)) (node (lf 61026049777679) (lf 819738698689216528) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 1134993975838081054) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429645) (lf 16846258284) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6641530511650192507012) (lf 864774695835664408) (lf 17181818990) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 1008911876090232848) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482261) (lf 963864884029259820) (lf 16443482261) (lf 16443482261)) (node (lf 7986896951) (lf 1130533263338471512) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478020865789331144716) (lf 963857187447791646) (lf 8560226106682844512324) (lf 10478020865789331144716)) (node (lf 516157) (lf 8264952076524132401176) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 12214435894) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 9076689871766028861448) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 91268860657676) (lf 548875)) (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 9002983999846767853648) (lf 8191210140077751713934)) (node (lf 2056347) (lf 9298167903037351002136) (lf 2056347) (lf 2056347)) (node (lf 1810589) (lf 8265105220901695832128) (lf 1810589) (lf 1810589))) (node (node (lf 40133315338247) (lf 3490121) (lf 8560181040999756775438) (lf 40133315338247)) (node (lf 11342749833) (lf 1135012670153392192) (lf 11342749833) (lf 11342749833)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1130533258372415502) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3359103) (lf 108863999754296) (lf 95667109314694)) (node (lf 1581225) (lf 756691601501437968) (lf 1581225) (lf 1581225)) (node (lf 8560262138234951729288) (lf 7379562412976084877352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 1130517866820010022) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 1153022670682914852) (lf 100615985488019)) (node (lf 135801968418967) (lf 7895909108658213191704) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653084887) (lf 8265006131814288850990) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825560) (lf 78074452492296) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7969732107153134878732) (lf 1335443)) (node (lf 99517413531813) (lf 810743601377476654) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 92369446043676) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 123159664394326) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261243017) (lf 3539287) (lf 8560027921910960783380) (lf 110512261243017)) (node (lf 15771984011) (lf 117658683621452) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 8264916051025648255006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1130504671606538262) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 107214061027344) (lf 114362497499206) (lf 10134659219)) (node (lf 64325255864357) (lf 819749693805658128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 7084333445201925619756) (lf 1712209) (lf 1712209)) (node (lf 1908945) (lf 1130538758749208632) (lf 1908945) (lf 1908945))) (node (node (lf 48929945346057) (lf 10940022812) (lf 7305739406784581795878) (lf 48929945346057)) (node (lf 3825655849) (lf 7379454317788934766616) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348761) (lf 9297978767246163886132) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345000124) (lf 114358336749576) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 1153040261258608652) (lf 13221568645)) (node (lf 100617059360903) (lf 963869287243235380) (lf 100617059360903) (lf 100617059360903)) (node (lf 516127) (lf 783712102170083356) (lf 516127) (lf 516127)) (node (lf 1153045214430691536) (lf 1130512367248523272) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1155085) (lf 3228003) (lf 8560027923010472411158) (lf 1155085)) (node (lf 15906218155) (lf 16912769148) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 13154607172) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626131) (lf 138551552344080) (lf 130856380121176) (lf 99516339626131)) (node (lf 134702591025301) (lf 12080021520) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352197) (lf 8264961094718503436332) (lf 14564352197) (lf 14564352197)) (node (lf 16443662517) (lf 1130537660177088582) (lf 16443662517) (lf 16443662517))) (node (node (lf 972861642219094152) (lf 819744752982736926) (lf 9002947957855609290808) (lf 972861642219094152)) (node (lf 106115288719529) (lf 7379481339386699038744) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564270233) (lf 138550545711156) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 1153012773199069192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 130851414065166) (lf 4764917767)) (node (lf 57727112224777) (lf 1008906383028650038) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559295) (lf 7896026204447548293148) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 1130511268005314572) (lf 1990851) (lf 1990851))) (node (node (lf 94568470126724) (lf 3482023) (lf 118758262374436) (lf 94568470126724)) (node (lf 11745452175) (lf 10200743952) (lf 11745452175) (lf 11745452175)) (node (lf 128107668906183) (lf 9298167906335885885470) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429720636300764741676) (lf 16510050422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17044108140551) (lf 89620398833688) (lf 6789149506826970382372) (lf 17044108140551)) (node (lf 30239992635415) (lf 1008916274136809488) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854691476) (lf 123156845821996) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805928259798) (lf 140754334449752) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 85837127663780156267462668) (lf 878296496611885096) (lf 8781623064364780814404) (lf 85837127663780156267462668)) (node (lf 516147) (lf 8264961083723387158552) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 8707800026287440527368) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 114358605185036) (lf 1106053)) (node (lf 352291) (lf 900827139401121836) (lf 9003056057440805912656) (lf 352291)) (node (lf 4362575917) (lf 6715326497336932417564) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1135017065582264392) (lf 794719) (lf 794719))) (node (node (lf 40134926016521) (lf 3391821) (lf 82473304375316) (lf 40134926016521)) (node (lf 128104447385737) (lf 13422362659) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 9298167905236374257692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3506559) (lf 129754720993336) (lf 9346855575561)) (node (lf 7717969971) (lf 86866519113744) (lf 7717969971) (lf 7717969971)) (node (lf 12175328511995280900106) (lf 109962437656616) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1958121) (lf 1130534359494672422) (lf 1958121) (lf 1958121))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 9076680879959936892964) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 6420178589958019465240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 8265042160611307880494) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693417238545760312) (lf 8559928836122088685576) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1153011673955860492) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 11678277678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091053) (lf 6641602571436743295004) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179345) (lf 137997836312584) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7379454317793297612932) (lf 3490139) (lf 108861718052886) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 123151745384515) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 783713201681711134) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1130522263792844822) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 107215269134352) (lf 134153707094086) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1008900880973791248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 7895990184446622285868) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679251) (lf 1130522266879852612) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846089) (lf 963859940924637212) (lf 7969876236634862157862) (lf 48932092846089)) (node (lf 4362543157) (lf 9297915701458217795608) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 8265006135112823734324) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652382) (lf 130851011411976) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 6051198666989325418510) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 9297942725255005323292) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130522262853320712) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3211625) (lf 8560117995003019984918) (lf 24740957921293)) (node (lf 12684992653) (lf 1135024762163740739) (lf 12684992653) (lf 12684992653)) (node (lf 48933703852041) (lf 9298023791147809767454) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 13959913552) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516339658901) (lf 878288798956634136) (lf 129757942218856) (lf 99516339658901)) (node (lf 134702322458773) (lf 900819985864507408) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836805) (lf 8265006130714777223212) (lf 14832836805) (lf 14832836805)) (node (lf 1135041812513980596) (lf 1130522267685158992) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850651272) (lf 900827138461597726) (lf 9076770962947600744504) (lf 972878684850651272)) (node (lf 106115288703129) (lf 8264925054926368129048) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 864791189114060854) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 7674728314962298044424) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 6789140487533087719438) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 105564055633984) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 17248559289) (lf 105563585773596) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 1130531059214909452) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3424633) (lf 134151425392676) (lf 17043571204103)) (node (lf 16040452263) (lf 711654505045000208) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035269) (lf 7379481348182792060968) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 2097403) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836371475) (lf 13087473688) (lf 8560036937906308562980) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 138546787221520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 7084360467899201519662) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 1130538761970434152) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 990895282651873428) (lf 864783498371137576) (lf 1153049061109858372) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 8265006119719660945432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 9298167919530025418806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522833) (lf 9076770936559321677832) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 130851279847436) (lf 1597573)) (node (lf 1400995) (lf 11543273516) (lf 8707908156658962727000) (lf 1400995)) (node (lf 4094074909) (lf 86871887822876) (lf 4094074909) (lf 4094074909)) (node (lf 778271) (lf 9298122893429356281928) (lf 778271) (lf 778271))) (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 114359142055956) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 963880277192015939) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736542807803314182) (lf 756691603917439006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 1130522263658627092) (lf 7449944167) (lf 7449944167))) (node (node (lf 1224988445433233416) (lf 85766403489808) (lf 108864805060676) (lf 1224988445433233416)) (node (lf 12282388627) (lf 774711497837576208) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162629) (lf 1008898681950797864) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919785) (lf 1130511270958104632) (lf 17248919785) (lf 17248919785))) (node (node (lf 7896026202252887867526) (lf 864776894858919964) (lf 8560262117887677497380) (lf 7896026202252887867526)) (node (lf 1515577) (lf 86871619387416) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1008901980485681198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 6124994647185017716744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 9002893890470824935436) (lf 2483134469)) (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 774704902915325980) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 1130484879457419272) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1006739467) (lf 3408225) (lf 129752439291926) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 138551552344140) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 9297942726354516951070) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1130538756467507222) (lf 16577781927) (lf 16577781927))) (node (node (lf 29138736029701) (lf 13086851088) (lf 127557308317776) (lf 29138736029701)) (node (lf 99517816152213) (lf 900815587817930768) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 7379508371979579588652) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 1008892084880957468) (lf 9003056034351061729318) (lf 101715094462613)) (node (lf 35737953443865) (lf 7084324427007554584600) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272279) (lf 8265042163909842763828) (lf 15101272279) (lf 15101272279)) (node (lf 17249050849) (lf 7305649318299359805448) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 91268994875406) (lf 1006706695)) (node (lf 31338833174565) (lf 864791188308672547) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 810733699934355484) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1130534357481406472) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3244397) (lf 9076734915458884042774) (lf 42334217805837)) (node (lf 1433647) (lf 756688302966505488) (lf 1433647) (lf 1433647)) (node (lf 99135754527523827993837576) (lf 9298059819944828796958) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9224444023324234301610) (lf 16846094424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147957909) (lf 810737553325326360) (lf 130857722298476) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 1135007169977434128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564237461) (lf 7896107278036934131756) (lf 14564237461) (lf 14564237461)) (node (lf 974935) (lf 1130537660848177232) (lf 974935) (lf 974935))) (node (node (lf 1302683) (lf 10940039198) (lf 7969885260326791331908) (lf 1302683)) (node (lf 864792845495992472) (lf 7379508360984463310872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 900819986133090358) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 1153029265873731592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 8560027918612425900046) (lf 13355835527)) (node (lf 92919941079177) (lf 12886237248) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 900805692481929244) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 140754333827084) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 3219847) (lf 108862791794726) (lf 25840603750407)) (node (lf 12953444525) (lf 810733698323546128) (lf 12953444525) (lf 12953444525)) (node (lf 128106595131529) (lf 7084360464600666636328) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 1130512369127571492) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 7231952429390097743908) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 1135030259721961488) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 8264952088618760306734) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 140754334613612) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551816850382935736334) (lf 11275624488) (lf 8707800060372300988486) (lf 10551816850382935736334)) (node (lf 1548443) (lf 10201169944) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 9298059838636526469184) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 1153049057083326472) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 6051198665889813790732) (lf 90117)) (node (lf 999886538786652302) (lf 1134999476013858856) (lf 9076843028238220197958) (lf 999886538786652302)) (node (lf 1466539) (lf 138548666662936) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 117660629778496) (lf 16980386013) (lf 16980386013))) (node (node (lf 1122313) (lf 3293511) (lf 8560172033800502018062) (lf 1122313)) (node (lf 128105521160359) (lf 1008911876090232867) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 963856087936237596) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130512367651176462) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 3473789) (lf 135251071254566) (lf 96217938911367)) (node (lf 12953428137) (lf 10469212176) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443769540) (lf 100066832859176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 1130504672680280102) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615582834823) (lf 711654507528044572) (lf 8781478931584518651940) (lf 100615582834823)) (node (lf 101717107859607) (lf 7084252369413516525592) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 7379562416274619760686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 140754334695542) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1204363) (lf 3195173) (lf 6789140486433576091660) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1135001672419213347) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 6420223628153316507676) (lf 12953559221) (lf 12953559221)) (node (lf 53332555800657) (lf 1008923970718318668) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110512261111943) (lf 3424599) (lf 17181081620) (lf 110512261111943)) (node (lf 15772000427) (lf 1335372) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 7084324430306089467934) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 10403102742) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 94560953065488) (lf 134153572876356) (lf 1204243)) (node (lf 29140480991253) (lf 1134999473395925008) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827885064449117683724) (lf 9298167911833444024360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941713) (lf 1130533261190987832) (lf 1941713) (lf 1941713))) (node (node (lf 31337759301653) (lf 89620667269148) (lf 9003056033251550101540) (lf 31337759301653)) (node (lf 35737953558569) (lf 6420223625954293252120) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 9298167915131978907694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 101164197019656) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 8707800028486463782924) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 12080930868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516151) (lf 6715398554930970476572) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 1130494775062216712) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476787339) (lf 3539297) (lf 7231862349700968775702) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 15033720928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852101) (lf 9297969747952281223198) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258153) (lf 12348489755) (lf 7047258153) (lf 7047258153))) (node (node (lf 10182836931263069331460) (lf 117660831105040) (lf 17181573200) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 864790088797028368) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 7084369473998944649260) (lf 1990867) (lf 1990867)) (node (lf 7852564533) (lf 1130531063107223622) (lf 7852564533) (lf 7852564533))) (node (node (lf 119309428007061) (lf 783715955963707422) (lf 1153030368606601272) (lf 119309428007061)) (node (lf 106115288719541) (lf 9297933715856727310360) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441666201) (lf 1135006070465986612) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 118756785979406) (lf 2617368583)) (node (lf 57727112241161) (lf 963870386754863158) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028280) (lf 7084369465202851627036) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 10403020812) (lf 1990891) (lf 1990891))) (node (node (lf 94567463469188) (lf 3244399) (lf 107763145932836) (lf 94567463469188)) (node (lf 11142112669538808283150) (lf 864774695634010128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013063) (lf 117658348077086) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 878307490654584856) (lf 135256305746036) (lf 1237015)) (node (lf 31339772698647) (lf 1135012667535654928) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 1008900880974053420) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164980977407000588) (lf 1134996726899245086) (lf 8707800059272789360708) (lf 10478164980977407000588)) (node (lf 499763) (lf 9297969744653746339864) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 963870381587398710) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 1153030365385375752) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 101164465455116) (lf 286739)) (node (lf 1335331) (lf 819749701120606252) (lf 9076770976141740277840) (lf 1335331)) (node (lf 9224227824150015983770) (lf 6198817663272125448220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 9298167925027583557696) (lf 16980353181) (lf 16980353181))) (node (node (lf 13745036271621) (lf 3162443) (lf 7969930266636251168782) (lf 13745036271621)) (node (lf 15637749925) (lf 1135012667535679552) (lf 15637749925) (lf 15637749925)) (node (lf 11953940559313576148996) (lf 123155772080156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1130537656418992142) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988618) (lf 3383707) (lf 114361557975096) (lf 95668115988618)) (node (lf 105564794618024) (lf 774706000279355408) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560262142083443769480) (lf 105564391079976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407344877742) (lf 1130522264866586662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 878296495806578716) (lf 7305793448880598712356) (lf 118208171532435)) (node (lf 135801968320663) (lf 8264843990133075312664) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 9298023799943902789678) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825528) (lf 7231763262812585050120) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8560027917512914272268) (lf 1597587)) (node (lf 99517145063557) (lf 819750800632234030) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 8264898035527627112476) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 138552827412566) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 756688309476966532) (lf 3359067) (lf 90170020102166) (lf 756688309476966532)) (node (lf 8633859947400709554314) (lf 117653516156995) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 9297933719155262193694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130511268676403222) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 107214463729680) (lf 118760544075846) (lf 12013707411)) (node (lf 64325255864341) (lf 864785690750451728) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 7379481350381815316524) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105553) (lf 140754334187576) (lf 2105553) (lf 2105553))) (node (node (lf 31337759285257) (lf 10469531676) (lf 7969822193439333613606) (lf 31337759285257)) (node (lf 3825655833) (lf 92369177608216) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 7379562419573154644020) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 118756383326216) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 1153049057351761932) (lf 10000375941)) (node (lf 127005875364007) (lf 963869282075697204) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 95667980976156) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 936833943771676680) (lf 843877) (lf 843877))) (node (node (lf 15944059559947) (lf 3309923) (lf 9076536757075279380502) (lf 15944059559947)) (node (lf 12684992677) (lf 16912449603) (lf 12684992677) (lf 12684992677)) (node (lf 48933166948361) (lf 864777994974527518) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638012073) (lf 16845930564) (lf 15638012073) (lf 15638012073))) (node (node (lf 10537312403) (lf 734172511369134104) (lf 134154915053656) (lf 10537312403)) (node (lf 103915996881045) (lf 1008905279020367888) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449555) (lf 7379562415175108132908) (lf 16443449555) (lf 16443449555)) (node (lf 16980549861) (lf 1130538759688732742) (lf 16980549861) (lf 16980549861))) (node (node (lf 972878684850667668) (lf 878301993499017246) (lf 9076734934150581715000) (lf 972878684850667668)) (node (lf 106115288719513) (lf 783709903146827800) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 8265105214304626065460) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 8560117987306438590472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 135249460641806) (lf 4765048839)) (node (lf 57728185999369) (lf 1135007172595253302) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559225) (lf 8264961085922410414108) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 1130512367516958732) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3252619) (lf 127554355527716) (lf 1171471)) (node (lf 16040452267) (lf 963853888912556048) (lf 16040452267) (lf 16040452267)) (node (lf 119310502125705) (lf 7379472340983537303592) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788191944845393964) (lf 16846340214) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 30238650343447) (lf 107212584878104) (lf 7231871364596804927524) (lf 30238650343447)) (node (lf 65425170161703) (lf 1135017065582231568) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070428668052) (lf 138550008840236) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 135805928259766) (lf 1130533264412213352) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 103914386137229) (lf 783718705078321192) (lf 9076770969544670511172) (lf 103914386137229)) (node (lf 516139) (lf 9297978751853001097240) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 123157516910646) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 1153035862943596552) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 118756651761676) (lf 1138821)) (node (lf 417827) (lf 94568939356204) (lf 9076843033735778336848) (lf 417827)) (node (lf 4362575901) (lf 7084261378811794538524) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 117661166649416) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134926082057) (lf 3457357) (lf 90169885884436) (lf 40134926082057)) (node (lf 12416524425) (lf 13422362691) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 6715371534432717832222) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130504671472320532) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3539327) (lf 130854232637496) (lf 44531361898509)) (node (lf 12282405043) (lf 10603446288) (lf 12282405043) (lf 12282405043)) (node (lf 15772246155) (lf 8265042157312772997160) (lf 15772246155) (lf 15772246155)) (node (lf 17248936145) (lf 1130537658029604902) (lf 17248936145) (lf 17248936145))) (node (node (lf 118209782145159) (lf 878300893853155356) (lf 7969885242734605287460) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 6641539518842936737816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 9298059828740921819182) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072827) (lf 1152999579059339272) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 7674593209172499939340) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 13087653934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091037) (lf 6715389547731715719196) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490649) (lf 1130480481410842632) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 900812294652502150) (lf 3539291) (lf 114359276273686) (lf 900812294652502150)) (node (lf 59926403964941) (lf 123158389325900) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 95668115193886) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 109964249595920) (lf 135253218738246) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 1135001672419213328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791060552) (lf 8264925065921484406828) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986896947) (lf 1130531062973005892) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028832560988180) (lf 963856087936163868) (lf 8560181054193896308774) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 6420241640352802766872) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287234073) (lf 9298023803242437673012) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640652350) (lf 135249057988616) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 82472901722126) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 6715425576528734748700) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1044920334828765192) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3309929) (lf 7674737329858134196246) (lf 42333143965709)) (node (lf 15906218125) (lf 1135024766928781398) (lf 15906218125) (lf 15906218125)) (node (lf 57729796874249) (lf 900806791993557022) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 16846028880) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537345173) (lf 756694357796782104) (lf 134155988795496) (lf 10537345173)) (node (lf 6936804533563976614036) (lf 100060658843664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482329) (lf 9298023798844391161900) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 1044949473161969744) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 89620801486878) (lf 9003056044246666379320) (lf 237595)) (node (lf 101716973658265) (lf 9297942723055982067736) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 105565330604086) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 7969876220142187741192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 7231862345302922264590) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 105558217089088) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1153027620231151800) (lf 7896071240443822080028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349))) (node (node (lf 25839664226311) (lf 3449251) (lf 135250937036836) (lf 25839664226311)) (node (lf 16040452239) (lf 756690501989793808) (lf 16040452239) (lf 16040452239)) (node (lf 114912455598217) (lf 95668786282536) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1130494776941264932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 963859940656201752) (lf 9002758795676143108132) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 14362001424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254355) (lf 7379508373079091216430) (lf 65426915254355) (lf 65426915254355)) (node (lf 1112522164304265398) (lf 140754334580840) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 900827139132686376) (lf 1153051260133146692) (lf 990895282651873420)) (node (lf 1564861) (lf 9298023787849274884120) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 900825483691229248) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 1153040260990173192) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 134149814779916) (lf 1138823)) (node (lf 1466531) (lf 13087637548) (lf 9076843038133824847960) (lf 1466531)) (node (lf 8389107765) (lf 7895918118056491204636) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 9298167929425630068808) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869320014209030) (lf 3244369) (lf 118757188632596) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 963880284506996808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821732469624815622) (lf 92369580261406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130531059751780372) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389073414974177288) (lf 107212852920336) (lf 114362363281476) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 864783491727163408) (lf 16308953267) (lf 16308953267)) (node (lf 44535388872717) (lf 1134999473396219944) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 1130512370469748792) (lf 15906709713) (lf 15906709713))) (node (node (lf 7896026205551489900678) (lf 878307490923020316) (lf 8707836070477622345764) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 7895918115857467949080) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 1135002771931103278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585662906428) (lf 7305586267904576503816) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 1153029266142167052) (lf 4630618117)) (node (lf 30239724216359) (lf 864790095440904244) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 94568469331996) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 1130485978969063432) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 2885787659) (lf 3440993) (lf 135249997512726) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 14362001443) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 7379508364282998194206) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 11007123492) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 286736) (lf 129756331606096) (lf 29139004465157)) (node (lf 134702322573477) (lf 95662612267024) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 810742496027377708) (lf 15034097864) (lf 15034097864)) (node (lf 2007157) (lf 1130538759554515012) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 1134992876326379548) (lf 1153049059096592422) (lf 101715094462601)) (node (lf 4362543145) (lf 774702703892070424) (lf 4362543145) (lf 4362543145)) (node (lf 14564384969) (lf 9298059832039456702516) (lf 14564384969) (lf 14564384969)) (node (lf 17249050817) (lf 7969732104954111623176) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 101164599672846) (lf 1543577607)) (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 98966515908636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130537656016338952) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3309933) (lf 8560262110191096102934) (lf 95118293049483)) (node (lf 25841409253391) (lf 774702701744422928) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 10603823134) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 15570526312) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 878300893584719896) (lf 135255768875116) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 900825483422728208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449493) (lf 8265042159511796252716) (lf 16443449493) (lf 16443449493)) (node (lf 974903) (lf 1130538760359821392) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 10603749406) (lf 8560181070686570725444) (lf 1269907)) (node (lf 833265998702641304) (lf 810731500911099928) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 109963377180726) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 9002749776382260445198) (lf 11208417415)) (node (lf 12416524455) (lf 12885450816) (lf 12416524455) (lf 12416524455)) (node (lf 680003) (lf 109961632350236) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 10403037198) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 3375485) (lf 114360350015526) (lf 9961376916589078724614)) (node (lf 1433773) (lf 819740897712504848) (lf 1433773) (lf 1433773)) (node (lf 128107668971721) (lf 7379508369780556333096) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421443301523) (lf 1134996726496591896) (lf 7305739405685070168100) (lf 87421443301523)) (node (lf 135802102669491) (lf 5829873772398985314328) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 7084369475098456277038) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 1130537662861443182) (lf 7986815065) (lf 7986815065))) (node (node (lf 10551960965571011592206) (lf 13087604776) (lf 9076734941847163109446) (lf 10551960965571011592206)) (node (lf 2056381) (lf 963853888912982040) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 12885524544) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 9003074032256896827400) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 7231790286609372577804) (lf 155653)) (node (lf 999903581552459926) (lf 1135014319756378152) (lf 1153049061244076102) (lf 999903581552459926)) (node (lf 2056371) (lf 8265105198911463276568) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 123158187999296) (lf 15101304989) (lf 15101304989))) (node (node (lf 13745036271623) (lf 3342663) (lf 7674737325460087685134) (lf 13745036271623)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 1008892084881031196) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130517865209397262) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3506557) (lf 17181229094) (lf 783713206178758790)) (node (lf 1417385) (lf 1008892084880637968) (lf 1417385) (lf 1417385)) (node (lf 7969930299079227113608) (lf 8264961092519480180776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648378493627318318) (lf 1130511269750145062) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118207768879239) (lf 756694358065217564) (lf 9002839860469435924516) (lf 118207768879239)) (node (lf 135802102669479) (lf 702645109854011416) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 864786791067549742) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 76974940848136) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7231862344203410636812) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1135001675037114412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 6641584557038233780252) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 1135024762163740748) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3473751) (lf 7231862348601457147924) (lf 110511187370117)) (node (lf 11745452171) (lf 622659) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 774706002426953758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 16845553686) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 94562496643088) (lf 135253084520516) (lf 1543675923)) (node (lf 64324987412517) (lf 783720896249823248) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947084) (lf 6641611587432091074604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248886993) (lf 1130534360702631992) (lf 17248886993) (lf 17248886993))) (node (node (lf 48929945346069) (lf 107212853313564) (lf 9076843009546522525732) (lf 48929945346069)) (node (lf 35737953558553) (lf 6641584554839210524696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 107761266884616) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 1153035863212032012) (lf 10000343173)) (node (lf 100617059377319) (lf 12080144436) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 7084333436405832597532) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1130504670667014152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624270987) (lf 3162467) (lf 7305649325995941199894) (lf 13624270987)) (node (lf 11611234469) (lf 15033172035) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874309) (lf 7084369466302363254814) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 16845832248) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190675) (lf 123158389325840) (lf 127557845188696) (lf 99516071190675)) (node (lf 101716973625493) (lf 900818886352863248) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 819749695282135084) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 1130533262130511942) (lf 16980549875) (lf 16980549875))) (node (node (lf 119309428007049) (lf 810737553727979550) (lf 7969930289725995352120) (lf 119309428007049)) (node (lf 101717107974313) (lf 6641611576436974796824) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 117659824472116) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 127552879132686) (lf 4764852231)) (node (lf 31338833158153) (lf 963870381587324982) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223011896) (lf 819740899189112860) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 16845471756) (lf 1925315) (lf 1925315))) (node (node (lf 94568470126730) (lf 3285391) (lf 108862657576996) (lf 94568470126730)) (node (lf 11142328850567594852366) (lf 900803493189845008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035271) (lf 123155906297886) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590604) (lf 16846323828) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 17044108140563) (lf 900803493190197272) (lf 17181868148) (lf 17044108140563)) (node (lf 65424767508519) (lf 109956263641104) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854691524) (lf 1135001672419475500) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805995245751) (lf 1130537661385048152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606868) (lf 1134993975838007326) (lf 8560262135479863541828) (lf 10478164998020038606868)) (node (lf 499755) (lf 7084369463003828371480) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1008906378532192310) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 7969930263337716285448) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 107761535320076) (lf 548883)) (node (lf 303139) (lf 864785697394393132) (lf 1153040265822011472) (lf 303139)) (node (lf 1548349) (lf 6346391615862070296604) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 13422395464) (lf 1826911) (lf 1826911))) (node (node (lf 22541666230281) (lf 3293515) (lf 8560226076996030562318) (lf 22541666230281)) (node (lf 101716168319113) (lf 1135014321366990912) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940561512599404548) (lf 138548935098396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 16845537300) (lf 15906676933) (lf 15906676933))) (node (node (lf 95668115988614) (lf 3408255) (lf 118759604551736) (lf 95668115988614)) (node (lf 1466419) (lf 810734797835190288) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 8265006128515753967656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17248936173) (lf 1130531060959739942) (lf 17248936173) (lf 17248936173))) (node (node (lf 100615985488007) (lf 783715955829489692) (lf 7969876235535350530084) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 9297861658262689251352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 900815588086579246) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862694456) (lf 7305550239107557474312) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8707601870102859120652) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 95668450983982) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 9297915703657241051164) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 138553498501216) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803497552822404) (lf 3391835) (lf 91269531746326) (lf 900803497552822404)) (node (lf 1417261) (lf 117660831105100) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 6715398556030482104350) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130512368188047382) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 100059182293008) (lf 127556637229126) (lf 12013723795)) (node (lf 64324987297813) (lf 900814488306286608) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 783720898263105580) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153052362330144976) (lf 1130512371275055172) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 48929945329673) (lf 13087506460) (lf 8560118003799113007142) (lf 48929945329673)) (node (lf 35737953542185) (lf 7895963151853741735960) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106505241) (lf 864790089602433076) (lf 48934106505241) (lf 48934106505241)) (node (lf 9335178535360133824700) (lf 127552476479496) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 1153051256375050252) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 963877534721294388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7895990175650529263644) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1130517864806744072) (lf 876645) (lf 876645))) (node (node (lf 24740152582155) (lf 3342691) (lf 6789149499130388987926) (lf 24740152582155)) (node (lf 11611185293) (lf 16913031292) (lf 11611185293) (lf 11611185293)) (node (lf 57729259970569) (lf 105563719991326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 13288824902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 878287699444989976) (lf 135254426697816) (lf 12147925139)) (node (lf 134702859460773) (lf 1135006070465789968) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443400389) (lf 864785691555921964) (lf 16443400389) (lf 16443400389)) (node (lf 139104664461493) (lf 140754334302278) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822186296669536392) (lf 900809546275553310) (lf 1153035866164822072) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 95667712540696) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627905540248) (lf 9298167918430513791028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 1153022668803866632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 17181032462) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 1135014320695902262) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197728441) (lf 9297978754052024352796) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 972862741059141644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3375481) (lf 129753378816036) (lf 17043571204107)) (node (lf 12819226791) (lf 1008889885857349648) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147913) (lf 774711499985092648) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944442740780) (lf 2097179) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 47830836387863) (lf 10939990040) (lf 7305658340891777351716) (lf 47830836387863)) (node (lf 65424633159703) (lf 622608) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269451923604) (lf 8265105209906579554348) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805928128694) (lf 1130534363923857512) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 846763051944411276) (lf 810740302842593320) (lf 1153040265016705092) (lf 846763051944411276)) (node (lf 516123) (lf 864774696439644184) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 138550679928886) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 8560262102494514708488) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 127552744914956) (lf 1204357)) (node (lf 1351843) (lf 107213927055404) (lf 1153051260938453072) (lf 1351843)) (node (lf 8389140541) (lf 7379409283991684235292) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 123158724870216) (lf 778327) (lf 778327))) (node (node (lf 79791760533807327459983364) (lf 3539277) (lf 101165002326036) (lf 79791760533807327459983364)) (node (lf 15637881001) (lf 13423370312) (lf 15637881001) (lf 15637881001)) (node (lf 12027736550504451858498) (lf 7084306415907579953182) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 1130511268542185492) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 98966985793588) (lf 135252279214136) (lf 44531361898505)) (node (lf 12148170899) (lf 1008893184392282128) (lf 12148170899) (lf 12148170899)) (node (lf 128656485138570) (lf 9298059825442386935848) (lf 128656485138570) (lf 128656485138570)) (node (lf 2105583) (lf 1130538757541249062) (lf 2105583) (lf 2105583))) (node (node (lf 7895918115861830975622) (lf 819744752848519196) (lf 8560181053094384680996) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7379409281792660979736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 11677564974) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 81372987424776) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3408169) (lf 7674674273965792755724) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7084324429206577840156) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 698136016694919176) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900812294652502148) (lf 3318163) (lf 118757322850326) (lf 900812294652502148)) (node (lf 59927477723173) (lf 138549404860492) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 7895990176750040891422) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1130534358420930582) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 5100560400) (lf 17181491270) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 819750793317302288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513254010118275088) (lf 9297942734051098345516) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577896691) (lf 1130533261996294212) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 963877533110681628) (lf 1153035864956862502) (lf 10330573028832560971784)) (node (lf 3825639465) (lf 6641602569237720039448) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 900818886621462580) (lf 6510288921) (lf 6510288921)) (node (lf 210014640521278) (lf 17180983304) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 6051207674188580175886) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 7084360458003596869660) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130531058946473992) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3342697) (lf 8560181045397803286550) (lf 42334217707533)) (node (lf 130303739076749) (lf 702645106632753168) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 109961766567966) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 14496235547) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 135255500439656) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 12214255632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836757) (lf 900814488574951468) (lf 14832836757) (lf 14832836757)) (node (lf 974963) (lf 1130531063778312272) (lf 974963) (lf 974963))) (node (node (lf 253979) (lf 86866519416862) (lf 1153049060304551992) (lf 253979)) (node (lf 7084382990303170461848) (lf 6715425574329711493144) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778315) (lf 8265006136212335362102) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 8560172030501967134728) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 7305649321597894688782) (lf 10134610055)) (node (lf 11342766245) (lf 107215269232704) (lf 11342766245) (lf 11342766245)) (node (lf 565315) (lf 8265006121918684200988) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130537656284774412) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3506553) (lf 17181212708) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 774704900767711248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 8264925063722461151272) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484325) (lf 1130504672546062372) (lf 16980484325) (lf 16980484325))) (node (node (lf 84022336846697872777953286) (lf 963853888912908312) (lf 9076545771971115532324) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 15033171984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 810743595539005486) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 1130534364192292972) (lf 7986913385) (lf 7986913385))) (node (node (lf 8117414155484147122316) (lf 92369916100648) (lf 7969930297422576746566) (lf 8117414155484147122316)) (node (lf 1548467) (lf 109961363914776) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 109964048269376) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8707908112678497615880) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 135249326424076) (lf 1204359)) (node (lf 1351717) (lf 963864889196724268) (lf 1153049062452035672) (lf 1351717)) (node (lf 4094009373) (lf 8264852999531353325596) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 14362001484) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3162451) (lf 127553281785876) (lf 79791760605869320014209028)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 8264898036627138740254) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1130533258775068692) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 86865915133968) (lf 118760409858116) (lf 1225023080250851340)) (node (lf 8929043885775664726162) (lf 900812289282998288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 123156577386536) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941737) (lf 1130517868027969592) (lf 1941737) (lf 1941737))) (node (node (lf 7896026205551422750854) (lf 900809546141335580) (lf 8781623046772594769956) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 8264852997332330070040) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 117659421818926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585126035516) (lf 8559964864919107715080) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 7969885229540465754124) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 878307492533633076) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 532543) (lf 7895981168451274506268) (lf 532543) (lf 532543)) (node (lf 141302345441489) (lf 10402988040) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9597722763) (lf 3473761) (lf 17181098006) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 14362632278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 810734799445983262) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 16845668388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 1335312) (lf 130855843250256) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 11677319184) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718232147) (lf 98967589650476) (lf 7718232147) (lf 7718232147)) (node (lf 8389566579) (lf 140754334285892) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307280507017) (lf 1135014318951071772) (lf 1153056755678101542) (lf 119307280507017)) (node (lf 4362543129) (lf 94568200896536) (lf 4362543129) (lf 4362543129)) (node (lf 14564384921) (lf 12080218164) (lf 14564384921) (lf 14564384921)) (node (lf 141304224555201) (lf 8560027915313891016712) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 107761669537806) (lf 2617319431)) (node (lf 57727112241189) (lf 100066497495094) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 7896017197248293535772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1130538755527983112) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3342701) (lf 9076843001849941131286) (lf 95118293049477)) (node (lf 61026049810471) (lf 783709901133381648) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125765) (lf 963857187447865374) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 16846225512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537312389) (lf 819744752580083736) (lf 17181802604) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 105558217064464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 9298059827641410191404) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 1044953871208480856) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 13087522846) (lf 1153030369411907652) (lf 1269899)) (node (lf 864792845495894168) (lf 98966247473176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 7896107283534492270646) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 7969885227341442498568) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 9076536752677232869390) (lf 13355901063)) (node (lf 11342766217) (lf 13087801408) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 8265042150715703230492) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 16845488142) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 118758396592166) (lf 9961448974183116652550)) (node (lf 12953444521) (lf 864776894657298448) (lf 12953444521) (lf 12953444521)) (node (lf 119311039013001) (lf 8264952085320225423400) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413930598572) (lf 1130534359360454692) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118207768879251) (lf 1134990677303123992) (lf 7969822192339821985828) (lf 118207768879251)) (node (lf 105015777091751) (lf 6346382606463792283672) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 100067235512366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 1130538762373087342) (lf 7986815033) (lf 7986815033))) (node (node (lf 10551960982613777399830) (lf 963862685005930536) (lf 8560262136579375169606) (lf 10551960982613777399830)) (node (lf 1564851) (lf 1134990677303197720) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 963875879145537600) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 1153051256106614792) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 548871) (lf 3522841) (lf 90169349013516) (lf 548871)) (node (lf 999903581552459918) (lf 783720904101576748) (lf 8560262142076933308496) (lf 999903581552459918)) (node (lf 2056363) (lf 9298122867041077215256) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 138551351017536) (lf 2072797) (lf 2072797))) (node (node (lf 22541129293831) (lf 3457353) (lf 7969885230639977381902) (lf 22541129293831)) (node (lf 12416524453) (lf 1008911876090257472) (lf 12416524453) (lf 12416524453)) (node (lf 11953940561512800755778) (lf 1134992876326453276) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 1130531059349127182) (lf 15638241477) (lf 15638241477))) (node (node (lf 86871016292486) (lf 3539325) (lf 107764488110136) (lf 86871016292486)) (node (lf 1581229) (lf 1134992876326060048) (lf 1581229) (lf 1581229)) (node (lf 8560226109437932765320) (lf 9297978760649094119464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 1130512369261789222) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782161559) (lf 878294296783290396) (lf 9076626836764408348708) (lf 118209782161559)) (node (lf 135802102669463) (lf 85772107743256) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 105564793733166) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 1152998479547695112) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1597579) (lf 3309861) (lf 7305649320498383061004) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 756690504405811228) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 1135030259721961548) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111941) (lf 3490135) (lf 7969732111551181389844) (lf 110512261111941)) (node (lf 15772016811) (lf 1597516) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 94568603549726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 1130494776001740822) (lf 7986798631) (lf 7986798631))) (node (node (lf 3422740499) (lf 107213926793232) (lf 17181474884) (lf 3422740499)) (node (lf 31339638464533) (lf 810742494416699408) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939109294114897932) (lf 6715398563727063498796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105577) (lf 1130537659237564472) (lf 2105577) (lf 2105577))) (node (node (lf 31337759301641) (lf 10469269532) (lf 1153049058962374692) (lf 31337759301641)) (node (lf 4362543159) (lf 7084306412609045069848) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 8264961099116549947444) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131196) (lf 108860778528776) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 8560262104693537964044) (lf 11074084997)) (node (lf 100616656707719) (lf 13087703092) (lf 100616656707719) (lf 100616656707719)) (node (lf 516143) (lf 7379481341585722294300) (lf 516143) (lf 516143)) (node (lf 1153045214564909264) (lf 1130511267736879112) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7969732112650693017622) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 15033983072) (lf 11611234445) (lf 11611234445)) (node (lf 44535120437257) (lf 819741998700740638) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 13153894427) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268876947) (lf 138546787147792) (lf 129756868477016) (lf 10268876947)) (node (lf 134702591025317) (lf 98961147199504) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 100067101294636) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 1130534361642156102) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 828746454143238280) (lf 810734798842003486) (lf 8560226100085774745656) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 123157382692916) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 8560036922513145774088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 129751902421006) (lf 2617434119)) (node (lf 57728185999397) (lf 963877534855512118) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575609) (lf 100066027552796) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 1130494775330652172) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3342703) (lf 114360215797796) (lf 774704907278172292)) (node (lf 11745452199) (lf 83567984181264) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614601) (lf 138549069316126) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590572) (lf 16509747227) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 47830433718291) (lf 900827138058944536) (lf 17181884534) (lf 47830433718291)) (node (lf 65424767508503) (lf 13422362640) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679371776148) (lf 117659287601196) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 135805189939383) (lf 1130538760896692312) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606860) (lf 774711505823563816) (lf 8707836088069808390212) (lf 10478164998020038606860)) (node (lf 499739) (lf 819738700165857304) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 1135007169977614390) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 8560226073697495678984) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 108861046964236) (lf 77978150488493595035746308)) (node (lf 319523) (lf 878307491996762156) (lf 8707908152260916215888) (lf 319523)) (node (lf 4362575925) (lf 6641539521041959993372) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1008916274136842312) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133852274697) (lf 3375437) (lf 8560262105793049591822) (lf 40133852274697)) (node (lf 128105521160357) (lf 109964249628744) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495621) (lf 8265105201110486532124) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 1130493676355878932) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3441023) (lf 127555697705016) (lf 783713206178758790)) (node (lf 3691421747) (lf 864777994168942608) (lf 3691421747) (lf 3691421747)) (node (lf 7181279307) (lf 900812289551695912) (lf 7181279307) (lf 7181279307)) (node (lf 1958125) (lf 1130533259983028262) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532423) (lf 810733698323603484) (lf 8560172045895129923620) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 6346391613663047041048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 109962840309806) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 7969633025762309292040) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8781388846397831544844) (lf 872488965)) (node (lf 6641602578041397330052) (lf 11677319203) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 6420241642551826022428) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 9298167937122211463254) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 900812293645844612) (lf 3440987) (lf 101165136543766) (lf 900812293645844612)) (node (lf 24741897609229) (lf 123156241842252) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7084333437505344225310) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1130517865746268182) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 107214597963792) (lf 129755660517446) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 11543085072) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 95669054717996) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 1130517868833275972) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 963856087935901724) (lf 9002839861568947552294) (lf 48932092846101)) (node (lf 35737953542169) (lf 8264898033328603856920) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 105565196386356) (lf 5973401625) (lf 5973401625)) (node (lf 7986864191) (lf 129751499767816) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 81373390077966) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 1008905283517022260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 972862740790706184) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3178857) (lf 7305658333195195957270) (lf 24740957888523)) (node (lf 15906218149) (lf 1135024764781297750) (lf 15906218149) (lf 15906218149)) (node (lf 57730333810761) (lf 8265006123018195828766) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 16845946950) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 711652308504789016) (lf 17181638744) (lf 86321931657349)) (node (lf 134702859460757) (lf 864791188308672528) (lf 134702859460757) (lf 134702859460757)) (node (lf 14161584277) (lf 105564659515436) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 972891879123910736) (lf 16980549813) (lf 16980549813))) (node (node (lf 972878684850667656) (lf 900806791725080606) (lf 8560262128882793775160) (lf 972878684850667656)) (node (lf 106115288703145) (lf 7895990173451506008088) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 7379562420672666271798) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 7305793433487435923464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 6125057700878335901710) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 900825483422752832) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 17248559293) (lf 864776895462899740) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 1130522263121756172) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226315) (lf 3408249) (lf 130852890460196) (lf 25839664226315)) (node (lf 11745419407) (lf 1134990677302771728) (lf 11745419407) (lf 11745419407)) (node (lf 119311039013061) (lf 8264916056523206393896) (lf 119311039013061) (lf 119311039013061)) (node (lf 16980484331) (lf 2097307) (lf 16980484331) (lf 16980484331))) (node (node (lf 47832447000599) (lf 10201096216) (lf 7969741127546529169444) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 123151745384464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854576788) (lf 9298167914032467279916) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1112522164304265398) (lf 1130537662458789992) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 819747502097350696) (lf 8707908145663846449220) (lf 990878240020267148)) (node (lf 417835) (lf 105563317338136) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 8707836055084459556872) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 129751768203276) (lf 1335429)) (node (lf 1368227) (lf 11544059948) (lf 1153056758496673872) (lf 1368227)) (node (lf 4094074925) (lf 711654508132024348) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 138551887888456) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 107762072190996) (lf 79791760605864921497911300)) (node (lf 15637749897) (lf 963880282359513160) (lf 15637749897) (lf 15637749897)) (node (lf 12027664485213765386246) (lf 7379454321087469649950) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 107212584452112) (lf 17181376568) (lf 44531361882121)) (node (lf 16308936883) (lf 1134993975837704208) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162635) (lf 11274911784) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958097) (lf 140754334040102) (lf 1958097) (lf 1958097))) (node (node (lf 7896026205551489900690) (lf 864780749122306076) (lf 9076689887159191650340) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 711652309108768792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 963865983540887598) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 82472499068936) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1153022669072302092) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1135002774548742190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7379472334386467536924) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 1130481580922486792) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1138699) (lf 3375457) (lf 127553416003606) (lf 1138699)) (node (lf 59926403915789) (lf 138546787221571) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 8264925058224903012382) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 1130537656955863062) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 10939367440) (lf 118761215164496) (lf 29139004497941)) (node (lf 101716973740197) (lf 864786790262095888) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791027728) (lf 7084360466799689891884) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 1008895937198424092) (lf 8560262118987189125158) (lf 84122774184073)) (node (lf 3825639449) (lf 6715389545532692463640) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 109963242962996) (lf 5973286937) (lf 5973286937)) (node (lf 210014103650366) (lf 6125057697579801018376) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1105927) (lf 3359035) (lf 90169483231246) (lf 1105927)) (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 864796144030826654) (lf 7379508363183486566428) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 1130533257969762312) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3178861) (lf 7969930271034297679894) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 711652306021711888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 8265042151815214858270) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 14496784472) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 783709901133471768) (lf 17181769832) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 1008906378532012048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449541) (lf 109962706092076) (lf 16443449541) (lf 16443449541)) (node (lf 974951) (lf 1130534362313244752) (lf 974951) (lf 974951))) (node (node (lf 1286299) (lf 107212987531294) (lf 7674737355146901635140) (lf 1286299)) (node (lf 864792845495992488) (lf 7084360455804573614104) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778267) (lf 9298023804341949300790) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 8707745983091911983112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7969732108252646506510) (lf 11208351879)) (node (lf 101716168335525) (lf 12885426211) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130538755796418572) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3187075) (lf 101166210285606) (lf 25840603750411)) (node (lf 11745468585) (lf 783712100156669968) (lf 11745468585) (lf 11745468585)) (node (lf 119310502109321) (lf 9297942731852075089960) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 891802896575283236) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 963877532842246168) (lf 1153012775078117412) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 16912449552) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 98967723868206) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 1130537662727225452) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302559) (lf 107213658619944) (lf 8560226107782356140102) (lf 1302559)) (node (lf 1548459) (lf 9298059816646293913624) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 8265042170506912530496) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9076842994153359736840) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 17181016076) (lf 1335431)) (node (lf 29140078370853) (lf 963877534184423468) (lf 1153056759033544792) (lf 29140078370853)) (node (lf 8389107757) (lf 9297870667660967264284) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 15033172044) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325703) (lf 3359063) (lf 129752305074196) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 1135017070347386952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 6420241643651337650206) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130537656821645332) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250851336) (lf 107212987154448) (lf 127556503011396) (lf 1225023080250851336)) (node (lf 1482805) (lf 92364077334544) (lf 1482805) (lf 1482805)) (node (lf 59928551661581) (lf 138549740404776) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919761) (lf 1130522266074546232) (lf 17248919761) (lf 17248919761))) (node (node (lf 1253401) (lf 900805692213452828) (lf 9002983975657512042532) (lf 1253401)) (node (lf 31339772813337) (lf 9297870665461944008728) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 123156980039726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088509751603462204) (lf 90169080578056) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 7969930265536739541004) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 98966985867316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 8264916049926136627228) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 16845438984) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476770955) (lf 3490145) (lf 6125057705276382412822) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 14362001475) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 98966650126366) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 11141341222) (lf 1908841) (lf 1908841))) (node (node (lf 10182836931263069331474) (lf 1597456) (lf 134154378182736) (lf 10182836931263069331474)) (node (lf 103916265447589) (lf 1008901980485435408) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470512451469747699730) (lf 8264952087519248678956) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679221) (lf 1130517868967493702) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094446217) (lf 756694358199435294) (lf 1153029269094957112) (lf 101715094446217)) (node (lf 3825541145) (lf 7895981166252251250712) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509769) (lf 963869282075770932) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1153011673687425032) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 108861181181966) (lf 4764803079)) (node (lf 31338833174537) (lf 12215148598) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 8264952078723155656732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 140754333794312) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3162479) (lf 91270471270436) (lf 774704907278172292)) (node (lf 61026049810447) (lf 810731499300257808) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147973) (lf 1008893184392658974) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 15838961772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147990677) (lf 864780748853870616) (lf 135255903092846) (lf 12147990677)) (node (lf 1499191) (lf 12885426192) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 11543347244) (lf 14832672917) (lf 14832672917)) (node (lf 7986896983) (lf 1130531064315183192) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286173) (lf 963859941058854942) (lf 7969930296323065118788) (lf 1286173)) (node (lf 864792845361676440) (lf 7896017195049270280216) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 7305793436785970806798) (lf 13356032135)) (node (lf 15637749927) (lf 963875879145439267) (lf 15637749927) (lf 15637749927)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879765196806) (lf 3416479) (lf 127554489745446) (lf 9961448981879765196806)) (node (lf 1433769) (lf 900805692213133328) (lf 1433769) (lf 1433769)) (node (lf 128107132035209) (lf 7084369471799921393704) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 1135014318682636312) (lf 8560118002699601379364) (lf 100615985504407)) (node (lf 105015777091735) (lf 6420169582758764707864) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 7896026214343152943150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986683961) (lf 1130538762775740532) (lf 7986683961) (lf 7986683961))) (node (node (lf 10551960982613777399822) (lf 963877533915988008) (lf 9076770970644182138950) (lf 10551960982613777399822)) (node (lf 1564843) (lf 117657945423896) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 1008911876090331200) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 78074720927756) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p33061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a32992c1810c3e1672991c1530c1215a2990c58b094536ce98f8db3083e34da98fc415081e10446a0531d808602ac00d80e28337066c84a81ad2219066e0d581b12135065e0cd801d032d4c6e98d931d21d60994887531d84d209ac870531b9f5a3e8c1338f9ea6330854026822ea62f10ec30985d2a62b0efc1dd8bd6a62704a40b053118c021714320530f8bf6035487c86e3057e4c36481884391d2210a985c695046d153e2a785f0a61302f406f53078e6a1d42982c7350d221d42103c3f907e61874103504381aa410a981c69502be08da908c451071948260948194a39311dc3638499919e23dc43d8498a38f035464248d590be23528e2d1c52422481c3c291c68447083401c82b7044547168e492090f0647128e4c7870f024722980c15f06ad4bfe05e81088ee302f4082476d817a038a32ec7930f8119263b6865d0ee1052e0a592f684ab1ae412a46478c92176c32352fd922621761f8886d10b94bee1b8890f10a723cc42952f98c12158c23252f78c12119297ac76b0ed20e2c2cd52f3870e166a0f9c1d703e54bc630e8640a5df07740eb80e0a5db02f408352d980be4b62975c36504814ba600f866ca5cf1aa4972c47709314b8e23b806b09354b86189840aa5bf20a43ee482390464b7647c87dea5b720a446752d988ee126404b92d790f623dc3ee52d589a612e47244e9f9e4e0c9c74f47398cda1e5439c85f0a5a70fc4430890b10ad23f621c845c8fa323f43e888b90c5123c6480878d0fa71f4c478448988ea1222802c0390082401224ac47709294b4647b887aa59f0d9468052cd841a088a965c06f01594b2623a8675098a1222963c3270cee00f411252c58e9e1ea2074c1810c3e0822072c0e5002603a295dc52f0239491e22992468ba7174c314529583aa11040b581fca42710e4909474b8e961d1433647b18eb21ec287cc41f0dc61e72856c62b0ba71184293c8bf118221a2102c1d90409148e29185d30a4d1eae2c0928510310a363c987a90f561cd4345866c816b08540238693068e0a3411a40b3816a004405947c980de02ca3e3c00f0f921f1a751c0c101c5164e2c985f084ff01f413f48038c5612ae3db84a5a46222da141c8f3100509fe23f85970d6e12aa086c21707060a0c129408780b6017402f805900ae021c82f90b121f20bbc10b92c3225a043435c91330efa442413d838304990436961912d042e4aec12a910907161df489940898cee088a043c05b00ba016402b847f010e3a8c82990ad05de1aec08684ab252a187c2298204810f045c02e805900ae021c83090fb05de1aec9619295257644e41c5910b0efa4502043c087010a022402e805900ae129435d92ad257609fc96392c3257f4afc832427f8d764aec95682ef04fe4afe831878720b54aee10b92c4a55b11fc956427f842e1aec177906509ca09fc95d92bea58f4a5435d847f021a064425552c584f60e0c12952bba576094a2aec58b095115362a6855d0be14b0e10b86af04fe0942960c38b0edd0c6e18d840aa57f11fc27286ad0951484e20a8460a397484c8e291c70ef6472a909d2bf240e1dfc90952bf8f0e1df490552bd8252066295dc187175121564728854894b015c25292bb21f9129623f84a4a577015c95890ff08fe4af425586b725754af602b92b121fe165c95dc77b22054ae626f92ae8feb23e43fa48df91ee237a95bc69500aa124243bc8b510ed4ad647c88228edf1cd43b752b3863e0f62252c58d09c61292958c4e5255f1ab495252ad8b1a138c25452ab8b161dba954c02d018f077406342ed85da0b9c20552a788fe1292952c47f094d4a7e23f92a48fb3207c31587d91185205694f8814a54b1aec25352a3842e0952915c60524554a8621781f0a53f242c45b529d82ba052c0164157828e055c01641f18c1207c294dc6b7253311fc255529788fe1aec2555295842e1aec12a528383ae4a0a949c14110ea1fde47287f691b323ac46c52918f261eaa947c8f910e14a3635d8252a51723644758872913f242c44f52898fde22e241fc8ff107d4a1e91c88b8914f230445352858fa6228a93ec1d724f94a0e21281f2a5032134479880ca4fb182c93e527f90e223e4468527d886607ca93dc74108361e6a93cc84d11e6240293bc6510ed5242691289048fb71f6c48487b6a4eb48c447d5273921a49c691c926588324992937c39708060bd2936c2190436102a935c45f245a1eda934c7770eea4512933c25d21e549962ff87410f351f563ea87ed0239202e43187ef91fe202a3ebc7d70fdd498e20a84111ab94986199925f90c6212e47f884aa4bb120424185f0a4b71e6c098873b0ad149661899257854210a4205525583a617fc0f25253a472218a928c42b249f0544232524d879a073a925c5ff0f3549260ac81d0a48f07640bf8204a48b2084414c8f71051042e085801b0219490e48988c588ba21ae3ec886a8f8b1f14462864ea48318643db48479216211a91fc129005948f60ec8206a47715042b4523991fe23f291bc861246b242c40a523392222076460881ca463242c484522f88c248b6484890b10c148ae21781f2a45310e4913c41303a61184068886903ce48963eb88108fd7202c47f87ea83e3075c0a981f088cb075c0f8446388ca0f84231522383a617e420981e48c5f0754309843b03f918b631785cf0c59) (ReplayFast.packedGroup 6 0x4c0e87584b921c94bd687484b721c946963c391a4a58b187491e490b8f0e464a0f7c60503dd23fe17886b504a123de47b9193095e463247bc4c3096e462a479c7f7001d23ae35d84a891d31ab425448cd834a4db2465c6b925e9094e13d82529193085498148c18d424d3245fc6a10e0922d620f930e9167010c9e248b180da4f12456c06b266922ae035937c81130834044486d8f264b123d8c6150f6107960e981e483f307540fc41ff83aa07fa113c20d044d0896106822483cf074c0f341e983a607a20f0c1d303c1078e0e981e2890f11d4243448d88ea12320fec1d503f907ee0ea81fa8487083c121449b88ee126a11fc20f047d08f6107823c893b11dc24e448b8992122a40fc86d103d204e4368812900f21b440347f190da1fc242dc8c110b5222646088be90bf230444448059182201214fc85f053d1f3e42f87ce8fc7217c3f1483b916a20ea3e6c8b50f99220e45a8882912723a4449488791d2221a41cc8e910711fb647487ec909b23cc426483791e620da42cc8ff10b11f2e47f87ca912323fc448488b9216222a427c90b109d226e475889a8a7f23dc29f451191ee14423e1c8f70f85193e466864e913b232c327488d9192193a2ecc8b30bb1222e45585d890b722c42ec4859915a176229fc89d0a7d144644585109077223428843f190b60fc23e5c85907e10a7e41d829e801f1f2c00747c38f86003a3e6c7cd001d1f3e3e7800ea6e7075c9b9536180ca4d82994c5b926514d4e0359352872b11fc1ca435d88fe0d72985c2152615088e33e8222a5cf01ac9735005807a4012074c1d901d14b1e13392c6a55b01f4956522b83ae48aa097c1db025d0aae10c82aa84a3085c128424f842e093a28ac4810a2907b60eb81ec83df075c0f741f583ae07d211bc215046d08d610a8234846308541184233842a08ca126c21704991b663cb86d88f531e4c3d447a78f261e9a3d2c7930f4912a623f84a8863b086c18e422f842a08ba101c1d9040508260ec82088403076410047ad8f261eb2925c4212495124623e84908b2f1adc2cb410d80f60432164c21905914d9e03b9366a56f11f495b53d180ca01ac83743ff88060ffc1c753cf805a197c12847c984fa1f229e6c28125194f2e038821704fa0bbc12853c989d64a929e3c4e125494f1614980aa891700fc24553c380e64f0635992a4a53f13ac039929ea77f13ac23f858b07294ef63468380a77718742e653b988a24962408c81107e2230442d535980e20a049ac483390be20ca9b5c26126d50dde1bb840aa76f1c8416b53b588e20f729d9c66b0cc21da29d8c6b10ed14ebe1af82d0a5b74b6c36353ad8d3612629d5c04909ee4cca9d4c0c50211200e3088802893311dc24c53a78156004c08453a58f8e21f299bc367266d4e8e10b83850d72093a129c21704a609441bb82eca6b3085c9ac53218d6e4c82245c4750cea122a9d0c27b251922be405845a8abf11dc457454f8abe153a9cfc475091509061078240a6d7083c34e936a85931b5c164539d885a102a9cdc27b07060f729ccc3870c914d36107936105c24d321c5c2d925fd095603d821707160952946c21725194e5e01881ad013122be2bb849a9147176445188f3115d4a361c1928ca72b03042f8539386be19229acc6b926b14e4639a93898d721da246ac7e311aa1b1a47cc125034a05e2470c1bf271116462ca85908b2f11fc03e85970951231e382864f11c223e446348e580ce23929c7c6ad094f11fc03984a6a71b07dc0ca47e591ee1f92471c8eb11c54e2e0e09389808a02c2473c83310be239a42bc90b10ae0fc29c3c30501bd4e16214835a858f083c1af82c70786090c9c1c2d906154dfe9bf8094a7030a5c059464b8c964b929bfc7e310be221424bc477092d4df61b19352a6f7070402280aca6f31cd43b5537788fe1ab427684a6a6eb085c946456f836e02c22b5c56b0bba15ba9b9c60903dd4dc636686550ed14dbe357828525d713e4975536d807e0494245817910de1fe647b87f8a6d70d8c120438188fa013c248409d841e02721bdc6cf0dd10b1e1bd8381058d4da60928178a6cf0bbc961536586f2102a9b1c2d902114cd623b836d266a4d4c9a1d343110516462c885f08abb11fc35584e90ab94d8635092e485930ba416480c305554d7e47c88c70c9d4d7610b8252a6b71ab426f92eb8d0e1b32353c20f00ba027635392ea8137026c000809ca6b30e1412952bd88ea00d424541b983724af296ec2a7081521c696e8870a6af00d42d053558e6a1da29a9c20f0d520902086c6af02194d4623b82d109354d3e2c78648a69b220c9a1823ea6970bc49615349838a4d1e14980b285a315c432442c785a20b1c2055345a51e21f29a1c8b5106121ee43788f710f64b929a0c2d301c54c2616881eb2611168623a867f0915167e2cf85e30b414cfe03f929ea67b16f499dc5410b394cde23a8069096615ec99a933702f14ce602d8179000a0262995c36d26554cde3ff8880a66b1a942bd849a8fc322d43f05333837a01bc05843958d6e01cc254439387260ff41ca533180861db2997c6850d994b1e10692c6a657083c99547e791d61f9a996c01103294cae34e80670481128e23f84a291cb083c09281a306c609040bc882f0fff23943ff435d80f2129a1acc35d07ea0d62994c601264f186c320528d80fe)) (q (ReplayFast.packedGroup 6 0xb1e87682d32639065e1ee82c707bd048e9478063041e07dc0ca81972412048c1af824301ee1f1c8119025007e400a811d3c5006e4292485c06f037622cc81480b901f607dc0ca92090246242c8534aeb80de126481580b901f607dc0ca9209024642a4485c0370f9d23de30187a4915b018c1079007017203ec0fb81952412048c99a90928fcb0de40cc476f80ce4daa0bac47501724f1401d817510dd126602180aa87ff222c40441758fca1f0c07d8123271903b6076817486cb43849b590aa813b0a5c04e427f8c02159a077c4f72315029e35b9354814716d42d38aea813b027c0518257095a0a4c04e80a722e245fc9f8919509d60d948cc40a7813a0a4c12b809f095a03bc837907106c64f5c053907481df027404f80a301de09fc34b869b253245b213fc29322d209fc8b5867500c2095c256878722de13ac8e4916c84ff13dc83b40ef8526095c25680ef04fe0ffc8bd88ad27ae4e4c8c343ff814613ac8be8365a5360d9213fc69d00c2095c256936b06c620c44148883119e4b9c3c3827f09d60ffa13fd023231903be030829304ae12b427084f701de45ec8be88ad11824f5c8c3918306be1ac43c0876f230903be030936b1062220c973890a813b0a4c04f8257095a0274837907920e21a74053907527a2126447b40a789d64fda04ec29304ae027c256809d219242fc860869d014e431497392d1119e03bc9ec90c281df13dc3c390c6814f0a4c051929b21950276149809f014602a412b84ad04fe029c04e919522e245fc8c7847700ca4b9c107905127ae21f4442835f1066066411f8123025242a401f87c701de0eac574409d84ae02748b6916b00ca1a6c9f292e4813b095c828809d22f64fd48bc409d80c6095c82a8241013a0d7c83992e725a2233c9ec8649232141ce3249196a0ab20c44148883119e4b9c1ffd3d92315029e13f83ff013e43ac14980a30152029c12b84ad20e645ec8b4869b25ce4f5c968835f119e0664011934120aa4602839c4f720e641de3c3916ea0e713dc05180a9014e095c25690510f0e464c97393d725a20d7c467819900464d048cd90558ce21b1a13fc293013e13ac82a917d04fe0d9282ad0eb0f0e1df413f91a0a0471a74120882927a50ffe149809f014602a412b84ad21ce0ffc83b902325524ffc82a916d27da45aa82ac20f20e6415423a918aa7ff409c810902527fb1a6c9fad2e727cb4b449e9c8cf27b1415605c806320a241cc8c5803b20a94aa62568257015241dc27b878720f5408e8bd916920e6408a83dd19322de41cc8145077a32a45c4815907380c602e408992e727ae21fc1af87e7032e07dc07d43ff8526027c05180a9014e439c27584e107fd41569e2886f10521f0c120812306be06621ffc47f20aa41cc09492090332114c94c827f247a19841ff85e5255141ce84990e1035e43a282ad3e121c64f9457348f78d8e4f64339878720e641ec2ab9076813f415404f88f727a642aa9e2c03b27894f9e39a93b0a7a72fd4709816f02da376c9fa8cd4a6070fcc1cb5055813e415405952f5809241f63438490a0ab0a5c98150518d3a1aa48ca42858d561b3204fd3e7038a4f4c83891a511ee4bd404f804320a20a1483c877d20fa1ae43b487830e6a41ea828d05520de067c83a81c1038a41c49fe9079052e41c41b19051024a41d403492e711021ffc0bc857b20fa1aac997835920f60cac6db53d3a7ce469497a809f008623dc9ff81c5050a439403290ab21c2437c1b192e70d52221441993d304854ffe02193ff280301c413e80aea7ff071487290ab21c243ac86f93fd86c609849eb53fb884a11929fcc44f04014fde3c39076a7eb114c10053f186c64f5a9f3d1a525ea4f9a9f1c0c101c14bd687392f527e14dc635593709afb36740b98d7c850b0a1403880aea5eb46949f181c125e94f8e87393e3038a155c1ac85c721264384878832b1b8e14c45a453f396920ec45af53e3a34a4bd204fd0e7013e4f8c9f8d1a521ca12bc871487b80764f1434d887aa7df09f403888fea7db1a6c032803b10f64f12865d0c921821df486553e9903e176204fc09f27d207040e2855706b236dc8709093065643c29f4d1a527d14fae30e8202a7d3027c9f3c8f726da384a9ddc063041e424c80390ab024a00dc9bec0b90f8d4db687290e90aee42aa975d17d233209848b751a580e64a9a1b2d1a5230e1dec8bf409fa60623dc873936d013e01c49be81c527c24bac3558364a6fb4db403992f486cb0e4c87090df06ca2d529b6d303052e4db40e2855725d61aac87090f30ef243c29b6d30311d24bd697a90e6a607439c9b6807326054db69be90e69def3bdc77c85f0a4df1144937436586c60d94865530f8a361222325c64b091123de47b930f00864f8c87348f780de4db4474930f0092005487388f7037a06540cc8453277648f29f2c51b200d4db6873930f0092010c9b693e396ce4f8682b8113200d4db6037936ca7bb49fc9ec536da54e4db48ca84c523154c3e037930f27ba02c40dd90e0a7bb4c3c9ee53dfa7b219d401f88d1251e4e7a9eec29321c14f6e34d92e4a7b319d436353d7a5ce4f569a19352a61f4c3c0378297015d4f4e170871121dd4c3e037930f037a02b29e2c51b25914df69539302a6db12e4257918ea69b1a342485335806e1f1a8d2c77f23494c3e874878721d5) (ReplayFast.packedGroup 6 0xfbc199543fa7a2218aa1ec24924211bde21e845c8de31bdc378866ca87710f4a0bc615282d50e63ac9437887a1ed2a1ac8a70b0150ce91894318c224db2a17c617246250b62249416a83310c4a0c542b875a1172a14c22906a5509e1898356a84b23ec91894238c324db2a10d2530f39505620d9414a83f170432354198c065062a0ec6910921506e39586408a8b151409754198f725012a0bc7590f695056199884d12021e6aa09d27d0c160b4c948541182a20d5aa07c5410b35503639d8356a81708ec1b74ddd8eb21d6c6ee54098c361704321540782b20d5aa02c6f92521500e48293ff911218929fbc75b274a4db29f8c61d248d4fb62d3862ca7cf11243da923303fd4f9635b84a2a7af04dc0f253d3921a4f4691c927aa777057c23253b5a4ea1e6a9d2c78d273b1f4c487539390b624422a5c54b0be14e4630293faa71b0ac43e553778ec61ed29b6c4430eb61ed29b5c30f10ad4d8e30d93629127224c29053638b72190a9b0c7d31201224e449880e914f229c488535d8d6e129a9acc6930461149648188930a494d162b4856500a64d3299ac051045d4c3e0b1875307214bae3029282a5bf18140f952d780fa4a9a965c44b079611ca95dc0d501ea07fc95d90cf8fda206a7cdc45106ee0bd27ccd0cf1f3601ac0348f989f37433c7e180671f35433e02d805d00be433a960c05d097e1aa404c92d709354aa63448047046548fe03a923ea5371aa411f484986264e7204dc67700661f7c3ee92b5105202241128851082e0a7417240878132021c04d42e58d3a01744288241061e10fc3e5884905c94a5e03c93c0a39303bc3ee51a190ae20f415f519f809a08ca8cec4690815208e4118224a2d701448b548c18d0623028cdc61f24790c7639b831ca05f1a5402a902ea32f014434983510469464e431845ea32300d404c518f84ee4a328c6c287068e08d28c5c02f0d32045c2c3c8d5012d16162c385850be1461e17792fea3070b8442848c99192037a8c0c1a1013145e634c91c8a2eb1a1c2788380a17f1a1c85f516b851e1a248b4c3450469439619490e4a1e31a0c24450e58d020892865c683261d43261898390a18f0d8c68050c580fe094a861c6a300ba0454170809725be08fa274c6ad09d21b32860c2cb04a6194411a8233066e0b14176840b06fa0932165c2cb067e08ba85fc4df092142ae35d8250a1530b1420550a780b24d8496b8094a14b01c40585093837a4b2a43dc06d017a21ea83dc03f064e089283cc06706c6090283bc693046941d61898451072141ce2ed859ca0e31944952506f82b248ea82ac17d025d41462f18640a05f4d741288235277208ca816c6950469409e02484f3015d409634a8232a0430b341195003824a02e401b8ad895d701bc0dd80aa95b311dc9d2855e89db01cc27680ae921701cc9bb48e7809213e405748c180824e7a428c69d04c608fa191c7df0fba4ad44148225259a08fc120841706460a7421f87cb10a20dc2456c05d04c64e5a43dc6a900d620a49b1823e8e1b00b40c481048daf4f749e2455f80d2157a352c6b92581000e00190568c9715dc860446d8dae065a153c03b0a360a9a1c3c62910b222e2153c5351132225c94792d10c9505d6189835281ff1ae412840a7854e19b204fc12f0059000e001809f21ce05d41c380a700ca12b49ac90f30d4a4b9443e928f050201c487580ff21d213dc0e290e3278a126480343878006029c87090eb0efa1e0c879939121e10d969a29360858f0d0c23683de832f02fc15540ff81fe43aa0bac00321ca01c494b40ffa0461dec9ac90f281f721bc077d2d125cd000e82b8003014f1c9c87a409d91ce090a001c09d013e029c00180ef01f6437c87490eb013e13dc25690e725ce2214419887d0d52019423b80ff0226438c855817526d6065c87040ff813e12b487392e710fa4a3c0328885106613dc87193c50d5211dc07f90e1058e065e2ad8ebb1d7a401c878877521e643d42388196858f439c0bad28f2776424c01f92c90a320b1a091c519259103fe13093d707562b6207dd0df00ca12b49738885106643a40e2836521d503be04f80ef09d64392077c0a721d1000e053809d013e12b4873806f070e12649f080ef00ca22b4001917110f64082001c09f090a0194873847700de12649f084ad041e1aa4973887d10fe221494787e710662bac091817501f603fc00182e1259240bc28c902d0e1a40c2456c8ad22de13dc8b548ad80ca124c23b806f093212b410786a925ce21f443f88850fce20cc57588ad09ee40940919050915b41ec48592ea81df03bc8b684eb22dd03be077838700de083c03188ad09d646540ba9026915b018c107919902ea40a2077c8ad09d603ba456d19309c246321c3c4ad037a06ec8cc916f25d645f43c1869d00c61df48cf91a127ce467446082e1232608fc270882927a64632053c3872006027c2d284850a0643ac3c0877b21e6029c8784387870e437c04f85a50926140c25688aca0a302e407d48ada1d61e04878856325ce22043ff849300ca1694875877b21564db484990f3272623e21c3c09d20a222b48b887870ef645a48ba838722ed22b6873806f09324f8423b809f095a4b9c43e887f0fce22b2828c1bb204743ac3c390e0a007169404f90030a06463c039877b25364642801c09f09c243921c3c3872769))) (q (q (ReplayFast.packedGroup 6 0x974832557588ca55d40f940a7a4da029c2055577887610dc6645569887255a2abac04b01c555ce0f9846500961db2ab8d53f2adf202c231556da4721fbca278375187d55ae11d9058aad310dc6c0556781ea07faab2c40306b5558e085955d20d9558646c8824aabb55746cf555f9a320dd4615555d81ea3392aadc205247a01d408450a988520cdc854555980460662922d2450449555e038824caaab057c0fa529d8c124a72a82c6e32a09554e92581310e7615aaaa8c225248a0902a49c5c92925553e21d81feaa9b218caa5c7ef06e922d620a944f116a241c1f5954990d61182aa3c45308155516421945485470a8c36c5021809a40829ddc42b2775550e0b9861703f955064358e6eaa7f17fca52440388060b5aa83c21d0579541606a82bea5770354a5e50c1888a4aea153c4af054d09de13b90c09193015446454f389725412a73c69d29cd531e0eb94c6a9af0174a6b54d5897e5352862c6bb218945e625c91788daf131436b54a78d02541aa09c05f29e550462a094a6a7cf18649f353d7885650428c1c4312825432e20c93d6810f00bc04348ad89aa22b23f2c05d230500e601c90ca825b04b43f25341809e4d0229fc47b0a7d0a7e108829e907711e441d451188f21442a64c41d299154b630c952ca6ef110c9bb550d884254328c3c077230d43c602090f0a53701ac94d54cb8d26532a9abc4cb26ad168601f85a0a8a7107ca2953bb8c124eea352c58f0d490b2e14382caa64311fc990530980964c22a9ec44f2589527e21281f082570cf4095502580aa4092a31c42728c54aa6305949e85230a4495452f589f24bd2475c07f11d54c2e02a930aaa73112491a92312a7154ee22794b2aa731864a9681fd0ea6058c2ce545da8ba0ae2a64c5fd299154de30e85c70c8554d62fe845f10165322a99c5f9083216d43149289298954c60f9818f01c54a7623281f3017a4a72a97c15d03e954b622487b4a81b10842ff87ef24720794a06924aaa5710b40ac874f06ad54a61229210a6ef18549bb55278c2a10f43ac94891cdd5496208845a86eb17f41ba55238c2218a2a90c60f0bf218a2737c3bd08c539b67378e6d0be11eae3d581fcaa3f0e8c231551d83fe433c08f551b885607c2479c0b9006e23caa8cc61702da07f2a8bc61d0f7e1912a8ac6292a2712943da55118ba2173c21e8759286b50d43da550f82fe114c1c6550d8bfe079a1bac0d303cd0dce023828928c90c761ba83e906e504ae095831c90a30174428550ba51e23029c7c4f9271d54262c58648aa0f0cb4112550580d645e2a81c28706ad4b6e96d823e9daf3b2476b84b11d995406020868325994ba601092e8a0f71a0c83d52b3833e4acaa7fc675091153f626d934c85ab013416a54fb80aa5192a7cc18703950b5634782d5046535f61708d7d196551961679464a31b1a4c8c654f7931a034450354f5a48a4b32977c04f25dd53ce25a92e4a9e3096c04b54ef8d46131412e86d6a9db463411a94eb868a15a2a74c61903fd539e33882630d8d53962ff84210f39538e91b845ea15701fc855518b89a619dc134918aa9c3210c43354df8c32508c9199294a75f20a49689353275e126a479c8f302814b060d4857725813b6e76d8ec896cb2d9457f80d9165952660289498a9bb036459254db80be126aa6cc3850ed51a3634684ef0921535602f826529a9535e12f94d5836202626aac2e11b2930de5968c3701a635529e0c4e327813b6e76684b31db5534e30983e4a6d315c41af805b03424da2a68c6af04a1533e2c58390a99b10ec22f486d8c0e10b4436502f8d7601fc81754cb868e08c2a64c0d903cd531e30480c5017a17c41fd81f2a98b17e49eb418fa4fa012ca45418b8316063c01654c38c22074c2fc8858a98315042dd8566a9330d44a4c474d8dea1bbc33647478e8e1d3433654bf8c2250c42528628a97b023409054bb88a6187c0c88204a97317e4a5254b788a605fc10054b58c3e060410154b38c3e060410254b18bf252949448628a95f17e4a5294ada51218aa3f8c7f1118552ae0488120a95317ac2f2859c87cb07fc161c8150c510af616183e50579529e2de9492a94b107406881e6a94747847f384b523ed528636a8514a93f10cc3d454518c165142a45c60b291551061d89440a93b05441ac545588225152a4dc60b08661ea439087aca9331a4c11b548d8c165232a4bc15326e543e62fa90f8a8cf10aca3354958bea500c87c542d8c2e50b2a49c1530acd524643585d8a91f1814928548d82a2522e2198464a91348b43da54878c36170432054638c06518aa42c84705c5520e35c824ea90317dc93d547f853a22d2a3ec547025d51ee02280aea8f3109c3de92caa8ef109c948547588460f44239547380ee0932a38c0d9057d51be3a0878ca8db165c475838ea4831124920546b8b8e191aa34c417043e0ed419a546782a207b2a32c68f04655036098940ca8c71ef494852fd8eb60c3c97e87b4a8c301ec126545f8d1e08c293cd279066107a6a29890903d14d8e3009362a8bb0fbc198545b884a11caa2cc23128af1a4c34787aca8ab0a7415f54538dc617ec3cf545188664a42a27c5fb21f1513621981f0a8831044a20886308ba0fac1f4944b857e0ccc4268840a88320fc4259440a8931174a23c3e9066151161f48332a887186c3225441857e) (ReplayFast.packedGroup 6 0xefc5f4555d8ea6058caae41e381a6078aadbc42106e956963ac93e6ab47108492a558f9b0232dca6f8bd0ab1308ec882556b81ea55aa6f7c7591bdd56062598fdaaafb32745d794df1a090a7e21085ff053d558e0468e3caabf081403a923caaab02ac24c804503d954ae47d923126ed541e6829581193a1d6c9f350358f82453a7e4c04301591b0e3618fc89f7f3efc575806f0026005481a819884a31ae403b8250a93b24349bb540baa1a1fac08c53a78c2e11249bb81732939495e92b826504be437a92bcfa104b23e7a81bc447282d100e183840286730ce420550358c3e556a7dfc2011c5f01b49d34ce984ce437a201c4031c0930261d490f6980b006c070440388b2100a558d549120d26e6186835a86e305ac1b8481b811e16dc0da47b38c125552201d3bb08051e2e30c92948ddb17ec28e879c8d873efc12e8ff888070bec21e80bb0d86100c6048da31cde549c4308e2f246a52ecab38ce88807100c36187c1073210f405d841508b63bbc430923524621bb4ab1843d0732105422d886324721fbc7788313085252ec22990a90f16549c647478ba4aa492c098957c8ddb2f44ab39417173a52ec60246c3880602ec18283dc88071f0405d9117060a563a1f1c0d308050c7618e83b9074a341218ecbe907462eba188c08d1f450b8e20a879a84db1f0488b40f38cba3bc205dc0f302a2522c05d41779086206a093cca92ace34ca079c0f3024e10f40bb8399078e56dc430886324621fbc1f1875b0f6a173c6458375294a358a0bbc0f30176049c21e846110c6322c0ac9506824f104c2088c3e81e709b405d82fb0df20f1c1e98399085a10f40cf815908c621844318865246a48c442787ef0fa60b8cad2955f2b464ddc3ad823b2b92559ca0587b3063a03cc1868213024e0c44380870302ee1fec376835b0e761e2c361935f15620dd44dc46ed885a0d1c375c6070f5909b60ac826c8c9b22bc0f042e3ab12104c62782e318d509b605d826d062654aa201c6ed0c9a1baa136c2fb060a09b21b7c36f0f6509b620195890176118c43187ef04da0f8e63584132b4909b6ac4846310c61fbc430923104da10f4627875b0826495a136d58908c6218c3f78861109e48c4216843d05c6572c1368353061a5732171c43d07c509b610e958908c6218491888671072218c3f7843d2b9608ec13682e3022a0b3481b872b2069572e615875b24af495c0f344038176562406486f9080637acae58d9e87c70f8c2098c2b2b9b1d6ca0555cb88c60874433883905c6044468e823b04d90b8e430843d05c63472ae4c8630fde218421e82e32abd571e0ac8358880710a42018352ab8b0f1ca7c40bb817638b2ae1c6db057d52ae29694aaab835384a2a55bfab320dd2146d25d051908ae1158352aa0f1fbc303841306ea20fc2168d630e9e03443d683590db6541aaa6d54d08c556de22d9525082630faad3c41306e902eea8d80bb0732105421e845f10c61fbc64583751c3d562e089914285c71d6c1714271847609c2ac0ccf501ea3272ab6c06d00ea072292bc5cf0f6902ee05d8415087a118443192391ad2513c70f4847882a10ec4234143a4ae352209fc1850942167a002c143000a04faaaed52d293b48cc0fe530faa5a4c3c0fe484788c2218c3f78846a7af08741ac524fab7e323a6ccc3bb08c5211610d95848faf0e8c53440bb85f602ea14fc79d1212543205dc29f0176211420a843d08c2218c91c883f10c248d418995670fae10ac0a893d7249e0d4c39d8ca9043a1e6c14e82b90be656023ebc43d082a118443092352ace218c3f795bd082a10f4230886124620c4c229950f02fe08e41c887530f6a183410480eb0fad02ee14f831301764f5c39d8415087a118443192390f3617cc92840bb882a3664627843d017611826ccc29f087210a4189841508c2218ca068c8a908b34cc45a8d98853f55a4422841508c2218c91c829f249e5574ab4841508c2218491a94e919c9495ea118ca8a49f10aca33924f0bb617cc3cd873b27ae52741fe9256aacf1864ab3429f908a55a420a846110c61fbcad387990f82562a05dc5ff08520ab443195b70fde48e4a86837524961e7405d8679053d21161828844a90b01b405748458f321f04ac491168faf1054a42921310c655b46b147d58faa206a08ec11d0fae2112adfd53f1ad956f6654953f183956ee699953f189d569ead38d48ab7305ec2a248479ad254fc64542e3909e211c11d83a305c523760e881cb00de02ba368c5bd0a824c8a139c0910d8a09ca14fc6d1053e237437455b790c621840e9940d061a215a1b7c3ef05ba0dbaadac44503fd495e91e804d0ed9076e0ed831524ad56ce2ff84212b5a0792ac3c1032b0d56c682d947321ed56be11d90f6ab5b242492555ab9086203a12ac255053556a6acf9466ab4f54fc63542e3a8160fbc17155a598d60dd46f255a3989e0dd46cc55a18ee200443b6559fa47a02f4aad54858872484c14e948510c1567694586e8ab3705240ad802cab33202c2305597a46e1182acac43b077a538ca8c559386b240942b5530188564c02ac8d23703fd563e1dd83bd175d56360c58204ab170e9c88b55899bd60e8c68e5587820200b2402c80510d1561618a802cab07218c3f7953eab0303240fa557f85aa0d6aabec73b06b555ee89c90e704ba43eaabcd05920ae)) (q (ReplayFast.packedGroup 6 0x402c1ee828704f60a541498257200e402480a92451f090c76a8393d7105a03c418e927d024e100c5f895c8aa1335440688c74863b542418e433dab76218218ed3d72a0e03c42168793024e100c18e95ff03ae182ca4583dd2b061c9c887957d0e421eb419e949905da573c8705583831e5144391931d0eda442c7d1811520b5541eae6840301e2049c17e83d12a0e52346f58349201655561d48d1caa0f100c078948d01c9540e20882baa9d3540c1ad543d86ae01441aa524f803600440715161804e006406f4d6d8c3211240fe46eb885a1d3c3754be9808650025c5c44929d103c671693d701e22e2caea8403078a0f1ca5d95e307321f049dd960124622fa4231843d10c61fbca0b924e97d3581463a8fb501a2580c80f410388aa040a5c5ce2d27762fa4a1e812727ae100c6b68b8b05fe45841dc95c8a2c3107cac18c2a9adb4f5c7024be9a87a03c4a8394bb27ae100c6b64847a96e0bbca87482d9bd638141d28c00868310acafc4103aaaa040c037820085d72fa4023835281e338b420193d72baa57ec3e080f11952333c20f8df110c61fbc9dd95bc81e33bbc07983c5078e049c228831306be0b6420183410856102c17682eb05d244148b0906d0d4603c4121882d11c61c14367915d0e46450c0898115203e4c747da43419dde03cc20183c5078e049c22883130c3211244239601171648d491894e903fa54b40b18753072e0bb41a090a3034206947da914f0166580c27e958b203d211e4238d50abf74f5c09395d508a20c4c20193bb2bf632a466795bd083e3f02afdd5fb261e580620f880910c254fc6f88c74abf7354420a843b08c24c3c43055f982a257eca33524590a219dc0199244abab541c9eb95cd024e2fc617f83dc9717107c5f88b8b2b07560c6f855c981ca563e1a4900aaa0f541ca84c2ff024d541ea1e93d7063a09b2a1ed5cd27af0c040934d6d9aa22f04a938d6c8b0317442c0530d886e116a8e3c0c9238d4b76344868506b1471e09881f49f7f0634a1e4c3fab9234141d58bae97d30d4cafc823285834c3416048a78f2e4b720c4c18d031200b20a1c75b18d5049e2018143024e0f0c1e2830a87a73eb47d0825d1f3d0f3e0088108824f050c201831f024e0f3c12b827b052a0a4c14383d324fa229c39587210692402480a8f85200e404480b80330cee089426992b511a2539a453d27d08060d2480f43d38806049c216814307a61c84aea95fe87a70d0c07243cfac0e050c238886d024d0d268e38c3f01a6358a1a1c3492551049e0a18127067e108c1a08343079e095c3e090f52146459401e8681294e09ec14a82931042209c95a910522ae3ed441487e111a2017434e8241115a542436343cf8286049c21188a6824f100c0a1831f2c02049c1e983cf04ae1f0480f827b052a0a4c143910522ae3ed487a869d0cee045c017822522864ad439188d122ba1b1c15b808f17810f3e0a188a7024f5804201814307a20f3c093844f173a3efc2ed955f049a2fa4a83811701aa11c488291430e52455c1318d1897d3049c227814307a20f3c5f44fbf973a07cc7df950701a22e2c0468c2a9f7f113c5f4c4711f7e3ed25cec471203d049e0a183d108064f5c093958f01aa2fa45ce550989821d6c8a791352a12459ab03c143114f229c1ee560597e2023468656038932010c00d80deac034eecaffc40301c9541e5e0808d19dd0f4e0a1840307a54f5e0a183d1079e563ca838b9d27ae33243ad823b08e2459c9d19104ab83570498051c781a2471a093c1271a65229e0a1840307a20f4e1e9830a8457229c2be415b8856056c11555fda45a4c06208846095671d3c980481990320a0c0d94aaf955e2acc01655fbabf2467c1a9530f8c32112491a9231261d049e2238126abf30d4c3498356abeb114c1c755e9822a442aaebc41f057e4c343cf55478626551a1f8c3f12acd050e9dd814287e320741f853d781ea111caeb95070fd2023408c4be99bca537c66f4b9d97d22e743ad880f81ea4f9a236c46d0815050e64581d3101e10b4af48d9f2bc61074068829d27ae57d40a155f792222074a8c55bba46254b2407cc8b1c5a17fc40795bb2452578aaddc4030826368cadd8fc18fde218c6f8c43d08c1203e7028d9f0846074caf48403101e35bc7e0841d053a050c18693d71be235bc14e843f10ad4f5e20e8809107a07849eb82b8828710741aa8357043a04c40a1480f9b3e108c0e995e90842578c068829d2a7e20244078843057208741aa95f5861a111c42b484f877e02340da436f887e48c4427836f10ad050e0a181e0a7af04c49eb55f380da02aaaf8c80b1cdd57be929924aabc3108caf055e98e9e57a2878c51921e157b6227923c9be30c4c6f855e9abd2322aaf5c41f28a64c34a8255e9abc61cecad58e2cabcf187c0c88208abcb1adc3b555e3880635a2af0c7bb08e556b69128910ab5756b4a9f4143ab560ae2093c127103a24440a155df8ec640727e3c0d12815094612883909f8335bc0688c909f6f3f047db82671f8d57762f685e10acd576e40495d9888e575e91a956686930d24a4547ab8c2e1eaa201c4030df2100c21486eb0e9e100a602c49900863012aeac60b29160d243d655d380ba0902ae8c60b24fa0b4c3d6431d863a572468655cf84ba43daae6c0bb1c09060e0c1943cab97113c23955c98752) (q (ReplayFast.packedGroup 6 0x98c172409b84c6026a97ec41728b9110e22192fc95b301a456c500380ca400a386c0750e19233623a88cca8db01f4a364d7b888635ea457c413115d12ae30884ab0c515a8e7e984c51fd9589e2da9626ad4316d45c7569f883e1e6ab4ec41d03cd59ee20e967aa79f085c9e7569ba992350a457c8af03cd0b0e0a282c2ad33155c1ab562f81ea58ba484c909289d5a5e21d9518ad2b513c59555b581ea56d240ac8150c555a4e35d866c85530aa436c5691887a464ab47d66f2ce33f4cb388fecacb359642b6563bac762442b46d5130c555a2e3089436ad130ff41f98354ad0f184421e90acad0b18b4b41c52708c5008e011801501c55a0630587acacff10f4401567d8bee17e463f567b8842354ab3cc52f0a6231e23d9c42b0f652b962d885b515c959de26691deaa8f0764aa356758df21baaab0c9390a5624ca373d5610dcd59ce20981e6acdf59bc8f284b523f959c62598fdcacdf130426691d8acdb52c4609566b882a37c22a3c68f0df90b0e2a382c2ac5316c44d04fc59f8a58a458e562dac5a2c2ab34c60b24fa02f4a985667a46e4c02b32d22d286d598e21e8ab0acc34a1c3cd4c698eb631a2b2fc5f5297d54d620e9534acbb10b43a387acaa2b1844a8a4845885621141ab8355042a566ab2dc215042e0a6a82ad0551615596695b8358a0ab2bc4a648b10862b034c60642c3862a41520fdc613058607eab2bc5f70bf217d464356558bee17d45b842e985d243822a5c5530a9537ce2978df290e321c4a6b56538fde5322b28d1f5240e13047f2564fa1c20adc888564d8826104420a8c40ac97416c8858113201546b68d6964b202204447d4564b822604547c251b780e6011c0574815902a07f28d6d0611ffe045c7c451998c260b0c0fe516fa2de45fe06a80d1182d45c621d9590a2df2c4406c8af09f7b350c5a794b118c53ede7de826b04c23eda7decfbd22de09641328fb6a2df46b412d8fca9f7b45fc8b8825f1f793f16298852b163d3eee8cc8fbb04ba09a47e24fbb9f76098c8b75199a3323fb412d91b6ac9310e455856478302170c2cd56458bee17d467056438b622ce2b20c5f70bea3802b1fc5311c2158f621581d72b0b49b4ac2840aac77222431556398e762ac620a8ab105c558de3628790ac6b48e4a2756338c2610ecb18c62b102a07fab17c44529a558b6a278b16ac571a8c4724d8d8a6214bc6c656298a5e343ab13c5a7177d0f96309843b07c958962da878eac47104420a8b32ac4316cc047853109ad556600d9558ac3f53244059300ac3b10f492194168b03160493d55838e76560ab0dc6070e961ea240cc5af02da2064a8c55ff861e57fab0cc6930ea150463049410ac2f18240f952e9abd24ba433640f181e2341467e839b1a1958563048566879f004c1e752e9a5d2009c0825613843e3432b08c6070ac9583e9219376ac1b371c1d68d1cab1b187cac6552f8c1210bc06e952eac1703d4a8e5567888e559a1cec39d2b5d582630f933aa8bf43d43d3d35928be1e9ab03c0c924f958162078332ac03103c2088d3ea6db103c23045d7882a1e721b7d23106de175c9b64685a6f21cd434247398d6e1ce2affc29d082e1f2aafbc5fb24f50dc6187839f06e11e7e20d879e88db1124afb941685fb514495484330f26075c22795cb24fa522c1e4812b05fa0c0c236555d88a2091422486192a5255741c7432588960f2423942bb907e1f2c19282baabf70ebcab790caa4e3106493855f990c6573a816c419205a0dd2af4c025003e04129b5c43f26d51cde39b8750abcf202c97d5423a45a508aaaad5e72aaa36c2af3c3b107423752935c43d24d5578e27380acabbf52cc32455d5873e0cbaae7c40f25f50dbe187836eab7f104cadf55078826541aae6c3af115e432aae4c16f0ec50dbe3ad836e817717fc05d55bda4aa218297dc43d25f556ee430958fa462505aac5c24b24dd560e30387a8a5034a040f0557d8d5a19b2aaac3a71b4d550e22995e6aa1309149375507887a49c6938886325f70ec422f4c3f884230fa408c81103c11d8e221876325f64dda09ac13502761f3a128d4b702fe0944a8753d78d1208d292ad23517154916483927aa05b204c4839264817702ec9324c3f8fde48e492a832b24952fc60228160973b1104aa146858ca21d42201c5ff06934f4ca1143438fde079218ec0552059049e342875081e303c46d383ad1ba903c61ce83a31b6102ee48292252195007600a801d01550276201812701e21e4c21680bb0626114404e81d70c16102c152953085d3573c8874149890611f42b2409d824e02ec228831306be03c4216879308060524aff834905b2398c20587210e4e1c5417682e9202e405480c90091ffe1a743678063013a1c120a4c4030692050e072901e820710b41a18472817702ec078948b0292063ca468127063a1154216879303b249b4180882d02860bfc56383dd0206561c7d1905b0e5657a20a1c12701e20c0405d948d105a49f4201834305fe560a05dc1432bfe049c16c8403063e02ec416834917e102ee0a195ff024e0c7422a8403296602ec70486491baa5424aef41438806050caff83491739050e0938143187e57fc201958e8287049c18e84552bfe100ca5983d11ad21924922900b222a03440a15245824e0bf49224c3f85fa30fa6f7c75b1bdd4916aaa8dea97e3) (ReplayFast.packedGroup 6 0x1e54b6f8f651efe3e04789858f276201743b48f7b0d6e3d248bc872b1eb1232676288c91d6e3d2c8c0878723231e0c7b251818ac646043c38f0aa3034604260805f2dda1a5c12b87870efa3a647b3803101324ebc3ee5181836206ac74c4f4b8aae0fec202855929d20c149854eb79d8a3adc2ab82890f06396a75bc2890f0e3942464c69508fa0a2476287970bde10242f385e1042a232472487391d2f1df472e48c991923a5c7a287211e993a5e4648ec50d2a11f43cb85ef0812179c2f082150e723a5c39097009d2f1df48ad48c99d8a220c464807d1d6e179c34a821508fa17843cb85ef08121ce43be96e51ecd232612b8ec52dda1a5c4418f0700ba1df47a586b11e8e460446788d310521f8412087e506be3a0c9a78f4109aa06c445680871d2e39ac16680bd11914606a7384d50f063d042ab8f489d6f163426e92a69d671dd4b7885571e4d00be0178117012d3a9e35b876891070a2412b8795080210141c6828b110639147818f211d52017434e8ea71e523acc75b8f1927b2234c8c087e11e363e6435b81a90ee6162c78f51818d3a017446788d310524b443f09353093605bc7cc4eb7851239141458f211d6601743cb85ef0812179c2f0821508fa1a5439c8f1b275a0a24722828b1e423acc12b87950f2646047938eb7045258628c0c69d0ce61b1a75bc5e7042a11f42f087970bde102434a87391e36526474980312582155c78f4eb3899a130478c8f1b0d6e5bb2753c28911063914781805d1d520a2c790825707f6101499588310fc20c1475384d5099a3c7c78c85592d324c2a753c7751e4e526474980312301239628f848891070a2c12b888311ca3a9c7868eb300ba1a9c0d388310fc23adc799803501323ae62638f550e563dca75bc28b0ef21dfc7b785571ebd3a9e3be888291cb0a2c144877d1ca9220e145840508020e3414482570f2a220c47295e51cb9239623f87970bde1e5420485e70bc208544728f0d1d4e3c5402d81a70d6e1ce4b7687730d263c142c58f131f323c2c75b87de91cb017445586b71ee23ae43b781a710621f847cc8f3b11ca13547b385572e113e6626691909157017423f87970f2a0854b76866d0d2622acb8487730b161e542f385ed0ed61672455c8ab0f2a3acc7b88f331ede069c3b980350132162c3ef8f5f1d6f4a3c9ab48ab8f2a22ac7b88f330ee6132c2c58f5e91571e5426a84cd1e764aac798488385161014200838d0512095c3ca88832dda22acb88970f2dc25c343b996e70ae23adc26084cd1e593ade14497171c9122ae7cc879511561dac72e48aba67222ac75b53398f2a1dac75c48ab86c6069c99c88ab0ede3d0a99cc795105e20c43ff87e1267202642b880350ee63cea75bc7952df1220e1448f9905161014200838d04ae1a5c4418f0d1c863a9c7838f1509823adc3ee92d126a13ade0d384c1010e02647338031059a3a44a4c96e891070a247cc828b04ae220c3588f711cba3ae47a584c10ede069c41887e111cb021c04c87831cee00c47bf82cd29323a82441c2891f320a2c2028401071a1af444183631c763acc3248ead09821a5c2f385ed0ae2166c24d887d251e1e0c75b85571d5619d495e48838d2e0a2c14482570bce17b4120882f10621ffc3f088830c9215c42cd97191e863ab472488e5034e3a5c99c84cd0ab23cb2b8cc28904ae126cb8b84c11d665b8447285591d355c5e14482571caa38ec25988e51c8e156471c57158eb235fab89cf3d096a397ab88ce5d1e9612d479d570f9c863c1c25a8f0494cf1d64533570dae1a39447a084b51e615c36b868e47097e3cb2b86c4b109963922b85cf1f097a3c6ab71d6e31e525c263c18f7eadc71df4b7157079eb65c163be8f1cae071df478c57019e561df47c156ff8b1a4b5ab7ed6fd0972131479656fd9e7e12cc79756fbadf612cc25e8f30adf73d042648f2cadf31dac78a56f79e3601ac78156f58c821972b79c6b30e155bc63be877b1e3d5bbe3288768addb1e5c3ca821508fa1a5433656eb8efa3df2b74c7831e255b9e34d869d1e0d5b963c3877b1e515b8e3ba8f26adc33d0c79984b51ca95b7e33a86731e715ae621396b8adbb01c414080ae84f301c40238279015d5b6e31b8584adb31a4491d56d7884a07b2b6ac4af0a3219ec972800109115b4e1a29318a5b71a7496d56d187a609a413190dead6f10f42fb96b6ad9f10ec30990acad9b0e9c98652018c3a113c1024ff3806a19ec9cf456f80de01142b74a85950a3f8c8ee84cb24012a165428ff3096a47b2542c4b1097e3f623ebca010fae2a12b65c35f10524d4ab64c06d015953c601994f0ad8f0b3481252e38d524b8ab62d0e121ee096c7d156c3ab32488aa44c43d0c2a5224b3556c1ac7650dab5fc6010ac95af62129616ad1b1844b4656bb8b6a18b2ac6c44f2b195ae63de87a8a47718042dc923aaacb10a41149564ab930c3cae455bdab7a118ab5bc4152a46545445c88c3247221ac171877908bd501e18983c7280d5ad622f85270c595ace1cd845c8d5b1ab425156b18c5a149c97d56af8bf22c0ab56c40f07625872b55d68327d95aa630785a70c515a9e20c81e4ad4b111ca8a55d1886257420f1c5fd03c5524e3049492a9ab00cca6a567b882659eaadcc4252b9554de0a395b8a98b1804a9b54a7807a529aa2ec41929890c8e01e832285cb))))) (q (q (q (ReplayFast.packedGroup 6 0x14f422394349a37111c2fb95149a071a24104828b0f2e1e5410a8e850a32146c681828b05aa346a742ce0d154e3a12756c51d022614d274dc7970f261a3c74d4eab8e163cda754c06527b53a56091927f1d293a6e16786fc9d2b1a6c9ec4e858d9219b2472c03b11c9346e38c8e789a07408473941c3838616943b781c30b4a232e2f685e10ac9126e3c087871e4d070eb6f849b03861a9639587831e55126e0e18e850e5208241458401080a126c7998f5f1e423dbc7b891971d3600fc3528f6b0cf64e7c43792d11196340c786825f25c639542b88eaa9a071a4c3ca82090f2e085435c93511d5a19b42de85bb0356259a465c49b0e523dbc3c986931d0a1a947b5828b232e3ccc1fd85e1204239c40fa851f1a36309c3c4936124951a9638f8f728937126c33a86711e6a1c7c79e449b8d4a234446788d3251e1f846818ee503863a14104828b042a1a4c8cb849b11963cec78c8e951d5213f4723805f006206ac04c4ea9a5a21e5c3ca89f30cda1ae49738f0491970a2c8cb8209273e3df401f8e3909fa14ec2e38eae8c9f0a2c2f785e70bc217b4391864e8d4b340c34d81c30412232c363849b8516465c34d81c31d0a08247848f291e323a4c01f939f10de4b4479786a526a23aa42b8806909353cbe34d849304120a2c20084052dee3c0c24d82630ae23914755c6491d560e32784c26b04c23b04756c28b232e1a4c10487970f2a08547568e5d1c721a9435c93511c7619b42dd85bd0346259a465c2091e4e1b1c13582611cb63ab478941c39d0a3e0c0e188ca9d631e5474cc6b929b1070e39588830bc217b42b6872904120a2c3ca8e6d068a070c99a866f0ca21a3c1ed8769070a15c47578e991e6639547b58f0d006a4b8c43e928f059a122428f8e709d5f13f40594e999cbe3c5c131835091973a14249820905161e542f385ed1e623d9c4418f6511963a6473686510ed24bcc3b548cb89261e542f685e711963c2c07d85a08c9f3d84810864e9d0b3a14b6f47618ec24d7a742c7290e563a12756c4fd04f13aae02384fd26653a163a98c9311065c02736c05122d1341e3ba8d038ede3d92649cf730eea3e02353c25f0d4d1dbe14591972bb9193e28f8e6c841312b4104876f256e193c64987252e25324e64984bb096a3cba649ce4d095e391a327c209095a4adc327876f1c923cb42638f3f10ab1c947a6476f8ede3b72417c7751cb91dbe32782091d9e130471f43c1a5aa39342608f3e8413193c256828b008e5a4c10493d7063a0f047a196fb016601c40378ead1e0e100420281c50ede3c6a1e0c64f0516082418e804727ae5a4c0378071078212cc76e43c1895a10042028f331e0a3aacb7d93490ede3c62104c4012d2601b42f3806f041201c432784ad0516101c20285ed078220bc95b88550d120a1438883970b460bd464984af1d0a3c247578d7d1ead324e203840105ea179c1048f051d023aac6be8f3690ab5bf4ae9482f8c9e0f0425692b72dfa3d0c3938f4c878312b414580b30c9e0f0441787291e8520beb49806f0c9e3ab40388f0705161004202876f1e360714a75476f873209841b1838d1a050f06b49819f063e100403685e700de0824038828b0f261014b6f84bd09665b841cc838d105e0f041fd84051d621dbc755482f87f610147858f050edf0704b4c43c186c609843b78d07192620bc3be844910aa54b41e08913082a5522b70c3fb080a53ac0e281c12d323c62a75c64f0bc217b4b8580b529d55b7e3948edcad27011c256828b015d58667a195d39e6612bc7aa464f895a0a2c32791b72ba5193e32794e9095a586495b8f32ac33193c26984d51d674604b0c877d0eea3acc4418f590e563e02b0cc5e708fe08542f087970bde102434a87391eb63e0e3958f82a3031e5479895e523023ceaaf2c77d0eea3c644418f38aba7193c7238eb9895a4ada327ceb9099a12b4262864f1c9a41c63958e5e8c9f0a2c8db40578d261a3c328867508ea0d74838805700fa01fc0398e3b1c86394472b8e5b1c6e1a7438b8e590d9e0b8432793571cb9193e107872f06da193cabec83304853ae614594e91d72395425691b6a9d308543448696a5571e5435b92aaa99f4dd4a6788eaa7eb1c4c7a641a780b6069c7cc53d59dca1e0c76253b19e4e1e0478f53af8a1a4a929d6c03502454e263cb879508fe5a4a145c2750515163e2c793518f2a4e22145c28705153c569a88f0b11063c4c9ab87751e294d5e3ca9180a6a311fc3cb85ef0812179c2f082150ef63c5439c86930f023c4a9a7c7952bc94ce64418e5aa3031adc2c587689efb19d426692bc9e971dd48ad4eb7899a3cba753c7751ef93a863cb96f291071e543c98882919301e408442d18fba4b4416892e291070d1cb0c43518f2a1da43b5857106be220a145c35105163b72441d3d525c51a5e3cb879508fe55f21a8cec511060a2446483511c861a5c7234e97809a0b343b6469785121a5c72487871ca2163474b87951d4d1a5e34e825709664fd21a8c8c91d8a220c12b87950f2608543c3877d0f063adc349961906a257748c08f4b2656133495e886f10f220a43f18ea10b1e19243b4835f0d2e1adcae98f069d433c54750805d03563e62995c7970bde10242f385e11e763cb423f8738a30319d43388f3d0e423cd27a5c8c909821a6c12b86c711a24a3c95e8eca9d6f) (ReplayFast.packedGroup 6 0x70c02b820905161e5c33883671e0a098ca73864f119e0b64414853d0a3a39a48108e970ca23a043f28eaa8a7b3c1ca7481c30106015c29482090516343c28685a523010d9e02b82d51e0e070c10493ad251e2344a73836704d63c5478143678412070c16a8057275a4a3c46894e727b21a6478b87151e210b5678394e908fe070c02b820905161e5c3ca821505aa3a6c79a8f6b006a146c739804d06ce3dd4359866d0d263ddc29e8f0f04c6017474b82cd1d1208bc08a80970fbe4a3c2d087831d3a0d14791453d9d363c1c1b38f75051601fc47f43679d363c1ca748f6b042a0d9c78793890d263ddc3c08f6100fe1aec94c858b1e950d9e74d805705aa3cd428d8e731e0e53a47b581c3006a082413190c31d2e3a2216ac2d51d363cd216acf0729d214f40e1803501063c1ca7480570a520b5428692c910de20a474d83671e0e070c2a38f0f0d3a0174120835f0eb64aac8ad45479e0e08549c486931e990d9e78381c304d63a6c79188831e990b5678394e9038608241458d0f1d363dac131933f1e1d070e16a81c329d2392414882ad1e5a1a2402b820905163a6c8108f451cd619ec28c88e510e623641bd87111e8d0b560e18ecf06ce1a9416a8e9b1cad0b560e182151e5e0b5423f8795042a1dbc36b87810ef63ddc7bf85470d6e1bc236bc47f0f2e17bc20485e70bc208547b08f650d1e1dd439c8f6685ab011c02b82090516100420284eb277e1c4c16a933326ea146c7528dd91d820db477542d585163b8416a8e648d4b0d9c29ece9b1ed50d9e1b3853d1dba3b2c03980470516100420282150dae4dd49c486930e2623fc3528f7a8e2701cc27593bf01624ccc0e283908daf3b8c02b85191d8208543ca879708fe1acc336869304120a2c2f085ed0dae098468784eb0ac91b5e10a87950f2e11fc359866d0d2601cc023828b0dae13ac05881c51d891b5e36b87151ed11b5e3c087151f0114f61b3847f0f2e1e5410a8e551cb21acc3368693070b396c3ba87811cba4d5c728436780ae082414586cf06ce395472386710d3214641c28e330dae4f14437887311b2226c3728ead1c6e14f472182ef215514f67238475041e09843e28e450e7a4ce21c2c0571c8e146437f828b080e10048108e970ca21a4c71b8e5b0f0239441c2929900fe390c253c2f51aa90e162c5882e86cf0d9c32884a706ce1a4c27588ca86cf0d9c023828b04660b340e182151e52011c1458233055a179c23f82150bc21e5c2f784090e7219c403980570a320dec46d8877278a048c73b803f0ef6341c73084eb27150d9e02380570d9e08241458f330cf614641b3823320420ab429e8e7086cf01cc32886932792232a02bc0571d5e070c1b38f43038621521b3c05729d23b7202bceaf00ae0d9c79b87131e790d9e02b8eaf06ce3c1c1c28e590e26397a1c2c4e727863b8a1b3c0571d5e0d9c0e193f51e8d0d9e02b8eaf1e7e0824145836711061c5c1c28f7a8d4b1e047b14385870a3c44a7388d1251e3fca1c2d375070a3a9a327c26300ba4b6a1b3c0571d5e1a9438b84e30d7e08241458401080a3c94135864f255a533c1c68eb51e2234041b388aa8d4b015c75787171ec61e1c792464f8d6e5baa02bceaf10a23c1c74186991e7e19c4104828b0f26015c649928f0d4a193c2d284e31d8a09ac68a872b1d6600d447294ff0dc633ac1668e788c9f3cfc33881c30412085471c826b0d8e233c46988290fc2193c79c869327124cac3538f048c9f19c4104803511ca53fc7338f650d26193a733c209006a09ac0d8848b29ae3e6402c8e671cea3a5c7454e678516085434991971ead38e61458f191e3e3c9c24591971d251a9675788510d49324e34c86710412085446886c729ce09ac78193890d263c9c3c0933f09c63c7a02bcf3f0ce20824722805711a21b1c3c1877d0f0e396c7848e5080af391c79f867104120a2c94788e51c6640843c3805690a33c1c7418f3f0ce208241458eb111a2233c947882911063de44288e471cb623942d08e33192638e2428c883251e3cfc3388209051621443f28f051e2623942d08e671d22324e16696d290a33cfc37f928f10a21a6433882091cfe098c02e824106be324a73fcf051cfe239403c92ff1ccd21463388209080e100416c82f510a23c144728e971ccd324e9478f3f0412324c9a78ff31e753ac6441847f1e7e08243cb85ef0812179c2f0821519263d043c08f830e724d5c7588f0b29ce015c8c04f419cb63dfca738eb11e25324e44186bf0e56324a783c1c31d9d3a0e0e191691d0613f47a08f070f0e3c6a783c1c3016a1e047a44e83808e1bfc104828b080e100413c94851e0e3a0c17a82e11b1d45a61458f309ef30a2c2f385ed0d764dd403f918f070a4a9494c84e30b39015e72884e300ad3d5e9c48e909e9b3ddc3ba935722b53cfe391872b1ef13cc627391b69e5f3cd43478f29abca4caa757c1c31e7e53a47aa8d0303863cfca748f5508fe1e5c2f784090bce178410a86930e72220cb8345478f2e1e4c2a34d039eb21dd43c08f5b26ae3d4229ed59d11c9070e29e81c31da514f629e87151de10a9e17886b50e1501960328113054d14f67718e9b1d96340c76581c309260824770867b0a32383455085030b4a14f443e86a1a51e121a29ec6cf0cf61a8423b96d525ca125443780690c2a237c3e287050ebe)) (q (ReplayFast.packedGroup 6 0x11f4349803b054f152c2c482a71dae3b3425786888b1311fc76784b3095e22fc76e42a78b12152c24084830c6a0a9c31986390be10a9e23f88ab117e0a9a31ac481090618d431d85f08b13152c23f913510a212c4344914e8a971dbc23f847d1d96449c88c8ec9096e1b5c88e403b8d2612b423f847d112622fc01d9119223e130425e8fa5223a152c31688b92472492c2c481c50f06441a2c4c021003202b22a5c6f1007611f423f91190d26224c45f911f097a44742608fa503be1e6418f8589212e04dc2a58979038a441a2c4c02b003207040b0454b863e195c334847d06561d44891403b8d26224c45f84ad0042152c25a84b1096645147d68589221e00ec064950d26f61fbc409909d1172241c316924b06561bc201dc6930a9612cc44988bf095a44e42589145096a3eb42c4910f22ae00ac0108019004e405401d88cb26f6424c056909d216e067c09288db117218b455748db987e4a4c91c924b0cfe1232465c51f0e3e45422c4c021003216222a5c693112622fc256847f0042006489684cd09923e9c895854b221216260e280ac8a971a4c23f8893117e44b4264912b1d9e11f476d84811196152c3be91330b121ce2465c47f112622fc8968783226122fe3938729228522ae26184af2255224e34988830e4e2142441c47f08fa220c88c84b9223d220e25784c52259214623f847d224e12bc89a45a18b4211fc23e885090ab1334ac0485190a23f3c25b8fd090a3130c2588fda8b43132c2d0482f862610a4a1447e5921253223cbc8b90c591c4e10882130f951a263448ed11da61b5c8a146ab88aa0812352c42306260f0ca0646938d26154c3898a948d27154c3498ac68aa72a9c2a986a511721fbc91c950d0a3e5392352c6a5152a17fc316862b0c1a184c307855588fe120c4ee8ac10b6a1552337c0d31125154e352847d2236154c352876f158e2a542ff847f090654343f788b90c561834309860f13ba2b04b5d8555ac8e25c22a9c93f019219bc38f80d301a21a943b78ac70f2e176c54a85ff08fa28543f288b90d5613f42e485bb0aaa25ac556860f105e154ca9989f72aca2902417c08d1f491f9623f84830c5a18ac9f685b50c262ab44b5964713ad1e5e3cb81312b461fbc40988b9120e18b492585a50e7605223cbc47d09061e5c48288890c5a16942b3479788fa120c925873b0ad91dbe3b7866f08fa18d431d8ecb1d9249723b7c47d22351ce632f86690ed11a963528a948daf18e4319925c8d4b1a9436b87138b8a2b1a36bc6a50b4a17fc55386bd117216ec36b86288d4b1a4c23e86b303be1e6432b802b004200643348027155e1a944a286f101c2034c04e87410ea240e2378c945013a294236bc60f15811af621087ef24721bb4a8646b3954e14bc49f46ab8fde48e4aa995a28d4b146c28c829e8d2711f424186010d26159c351c73b026256ca349c47d09065afa344c63d1dde18f431886371de24972337c47d224d168623f847d09a212fc8eb437d85c228ca1bbc37d06ed162e03888e08a8f016408a84d3012d14f633b86c689bb1d3ca0344a7884a4a7224dd3f12bbd122633d88e4854f0a9c8a29137097244aa1a3c347216215e489943478aee15d485d42f38ace50742b442d1a04643a2153c2a7227212f489442a7899e12dc896428b8c02190207dc4af01f643c2104c6cf117d070e30196b880af070c15382091ea2015cb76828b063a0bcc78e83471eb21e043bb82d085e71dfc3c382d19eb61aac7aa420980ae4adc02b82f309120a2c18e8347232e5bb410484f309e2136c168805709e21224395849a85a33a4c7908e451e365b9435c8f03115a098c168449b8f0e3dca244c1c30e563da2179c1c30516015c34a85e10bda0bcc736856885e7070c02b848909e20bcc9d88f2085e7015c24484f10386126c0e182f289371e0c24d8f6485e70bcc7b744898516015c18e83fb080a0d5c0ac81c30e521224253828b0166070c104907104d62ea40d89190894f1cac79544899ede3c84179c7851ebd0b563958ef0854f0a2c02b94fb054e3b82168c7dd2d960b42153c48900ae1a54104828b0f2e1e5410a92b72d8e0a9c27c8e330a3a3a12153c057256e122415384f71c7d0a9e1458057204a0c1c29486db0f2e179c2f082d5054e0bca16ac52900ae0a2c81283070db65bb416a86b10e5a10262f385e12de90b5602b82d508125bb435e87152e023dca204c057256e122434a847d0f2e17bc20485e70bc2085439c84dd09c2394416a96e51ca9122636d852900ae5bb414590250bce178404181c3256e0c1c364850b0d660bceb7a872c85ab015c34a8055051617842f694ec8387070c2e280570516409418380f283874adc02bc2090516085402b85290386020c78394e905aa0bcc35d807f271219bc34988ff267e4a64286858b0b86169424491810a324eb4439889b1a2e14d40468bf889133ccc7b78f6d1ee211d401a851909121b3c34f872f10ee2a8444e43678b6a5ada179c2d51e0e53a40e1808300ae08241b38f331e1a00d433d8519041e0174244886f10f21f8c29e809704be3c844418f6f0a8e3db425386a305e5151e38a8f72894f3a1c78684070802129c7b642f39e6619ec23a852900f20bcc7b686cf0f8a1cbc7b886b726ae4eba179c2f31d4114f678394e90386015c08a81171d0e3a5c738436785aa) (q (ReplayFast.packedGroup 6 0x2ac32b866908fa0f440df87510ad507b6073801908fe008423e85030612172405540e783da02c4563847f08fa141428385a50e4e039a0f6c0b1158e113432b847f0042006423e8e7503da141428385a50d9608cc873848106021c9c9618feb04b646d20f6c019004e038c0588425089a2b1c32b847f004211f42418309046602ac873957503da519c2ed81c1036e140c2cd87271d4e27fa240c6111d5d113605886b3158d06765478a110dc62a7a087c7d10f3902c605887bd119502c646d8815123e186c2f486351196070c21384810f26197c32b802b00420064087819d28f20f0c1e48195046a094c2e2932f0162220c4f9896713a22a6cb68816d216d067632f86690ed21e5c8b3410f923e186c46584270902197c3348473089a112c3b98797005600840ce865f2546009c087854b2176457c8358d7d2205247e31a86448d1349d4a27454b92722b1c2a58939158e205448f86890b8a2a7a344c939158e1a243dc870f28a1247e49c82a7854e2b1a48dcac70b8e2052344ceb3154e1a242fe89ac8d131a2453e48e1a066097482047db93ee281437189e88d1324e456386890fb6246c209881500760a9c4a489330902172c2df891f122e56544a147db92722b1c40a86ff135a23842e085cb0fb60a9c54747db882610f429683751536202430a87da91c324e456389ad0826205437f88e112d614b41ba8967101216fc91887b112ed23864d6899b007623824cdc43d077a22ba344c939158e1a2440a48e192722b1c47089a515720344a0c8a1491c324e456380d301aa238249cc6ff0d66287c740967f0dfe1acc7598939143e3a0453a899b0c22200c31583e11d55287e7598e73143e17d476b8a749ce7341c0a9948b1ce5287e3598eb30c223ad431549399272287c4984ed78d661bfc308843d0f6e244444496bb12d6287e2fa967e93ff27fc526821f143d3b36ab0852f0a622a3a764c52f22853ad637f88b724621edc21e8a7c9d67199432f8eb29a0f11f424181531a0d3ace180870a9d6310ec9804eaf93d227dca4a8a0493434aa42ad948a8aa726842a98a9e94cf10e423047978eb6299a073c79701cd3ab6a5694c89d57552c45c4ea78b4e48320a4c6090291155640a8ac706fa1834309860f0aaa2a52313c5f90c4d3a86b4b92372999220e441847f08fa446c89484b3227125fe4bf803b12993a762fc84132d9d215623f847d10aa528c25984c11fa1215623f847d23ae21548fb41a388fe11f489490b3221644e488d9141213204940d193369d37522c74bc55b229d3a46293845e944f2524a5c8a269d17594c45c4e8981aa407a743d3d111713a1617d955a93bb184c4ee46278c4e4a24a2e4e83878611ca740c5f90bea269273fc4452c1539e691a95b49cef16d42d389769ceb1eeca2886f90c1610cc01395309ce7195c3348e71a7761d42736c45302fe4322730c60b08663984a284e6b88625012734c1e50fde5a42733c1591a01398637c9530918b0ec43a0841524f6505448383e91189397e3038e5b8f76394637c94769c8b1eec4364e39a4a653326ecc4330ea1355623e84832c29343e21981f49a0f18242b6435788460d5a680c47d09061d3c303856c99271d64939952c987f187cb234aaf8ad61d44556c47d09062a1630385668a371e4c0eb860b24b90d5e18983c306ad039e4d289bd0cca195c00c847d004e039c37e898b289e1b8c48291f3209a222428d862c94db50c45364a5186260f0c225838c8f2f00ec55c86650cae006423e802701ce1bf451380d9299240ec82687ef0a321e5a520c9a1151e03645084a33887a54524ebcfb504b644124bcc1630ea6167a4a2d2572d892426297862a894b129431248e1937a50644c54815902a14e447087270c8d22ae1dd961c8903180c3c98481090622aa472c759158122ae0ec88aa91c30df454a847f08fa14e428148db8c06232e2a58acc902b0df454a4693868e42d22d0c44f23350df62d0837d102a232c393869291971cac2d0481586fa130c26484b10b4211fc393872b23ed168640a837d0b4211f414b88cb096212f48f848cb88fe11f48ee84c9240922fe30e88518c0a190a349c47f08fa1a4c8ed84cf23ad1a4e25e84b723c10df62d0847d102a21441be82970d25224e301861b0c7d0df640a85a1052e1cac90e8851096611f42d0881511264204256801928021c5c17f91b106fa47a2455c61d0be1224e0108815004e0bfc084485188fe44aa40ac019004212b405785a08d271a4c8ef84b3240d1a4e25c84af23c9168623e847f0d261684378872515091bc6b3784bf09aa132c8ed46938b421a4c392881508fe11f4378863b896212f47ea45a18b4218ea40ac47f08fa59c23b7c47d0906584239cd34309391c664c580d314291bc67e786d789923f7a349c47f08fa2a1231dc47f08fa18ec7e98fdd095e3f9231dc47f08fa18ec25d84c723b118ee23f847d23be12d48fa46398c26110440a454b8c6a152c32382a70b8a2a522a5c03b054e152c31a8639090211f4241863b135a18142f8861b0e722b043ac91248c770a9c31d8689152a11fc23e87270a0518ee54a863b0a322a9a31dc47f090211f424189ad0c0a17c4319861b0a061ce456087190eb2456a31cc635054e179c9888a948c6b14e42c4c2a71529152e0eb89a10a7217a498842a788fe11f4153403b88fe) (ReplayFast.packedGroup 6 0x15c1498ec11d7a0974688481585c2018c96d4409902a3b721c2c8151dba082440a8ef1070a11c4204438590fe0e142ab88db09a6131472348db9d6e39321c2c3c1070a134c681487f838a015c1fd840508e20a4c1ef83dd10fe23842ab855906b521fe200840526ae46942c6839684133bc438a88151dba3bc440a933f04f611c446d839900ae242448b84770d3623948c38a911a221c8448d89211c82395c71b86770d9e3aa443e887f26be238c10482d90eaa4e8c72e492180ae09a475e491b80ae3bf41348e58922f015c2f785e70bc217b47248ef704d23442484cbe911cb3bc402b840707f61e4c70b8df5276e498c21e8d5708ba3834b1a886291b7236c99f88e1adfa586246dd33f11b60124b6e48db87823d5472a84bb1e8520563938ef08ee7011403781b70159154e20084050ea60e3c96745058876104c2fc847fab32079a23ec3af1d4111362a085b90ac90df60fa85670ad20af6027941c8523484c91b956683d3108406c81e8833b087c15e403b80762e9c1d88ba480770edc1de8cf8802b005499640219bfe3704b568e22803300ec56380210ee6006423f847d13ba1134282819d0b4a0df44e888cb101250442a99629052204c4911419d8aa606723cbc4130ba5154e282844d00762b1c00c847d282216f40ac837d155a154a0cec44d152a291c01d8ac70ee6103c0ce96b08edf103cb584669878e41d2282c8e50a0a19a401d85a7158d19a601d8ac70ee600844ee9437122222242268ecd0c59141601d8ac70ee600844ee9437122222242268a9b0b6218b429889428907169ca8a444d803219a42268483004200ec56389dd0ee62b043b7922d2871120e00c8669089a00ec56387730042277423f847d0b8614142419437122621ac3b7c7731b3227ea241c01908fe11f424187530b3e16640db86b38bb6159a334c03b158e1dcc01089dd003211fc294876f0c5622dc918968b0ea619a42e1859f1196061c359476f80762b1c00c847d0906524c74046b380421d6c4e5466980762b1c3b9802113ba50e456045898af644aa2aac40f2855052621e9300807705242c440218032246c3b980210076104c2fc85550032548c45b88c3246221ac3348a6d11c25a2c97d845302fe0e643a990c914ad19a63b980210aaa17e4a9188b90fde488c0988019155a16f4560879303b2181c92e860d0ee600842aa85f90caf548c45b9231287100862aa802103b21dcc00c96b7137a1e4c303925d0c3e26d4b568e67132515562aa8021003211fc24185a72c5230fc4da45558b4a0df40ec877303be104c01d85a70aaa1e4c303876f155a49743a781310c3e2934af392228aab006423f848315a630fc2a9451b88265b32153c45302fe0f1c86441498032172c40a4021a776006432b866903e23764683401980322b1c40a85c5152a0a9c00cc019004205242da894c829300842d281490042169428d815f1aa9146e01086570cd239dc3a885550a36183430f85b50d6600842d2847f12b6254420794cd11962182359c92700431dcc00c8021129a0ef4b418e812a4500aeaa088c280435adc56688db148e103c35996b0803317e448b802103be006449088b90fde5294015890912c6238491187970aa92426010945d1212283cb3a8a3c8057077c0108019007625fc4848a8c8033169400c85b512fd00660158019155a1dbc3a78160924f00842da8962924317e4a914917804224c448b891f8b6a24261de88e18bf2548c29387da91b7057c6804883881e220a465d235246218bc4bc943691070ebc22f4855882a4c5a3edc4130ded1dce0108a7c8aab155401083bd076e28f22aac02112c60ec44ad450188961dca073d10322be0b848354021860e0082058c6111211009e25294308043009c4d680b1158e00844b880e70bf2155445c87ef28ba14044958927083a07943cbc1311a0114060588ac70bf2155445c87ef294a286a073c0b1158e009c07385290c2214044c589bd0bee18ac45c9239289e26922aac0e70a5202c4563862b0c5a16942aa47738786432238cc4492a31009e3048425004e55d2332c6c304b609a48dd465f93ae43d2096c12d08150a4632b866908fa2aba010d49f135a02c456380e70a52008430885008043197c8b083090056008400c8027084e0c043dd93cf25961c643328291203d1c664949589125d1996068901e8cbf458418489e91242261c068803b203e1eec50246358b4e52c22a5d27b0b4e500a1f8c1d508920fc2280c5f9007652b45134481838a06ec2cf444d88fe11f436580a90a0d07b63f788b92a450676298893e81cf02c456380e71d9a039c32f8657089a1b34226829708fa067424091e308fe47e40738fe9096a07b2240c71d089b039c33286570056008400c8027089a1bf418483011cea519407180af279e439c42a89f314822382226c19d01ce11fc23e91f923c6483c25981ed951e284400c802701c6410c499419d83da152c36d819d0f761cb20cec1ed01ce008400c819d061202bc42a41ed81ce197c32b83090d99068e30894b081cf113432f847f00420064334847d01ce109c3dd81ed0a06141c18480ab259607140e081bd0ed6068a0f6c71d03d90a4638c892683db039c3dd860728ed039e22686650cae008437e80e703da1b2c280829121ce12041808727258648548da91cd04b21f6a240c0210032)))) (q (q (ReplayFast.packedGroup 6 0x49b24d6c25707bd2696b62950f0155266e0bf8769072d13fe12b8217002e007c10d82150732495c055950f04ae005c00f8215042e495c05780c9004a266c12b8017003e085410b9257015e009412c826721fe13fc87d8113020e41624cdd0df04c243ac27f90e7020e4f824c9c2570192085c00b801f042a009417496c5015e13fc083964a9317264c12b8017003e02ac4c58fb49327085c10a8083011a495cb6283c712aa03544b4498b842e085439383d2930f279c068898492ff009400f80170432163c06f8217042a402c80390091cc60f141e3926d015610b47c2825b1406279cab8898492f31d3c83749778eb62d5a4b8c09d16d125ae31d8fce83c720240f142c980360044070412d889e1874aaf92012a7a07643c9842728c61ef423982c90259259ea7181fc92c717f406988ae92b74454886877b221d254621c961e929b10ecacb95b49293115496249438876104c917493f8a6218b249cc5f50a5e5b3a499c16d0b524662498c6e3121124be22a88da83f3058c0fc492b8b5218a248bc4250c0a4b7c48b8464925348f4aaf8404924f16a4a9045278a4e18a2490c43d077a246ea0b922d0fb5245e90087712a79242620a942108c123962098e6891c304c43f795a2900b06d4402845e91b718749628019040921fe1cc87da908b1fbc91c925b2b451fae1c195568f5f00cc12d805d29ea0902052c0a5014200b2181c6750606438a3b8c0bd009600623b6d23d07e607ca3b0d56f29491d3609b83af2ade07823a5c079254d1d1e8a0906b022a3eca35ac1190fd6079a358c8fb120a48d491281ff0d17568c479950c85e31ad41788377049d006600c923e894f0064253466d8032563232ec019108917be00c965c8bdb0064ac2458f803258f22a9c0192c35102600c959a831300640c444078032561a053c019014d101600c929c831700640c541578032055a1fdc0190e990f0600c874686d700643a54351803219b2016c01900590b4e169876c81374a9432d851480cf017404d80668657219c22e430380e64f1a13ac11525b1082613a902e813f0a2479840019de20004204836b013e082439583032dfe0c0c2008405071a4aac195855706a23d6c2628f3a86a30d44262970486a3155cb81432b86061004202838d25565b8a181c40507821afc470855700921004849838d2dc6192419583030b7a02ca195d3290c9108f62fb86112a2a18a41f096608413027c1b584090d7e0004778805704120a6c11e83038612197211ec32b00ae18f47698ec11d7a3b1433b877d1dd64efc76794f306a21ac47714209847a0004204809f0656179c20084051d823b1491e8303192e24442248619103a07f40b1820886070004204809f065608f42f384011d823b1491e85532a5a325a11ec0010812027c195836b0b4a1afc02b8793047a0a6c68a83031a2617dc7608e3f1d7a3b1402e86770aa65a9496d43038002102404f832b0d7e015c11e829b01d60dac2008ec11c7e3b142a993e71dd6325c24d8ba90f0606ac772855b1d19043e2fb8611021d08f6036808301d60004204809f06560dac02b83fb0bc21e4c202937b06a608f475e8ec508ca3a341938dbb18ae36ac2ff87832cc508f602b840507f60d4c2f087931d7a3b142328e8d064e36ec67d8c57168a0c0c7e38d38813f027c000836b0ec20004203809f1de210241b585ed047a17bc2c796e28bdf015c20283fb06a6071c7528bd91c7e068474645ed80ae10141fd8353267e1afc3ca87930e561d442ab868b2636015c7678ebd1c7e3b2c7698ee100663a52203c00108120dac2ad93d4813f027c778800108120dac99f84070e560f02203c401080a01c413e80ff037a02ca04fcef1000210241b5933f042e1afc20385ef080a17b4177872b0ee201c413e8be927161d84063809f11c11dc61e086bf00ae4c6c17f8d108ec3015c1fd840500e209f49c583531b6e3b1475e83271d19027e00c93ab0092027a07fc0ff07220932399c0571d791c3633888148da719dc40a432b80ae1b4c1958ef48da7015c13382611de50e2e9ae859a86d71024000836a870b4c142b3436b9db21e1c762432b84ce09747814003a90a000a11ec057047a3bd477f832b1d1d08f674f8329065a3a4a104c38d218d019e02e94f080033bc43958ef100ae102400086770ce20e2a000c0011de208241c28409047a019c760805d06be015c1b586d311a2233c46992b525a21f8423887330e1a3c02399c05d00ae4d3c324857125c63be4386c033044a4acc04c46d38d3a1b1a1b5c2090812000411e875b00cd08f602b826304d23bca033c00108120e1477882090e2a015c11e8efd1e221a7402e8066847b000420483851de2015c34c836b00ba090411e8829119e539c1c5c7211df50dae1048ec0847b1a64033c2411052233c29e4001803221fc20483851de2082438a839900ae39347218e591c8238c4238820f0d3a19dc12e853d29e623444678e49251e4ad441488151c6e01e446d80c9017a0e2c003800100ce08940448e3b082e165c72e836b047a0b7436982d90ee2064439084a91cae1984878870d009e391a369cdcf0f5e1c0422e935f10c21ccc42b436b882e001c107836b061e1d8436986cf23410e2e02b8e4104ba1a7429e88d1256a236c03c867707164b6a46dc0571c8238cc11187211cad21fe20483850412) (ReplayFast.packedGroup 6 0x1d448d693bb01bd252e00b801f004a02b40f880df2016252c8094955842e005c10a802505361ca438e8727235a514406f49538d960a6a438d0f721fa1e1c87f46838cee2054889878722910b4610a82d08b1f57a432c80170cd6086c10a802506a61d44a4580df200e402c7ff9001064e20c21a7c86509fe029c12b81bd042e005c10d8215004a0d7c1c7838d0b1e037c803900920160d3c2ad855720024034802868320f62084413882910ee4d4c9cf900f095a165a1a7c1bd002e0094432858f01be398c10c8e65014e13fc10d8217071a102c8059009042a401c809834f20020c9c0d7887103a2252e3c38297202921c64ac894b12aa1d3cad5897a869f0d3c2b19313201a06dc02086831f0a132c43892bc8b1f085c27f821b071e1964335858f0f2639c22c7c1d70cb2005c10c801f043600942c7840b08664c1a432c017004a06f4071901a9063271407a8a2889ff029c0de8017004a0d7c1e283cd01c613fa415c1d7026207ac0da828324da219421a845a8a4f149c23148258bee5aa2407c45308a2278c51b86fd8c32253227fc6fd24fa13fa387ca090e82289227fc6590cd61d4480d870d0e1e13fc04582931f091c3e10b9009042a401c12b832d20020a5414990151f0a1a743c0805d011e0904809882b0ab2542c806470d92b21d044bd46fd842e402410a900704ae005c0148161200200f427f832d20360a5414990151f0a1a7402e8241105620c494787e11efa22b48068557202513fe10b9009042a401c12b8295052640547c286770d3a0174aa843219412255409b8988814f285c0de821904361bf41f88e651cc6029c4f8844b0816109c21184fe814f06f419083f12016398c73286fd0cc21964335821b08b20c2c22880a70e1e2614386842d140654fc3f788632cd51c3e73280170432007c012858f13da0ebca4b89528e1b0ec44f646fd864206f400b802501c6158610b8215200e402412c900a864306f410b8017003e08541f8900720120c8412e825b202a3e1427688e70e521c74807900d202203ec80b4321837a0fc47318e6506420e6433086590cd6086c4f58451014e158421389f124fa261480f87610f7217e45004561864227ac22881bd07e239941cc8561078625fc4f84561837a0fc427fc9ed1406196433587510e82406a1f8c017004a038a190c1bd0cb2085c00b8219003e19ac10d8215004a0b6419080df03ae4e0c225842507960f0c20580ab0f263af47608e3f0ea2096c77289ed0e82280a190ce651cc626f418541bd89fe285c06a89f507e215840fb95e9142e03540de832120b603d4516432187e2158450b81f72bd2032410a8293235a1c8c39586fd064115861f88a1701a203540de801f004a158408489d903b2556c96285db0bce1834936840d1352032493e928314f2007c0128109042e086c21e845b10c248c43da8753071e1f0483682930dfb04447da456188a6274a1f8c4ff05fe27e21f1c9691552549c538439582da414a190d057056e419a111d17108c506f627f81bd13ce0bfc0de8399042e086c11189c12976114c9d9838e844706f450381f701ea57a411189550642255473d8e7d002e00a4225926d084a108c4c48161141204dc8274223837a281c07a81f72bd2088c27f89e7073203241f18561042a415c10b90590e461c3c38e9061235a41a483280a9072a19dca79905e87c707dcaf48a0701ea085c1c9906b030e1d6450e4223837a0e6427f80c9042e086c10a83f12a1e270437e838f089611445068a072bd20a4407a906720ae2894111927d104a262446c83e28dfb06f41cc83f10cc219ac3b485618ea6085c10d950f1382061c908880f140d0fc60de89550732032410d821507e20edc504842306a60d542b081310e7607cc4c495b30dd628921f8c95506430ef450641bd8732086410d821501aa03440de832107e21c344c682b71d7a1bf24c6c21904363b8437ec6fd08151c3675d82b71dbd1bf64d189690856109451f83af14e10fc606880d501920fc4369d27d13450fc633386590df90c8606a84ff0642044c08889f5042e005c00f821507e2437c7cf90e7052e02b4391871721d612b4876870d21dd0fc615b8217002e007c10a83f1015a26b414d43f1842e12b436583f12202454489d8677102a1c5c8ac43f18e461c3c87d91390da644f2190c45308a257a42258217002e007c10a905720b20adc833830b07e21c8c387965b20ca418483480ad0cee53bca79905d09c2417a0dec0d10732085c10d950f133626040de832124220e4c4c68753101d0c8606882170436543c4c0821502c6061c4d88617064226460ac835287e31144af4871d20cd0c860688423132e10ecb3381fc837b13fc4cd898701a20e6410b821b2a1e08544c889930152267419081b7030e06f44d885ab21d20c9c84d4321882e26041cc82170436085490895e9131a03d414e905706420fc24c9c4ff1336261c10a821707320a6c10d950f13260adc4d289ad8e3a3eba4d2c1170e3a1ca439392149327007c10a80251325266e064949693273e7c088810720ad262e1f9838c89ff13fc50b8661042e19ac10d89932976114c4d2899b1315269612b8217002e007c10d82151349264e50b899301a20354064898b292e268a4c5c0d504ae005c00f80ab131626b4225846b12d2023471f8e3d24d926f622589b588d6)) (q (ReplayFast.packedGroup 6 0x1a0e93391028cf7041c219860b0f32085c10a80252aea0ab48c186f90f5a4be439387150e560c1488d957b227a439c89d867b2a0227ac38086e6871b041c341843505f6115422889c113920e3498045e9882610ec3098e9d08c2044cac844578bf2104cb4343218c2252b2083c10705f6029c03180e10bd2005c01280df042a26dc04e8a4f1442034480382ff043e2802083c0e100c61e4c10b80170432086c012810703b2115c06f86d30862102c2298321146a02745348a010fae0f5cad7445781c2018c22b80a7158617a653c8a171352297c21b85f9244d041e2f486d308ae041c2f486d32bd215747ff46d3802e00949c345e981c2018c2f480c913522b0c53c850513b117a6070830b08af086410a84310df20b5a1d2c215042e55e4393906c81c3018c3c980170432086c0128427101e0c04af48457060e038408383091cc63ffc205891b08ce158450089eb074a26fa2c7c217042a401c8048fff202a4064170825d13d5115e3dd84270c163944aba43218642244c4358a7913f2547c52f43a58a5e1f52190d43114bd0bd64ca80d11415070e38e872728a1070620c837480c70094301806308665064a9841bdacca116a083c93707490416209874c80c70414a0c8915002e00a40538063020e070c0b081bd07b2402c84a832101a203543694107a832029c3dc8603002e007c01283f325221c8c322861d020e115c8d682ff0155018e3dc860300c61e94391946a80c7245408281c10f72506430187930cb2005c2e394c50c86191c2f48539092249b43d1801f004a041c10b8219042a1c5c39482f513520c2c49b82572012405c80c90071ffe403480a901305c2018c33e84c925b5070e3dc86030f26005c10c801f004a10b42f692910bd21c8c32241c1a832029c3dc8603003e00941f992910382115408387230c8a191c00b801f0c62172c8d682ff015d0706a628456820b1ee4a0c89150c061e4c00b801f004a109ca3183010386203c39181050612191432385e924da119c4d491ad126e02ac0e0858e92ab119c82d480f83b21e4c4074915802e0094a0c80de8fab559c07a87d4844703d411148f3871e29e2418cfc304ba3f7a386c4130bfa0792358c4210bee5b0c1968ab08a37085c10c821b1d7e4414760919c8747108423088630fde543491c85f7143a183c85686ed14250e5e1d1845e84170e3c52789a9041628e428d838da8662182105c9a9071e293c52986b1042e086c105845310621c340bf83970ea64ecc1c6887f90c248c4b454831871e293c1b38a52841726a41c78a4f14a61ac42fc887f071e293c4d48a530d6220c4309843b0bf22454209820b132e22bcb619317044604942da806111e521fe3bc878514651ac62fc89150826082cad9898511f624144839235111221acb5496cd149228e41c689c50876184c4af81ff0c5e018409286b0871b085c10d8453032221fc1c6438f93520e3c5648955132125761de83a712b9255610a843d11c10e3e4d4838f159210f41cc841308be25fc431873b12a9254e39d895293230e3c4d4843d0cb219ac3a884131322294c1d8845b10c61fbc91d81312d4e17f455a4991887a196433587510826118443189558fde2552470c5ff082611844708ab0926f03440698a12923728b44e980f5126d239610d82152709238639d886311c20d62351c3550d460d4a1f1c45f10c248c49bb895d1d4227221c7c9a9133a10f433586610ed2085c10d83e307320ec41c9838f02c61a9c1f9845311ca27145249417246635b2472c21b042a26421f1c43d07c6246c56743e3887a104c22c821b042a17fc4d2897f11ca1cec3a0813114920d641ad83c708522874a9a83e2934b104cb0e499d935210f44d287db10c248c44ce49a5874e29ac53189a38eb252224ced4171579266e29c92f0932f184c4b349938bee263620a83b11c7249ea4c4d2872d5126162fb82e292ff57bc22f497b8b6a52fa4b9d239290125a621d84371391257e30985b512b317dc3144955ab46254e098923a929717dc558487192e616dc54b48658c16343a0dec1bd1472296c1d7895c90631d044e24443882e075430c829d0885209e31492892d39203e227842724d91c3e39186468d4f085c00f802904360654afa81988cbb187400f802527d6081422a81088b2f10bc07143d3ada20f4c87f825b21d513fe10b821521ea441412e872922ad0e964c480d513450d3e3e5919285a31064ae641bd837a0e7c1cd895e837b25641d28a3a814f005c00f8025037a029c27f82d10e760d3c2cb865d01be402c14b87832029165e52182d109fe06f400b8215004a038c2cb468383ae1e4c219926c8b2f401c194900a8abb276407a8a30869f0b4439d84ff014e085c10d8215069e0e34908839308a65a243a995e912aa1574225870f0e82105c4078a888abb271441893e6869f0854053821709fe0a6c1688257037a007c1af83f1200e40248058f850d020ca401982251042209c41487e126a61a9c807901d0aba165c80984ad29ad0c0e3bc911685a313fc05381bd06be21941a7845308a257a41f98257002e00942c7855b0ac6252c4a98297257e0b44071901485a312b443880630606140c38b868305a121c610b88708607198410a869d048220a446786c70a7a0c0a4a9c217042a254a4a5c659042e005c3358215004a252c14d89550e52) (q (ReplayFast.packedGroup 6 0x3ecc077915504d2428429e88d101134ad4044413d809213dc0e290a4810f12b413d84c122664e849ba88eb26d242ea01ec08721e603bc8aa825d007a19dc850813d22c6529c95a88d10d8d04f62ab805e807b021c879805f007a3ecc067c293019d00f625680ef22aa097411c805f00ba13042699133228200f40098011278204f44108829047e0b6408480e6827b0ad402f4089a94e155c8b1403d80be3ba477594fd22b600f415682b7203a0e04328924f1d4615442c284a8807b03bc8aa825d214200f411c8089104220a411f871701ce09d43288490810f3ae404340cf895a02de0e280b2810f017c0779155010e098c05b408780aa1a5414382331dd208d43d18467204240748c6916300be03bc8aa90a1010e02de7d984f72691021e33980b711aa021a05bc19f03420f741bf90ba80bf03bc8aa914d027a445406780ef22aa017c899813d222a089c8a680b71f6642840188ee70cee09a4158910300ba22b419187df0fba058c95a882903920894120831f06be0f642389166856303bc8aa80b71f6609a433b805f226604f488a8227214245340d684d500624e8413d90bb03922ea4855805b09b60bbc3a38586844f1a7434c910322be01fc13d88fe827b03bc273915480bf45340779155136e03bc8aa90a1229a02dc7d9805f019f43cc02a918d0561017e1cc805f0d36124c0d684d500623b9c33b826901321f7c3ee9167256a4b44238822529b6157c18f83470646440c13d838307ad02de8a680ef22aa428402482e521e619dc19d832722661a6c3c3911522ce0a4c24a847110fa220444287f5256a1ffc41980b7217606ec9cd83dd22060d7c12e9352816f00f4106812500d206942bb88f915b20d7c05b83d7063e089c09e82ad019e077c06f901c892b03bc8aa869b0092157c57590ba864f0c9c8a6434da67e440a193c0ef22aa01242708326867701240779155095a12f4899832780e626f405742e581de45548a689b7016a0ac63c0916284eb136c1ae41b1a14e457a094c4bb04e90166394906b010645043a384d10252016404a87dd25a24b9c85391032696457a08bd06b00b2020c03f872922660d1c3a384bf26fd03be393916680cf019c8aa81b71f66096c0778295222a045c25684bb09a244cc8a688e9252e15642c6857122be4284b1590ba822f019c8aa81b71f6603bc14a9115022e096c019805d01321f7c95a90e522c606c42b190a08363019c8aa80ef052a44540db8fb30066017412d811701321f7c95a8327044a19f438e915a82534ae48994117836206ac8a68559214103be0339155036e3ecc12d805d0562045c26f913301de15c4971888510661f8c94d802f05b24bfc80e40ef80ce45540db8fb304b600cc08b84df226613d48a692c121760ac417290a1025201747748eeb01de1f740178099203a067c4d6930924120664229926c81df019c8aa81b71f66045c26f9133056203ba172c06722aa06dc7d9825b229a01748e49396822f019c8aa81b71f66096c1588687163a045c1c0901c856b155c85094a722c50ac634384bb09a244cc274914c836f01b414b88e680cf019c80e804f05623ecc03681b7095a133c057914d0526155c1a69114836f01b4027825d0d3a19dc36388d1119e4ad4414887b2266138405780ad052644549639079036d0ac6033901d017a4d048ad825d0cee03ac773803309a6539c32788d1119e0b6495a88290112089415a82b105ca53cc899807925fd019e0758ee706763ecc02e84d3022e462c033433b86760974899806b0cee45e48af871522cd121e2ab834d8f06458a19dc04900da138405780ad0526445419d84e6836f42840db90ba867713842de874a8017095c24390a10016458ca659359069a0cec88a82eb007f09ac7d9400b807e1a6433a84750e7a1e043a08783113a453488a820f0016440c0a0928d2176068494f8fb2890f465c99a9163068a1e0c88a44838a321a642628675090e1b3c437887325a2237c46c889b092a1c143728533088e17dc2414123a7de457c88a827d04ce43cc023837322b6139c27b84fd224a450428c878322c6465c83b834d06764284175803f055a048c945897e89cf1e1c8a640ed80e2011c13b4041a24a19d423a914d04ae1afc2568ee91dd61e1c3c09167222a458c05a90f3041a010412e9103139641ac28184e7279a4dd4862914121760d7c1638061033e06fc85088c1119a0494437887310f2169c3e787f9113603b429b45038d7e140a4e5d3cb0d76140e3958502938b1cac8b349bd852626de3c3911493631dc485049ad835a06a48508771217523c62fb874111e249ea4d2c4332d0126761e58648932f0ec41c649958ab644324bcc5bd12f111f6207847c8413015c10441e98bfa07a24c8c6112871123601f848c8c7712fc31d41a784d6069a4bfc67106f524de1cf95c8922b184c860458b8c02510a226c6010899137621684dc85030a042c5480f89723aa215dc41705750a363c9828c8faf10e4ae047d5883e54123d1c05721511d3606a94aa84ef015c13b46e787323eda1b8c44106e11b4e9f6867ba85e22da1d2c5f71a3d0e367488628853f16d408741f781a60a7a070c5fd115d018e49e806301c229e2083c39b061e5812031c0631586041c219860b004a0e340fb957505f619ecaf4852f060a246c1d289f4871b0e3433d852f1545) (ReplayFast.packedGroup 6 0x2c1f1875b14c5025e4ae8969071e181420a86470c8614e430d914f07c621c2044c063071e017c49e86670cc2196400b801f0cd60c1417d80ab25d202242ae906c8113085c10a872707a626fc14889ea80bf181404440298b72021c02f861d127a007c01480250cba066405384531d09017e043896d010e005c00f805f0b8a02b202fc087127a16940318a79071e105404b8099013e10ec20a83bd100a04c402f409f8b72277a04cce3f003e00a42b881951f2e05bc0b689c9014e0ef4915882b00bd025e1c78605082a02340478097137e273417f8305077a14e401789c3014e277c21c83e2812f1054aca85c50b722a5a044d2f10e5622fa043c08700c6523c479408780c629e41c786590cd61d442e386050112021c32140898c0a1cac32080878bc64c8a03fc61b290e17040334069a76a50b2033c72b0c850196300805c80bf181400b802508ca165c0f7405d8c3a53142e3941a80b73bb487a938d22b901660318ac880ab39944da8560808339ec73e926c807f0fc4a33403d8432085421782d6807315042dc859c806b4094028856a80630dd4a5c8d64805f16fc993400b806244940779155001612b425984c5099a44cc8a08fb3005e4cfc04f8682805f03bc8aa8031224a002c2668fb3098a45042599133005e027c879402f805e445400584ad006244940779155096644cc04384cd1f6601cc264914d267e440c9bd90a1258e2084414907900a900be07791550062449400584cd1f661324067914c801700c489280ef22aa00fc7d980592282002c3ef928f275a00e48ad400b81de00c401f806700b214342839141224a3ecc01a800b22aa151c8358079005e017488186bb008100be0778067006200fc02c85070a1a3ecc01e9115224a45540d390bb0b1a00d400591410a8e41ac04c802f033e06ac80e86a7136100f60778067006200fc02c8507228244947d980350016455401e808900b62344469928f0fc24eb49e2809722b6407405b874680b703bc018803d224a002c9ec915480b300c4892800b01de455402c91330d364f740779155007e3ecc0188f7d2249016603380ef22aa138c8a68059044e26da02cc0ef22aa00c4892803f1f663df400580ef22aa00c49ee91248083016c94c858d217500fe0058031224a03bc8aa86750072456c4e291410a3200fc36386a111a100fe07791550d3a1a6402c910280731c848b3400b8016456c01f80391f6500fe01f910304ae03bc8aa8ee91dd609ac1349115021a43ca01cc00b22b600fc881806704ae03bc8aa8031224a01c402f90f304ce445402084eb09fa071489991411166407401c806510de41ac96882ef27b61fac03490ba80bf002c073403f81de4554131825d1f660dcc879400b84ae019c018912501de455433a800b2206098c12e82611f6643cc88a8041008e071427584fd116244cc8a0906b0a32203c032887d203a4a3c1669319091a0d14850400b80ce00c489280ef22aa002c87982691f6601049f784eb09fa457c89984832281002e033803f04ae00c489280ef22aa19d4774805f11fe457c34c86cf01da09dc7d9804d203a122428f886f10e621d443b92d111b21fdc1bd86e5055a002c05a403f81de455488a8123007d017e12b80ef22aa00c48928ee91dd6006c008807700e201fc8358fb3226609ac88a82cb022e0b34162901d05e2017c2444117859608bc11983370ca2194c176824f05560dda086c68f059e5194118801300220cfc19b825305da196c1558377049902de018912501de4554169804b27be4282043c0ef22aa1a741a6406780ce3ecc018912501de4554043928f1ef9021e0338fb301de4554018912510fa021c13186c122064cfc05ad4132265022602e805b22064e8485d4087810e459a01ec0ef007a4552043c8d10062449407791550cea1b1c34c871522bd019e033910304fa3444077915504ae02248798267222a021c05b914c810f019c88180ef22aa02248798267222a0a04850808722661a6c0189125091621bc968855f217606ec3e4408980ce09e48814087869a019e03390f301de45540448261222a02d48b19349010d039e1b9915a8113019c879808922660a248db40898062449407793fd22a9019e07791550d3a00c4892825d00ce23449ec40678062542c892405f86ca457a02cd3ef22bd00c602c8fb300be4554018936f220500c6018805f22aa15648a680591f6613e40339133047201ac35480890ade42ec1a381b70e22039c05981bf093a445444283632af9022602f915500b20a5c7d9406780b23ecc9c7805f22a90166018805f22aa156402c90f322d6453488a85630f0a458a02cc0330062017c8aa8559229a1a1c02990bf092244cc278914100b2440c12d92c10d5242ec094906b00ea019a02cc03100be45542ac914d00a642fc899856322c6022488a8033021a42ec0d49367022e0162044c6810066535419482651045017e018856322c6017c043c7812299017e2ac803080ab5bfc85d403180be00c488a80ef090e4552018c0ef22aa00c401ec69b044e44ca018c05f01de45548508ee91dd600f4881827b027a3ecc043803121e6015434a82cb041209dc8108233226601dc03d901d058a130483590bb05e204440d081b0810f00f4881823501de455402f827b027a3ecc13490a1010e02243fd4235807a440c13d805f027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841bdc61910b621a4b3543738c32276a1b6c5b712dd0dae2d585b712e90d762cd86b706b90da61b48a9c80cf187430082c500ce0a2a0d5c42f2456036c23280dd03550d8e301836286d3251c19389ba86a311d423b808f1f5644741a8912a86c30d844e743638f72190a1b0c91d064f14b4193434d88ea11dc04784d6858b169416283630b720d841a68abe80b30d7c02c43658c92002a1b1c5a50b820d8c30e92470c92002c19d875b14c90d8e19d89e0858b16942e385b9058a0d8619d897486a3012403980ac869f581c291434d8b5e0cea1a2c605085e48ac00b8464867f123ca60433b887a08aa02cc64900b108ae23d84770eb2505c30a822a847f14e411f861d262108fe11f89da866f062c4d5432788ea11e4ad385fd0cdd0c8e23d84770eb2160a169c5fd07fe532211fc23f05a614e4188c7b90c8d0c2e4b0944d13310bc60ea847b08f20bc2017c539005d0bd60af923a858b2afc23b85af046a0b12177c1d508f611e4445886105af0ef420a94cc858b075423d84790c2e16bc42c88a1058908fe56582d305ae14e432387bf0c320754177942d121a29cc2fd823e85af186456582d70a720bd42f985fb005e59ac4309231285a2aaa17ac1d508f611e4445885911f6243417187772a590bc69f481fc85cb075423d84790bb2207c40981ff0226079a16bc2d705a60b9455f42efa6522afa172c47508ee44ac88e84db26510b2e20a82e30ef2533211ac2cb046908ce42c823285a716942df85cb05a625d416bc61708f611dc3ac82cb0af90b4e2df8abf0b4a185c16282cba50a243ca1642c588f611dc0b6857e8467228411942b58c3e503a158c08d076606d2155c42325c10a561b687ae851b16d45f742818b6a5a1213cc62d0fe252f213bc6eb0e9e55fa13ac313284e0d6c1e2919e84cb10f414e8411069d094eb1f8e26849f085494481c0816317ec058423f88f211ec42c42358ba2173c119c7590af908c62098df0844f103c09b864c844b0e9c1d583a117ad086e30e810d040908662fb93d32861085e21e84152d6e17dc22f877f0f0a4ed4b4542158bea02c208ec0d5053a04743ea420b886659a2104c4112d0d07ce4b88db882c300b40b080db2c2d06de21781f2836302cc1884017802e1dc2052c017014906ae00b892e834f005c46d4199802e24a20c5c017122d006600b80188313005c2534157802e19b209ec0170d2d04a600b85ee8247005c2a94117802e1022086c017031103ee00b840681df005c14640ed802e1012073c0170315037e00b8156819f005c1fd40b7802e0f0205ac01706d5029e00b8350805b005c016409f843e4bf204cc5db0409025e29c86468113103cb4340638c0a521a02dc0f51ffd01663ae800a80ab1874a6285c70e4a0a2a020c5b50ba500fe10f8334807b1994361917704c6469a019c6010a72171431f40298c262532012c439003f1d045584017804a007c183802908de11a400b81d724da1784aba4017803e0c1c00b802501be00a4234846f08e20c2449e851b0066076493687331d8a399412c8986806724f400f8307014e005c01280df00521cac38a872708e20c2418086670cc2196433592e9007a163cb2583a905e900a600f8307060224f433386610cb2085c00b866b004a00cc974803d014e00fc06f802900820bd4ab594f68083398c02a84670ac100a605382171382270c4c08029139100fe49e801f006619ac32c866706021984974803d084a157410b821520b2415c020825912a900f618489f88067007c1838309127a198433580a7006627bc3b5875b001500ce49e801f060e029c22781d906120c0410b8017004a00cc06f805505ea53dc11d8ec124da11ac6044033889e076410b8017084a56e493685e70e663b04102825b15d638fa014c0d10476402200fca7900b200a42fb8089127a018c10a841521ea00cc18282fb007a26a400f89eb08722ac435896c30e76082c09888e4803f00cc1828089042a43d410b9105002e007c32f84ff04ba450c8ab871d09da239c8ae913501f6449a01ec21521ea085c8828ef11dde10542fb8017003e10bc936843508c2242443386db0fda00f406489f90cbe13fc12d803f0156450c08c852f01d62974a5b891a807f085c882823b09fe3b2451640338052016420a85f7011224f405380330616025c01f843708c2242402d8862807f085487a8217002e007c4f78a0b043e197c51c803f0155016e36d8217220a105400b8215142e016c1b48361217a445c575865f13f1025e0538217002e007c10a80251352037c80f85e9130e0bd406889c10cbe10dc1d18455296602aa019c93d014e022410a802900b243d410b910500c6005c01280971352037c80f82f5086e1ac410580330732238204bc2ff127a029c04482150052016487a8217220a3bc47768eef082a17dc04b809900660e6404f8a29147210e414e921306c24b4a04fc0170432007c10d8215004a10ac2f68355086a58e2019c25708c6445c4348293052a22247da915700661a7433b8225256a234429e85310b6218b204cd3bb1411025e17f893d014e022410a802900b243d42fb809707360ca4b248a2a812f50fc231402980522b0a044c02900c61f02014c02900b1021e3ac800a805324f403186610cd6021c53c8415071e1814014805f0112029c4b4895d012e1cac320876b0c36) (ReplayFast.packedGroup 6 0x2ec93295b3120a049409d922502f254349be87fa80131d4c0b18500800f019c11585f903a60034004800708f611e430894c306e20e1c4868817117218ac1188373033e0dac1bf924105e211245c58d6d2a5a058c3a98383286229940bc844b079613741c887fd14960c343f3841910ba0b9416f80fc870711ec23c822b00ce530c48686110bf20dac30383730462074c1c385a506e2204c4bc8a452d4e50c40988a61079653e21bfc3730462019c115847b08f2530c45c837f2a76275410a891c86ff08ac03385f908f611e4a6188b92d522afa1b5c373046208ac30880670bf211ec23c94c3117218ac0e9838710b624141b8881306fe0e0ca9d836b0842543437696a915550e0e115861100ce17e423d8479298622e431581d310b624141b8881313ca1084a8686ed13a90dfe115861100ce17e423d84792986074c42d8905121a0e1ca968acb06f71ddc925437392de08ac30880670bf211ec23c81d30b6a0e1a118c22b00ce11ec23c94c310c608c453d437180ce08ac2fc81d308f611e430885d881ff113c1e594b702fe4b2c0e383f506020c2403680ff2a1d07ae36a929082bb10e4adf412d8eee1e6a033c067025a2b1200bc1eb02ba055c00b80ed00f20ad21b6d25f020d04b609689aa864f103cb66430b83e20fcca59412d864e04b42d2861106da0c2c2da897d156e17d4a4f8a8b0da250442a0847b08f24eec9508a55260a4c7c1d8932513ca0754a4894cc86175134185436d86d616d42d3944d12e90dae2d38ad0864f04b419385a7157d0bc623d847903aa4e4c22482f0864f0c2c30885f708f611e40f886d107e6103439d94b30f3623ec44581d513b5010e05e81c92ada010c016430b825a16d44b741578c3e150430481d7040648f43b680e708024e52096c12d135608ac1938abf02ae25bc30885f708f611e41c385bd1da9055e55f85f70c2211ec23c830b06d60e1c2fb83e70c5222e491c879b0e7622f4443847508ee0db40ab891d2c42273c192c6090a820c921b6c4751d8e156476a436bad6e29ea1a8ce870c510c9e0968abf045626ac1938acb06a20d3c4ed4351954a17d4185432786a208ac53d8aa50bea25bc30883bd064d0d464d5812d06a2527c0a9948b00ce0da62de903486a35134568423586e2214c11a433b8a82182419d874f0dd6057c3d993bd0ad9055e30f847508ee168422796d7017a08140ab804f223a163488c434f8c3e1684227927d2916005c102433b8c1615043a7815f064b16ec2b4430b88f611e40ea8613070d04b609689aa847f240ca27412d864a0c2c565823f0bee04b211fc067293e08fa19bc45501f60802185c325293e0c940cf833b06150c964b7832513550c9e23d84790c520cdc45b83e711150c961928327067629ea1a6c5f7131249ea19bc47b08f20e341f68386864f109497b816d13b6058c9fc818900f211d423b91190ab244aa192c22b13560c9423b847b0c1e15fc94288bb0c5217dc1938acb08ee11ec307857f250a22ec31485f513aa183c23b847b0afe22a4403833714f50c8e3ac8322866f522c09881b307321eecadc43278456183c23b847b0afe4a1445d95110c510c9623b847b0c1e15fc454881f1ad908fe19d8a868467109422781988457019c5624099889e02649fd412d84660fb4115406786d208fc23a8067069e04b41a68425064e2a64a4f93bb12ea0dac52583b7066e2b443a093f714ca0d444fe87bf06490d4623a847701261b1426c83510f210cde97587bd28c626849de91ec864f0d3c1a6832700ce04b411f949f27760cdc1b685ab08f611dc3ac837f0afa112444f894f138e23b41db946e86db273c2368964866f4bac11f8475066e1ef4a3193bd224d0cde54e833713c90d36193806706d208fc4cf89b313060cde224837e864f019c19b834e86470edc3c64235921e54b2096c3690c2a18644d9818b13c1019e0338a7b047e0db40968327046a0c8a193c61503a611ec23c85ff046621642d5890d070508d6096836d0eb2074c1b4823f06f608d4a3c8364846b08d42d585af12c908d623b823513b50c8e1b681d3047e11dc54e89e50b5608d4119412d86da1d6430a81d306d208fc900816306e60c8c2f985ff114a221c19385a5071e04b454e897d128e0d342949516871f113c24d800a864f1874193437b86f608fc23d84790c2a08cc1b988590b56058c4869201070750b44e7437b86d2019c11f8a6f150216ac119437388f611e430a88a3064508ce23d847708f21854119436d957e0da61b0834e864f0c9c56543618f7e4d8a1a8c85f11e90d3e0338a7a864f180c3de864280cf019c5524311a4721fbcad18953249500e630d803885e30bc42bc952c85df00042f842d389464a9c328801109210b16248844c80cf0b4c03382c506210b4e03382c505a618741b142d38a52019c11f84750f7250641b982ef064e249416994510db60d3c21e888f2462505c9b1894085a7075423d847905a62462193ca93064e286406a89ab10da11d4a2886db0a46225443595cf14890bbe1b089830e465142033c2c5047e019c1b48acb06e617ec17789cf129e24741b6835085df0bbc4b7436980ce0da4950837b15950dfe2d5822a86f7276c2fd847b08f2075430c885b120a513c50c4369847e0dec1bf836886f7260c4dd81d508f211ec2fd837a86ff17ec23d847903a6)) (q (ReplayFast.packedGroup 6 0x19a224ac40f129a3652247c8c3030b21ac9b6417d830a05f21f3c1f507cb036c24a419983324a8425393bb07ca17d43098621091e36f420783b1129a0f9c24e8d94891f17d42da8bf887cb11243098621091e0ef42da838d07ce0f9420783df01ea0bdc6bb448f97ba123c5fc44a7a54206649dd84a7095317d46fd44a7889218841468daf17de534c1db80f507ce361c24ec2f707bd100603995e28333006495093bb199a06642008cbd0a5e08aa200c5b5081e11ccb5843e7885e18242329117221a1f042ad95d083332e5c5c985f5091d006695094bb0c3e10bc0eb85410c124eec0a5952f07ce0664a63846502c2006420080790be2168c28a86630cb61daa24dc52f17f1124ea188dd2891f103c297968688f702b4849806d040511d62978dfa88e714bc66d417d82fa00b21f3d52f02ad0de61838028837301743dd80288247048c02e802906021eec1f3412380ba182c014928327f6113c0eb84270f261eec72d8e610416493c23980bf27f2102c1bc81b8805300a45b9805d2832048c23d80e507f71ee480f412380ba00a43dc941916e610cca2892a90db61bbc39d8e0302f6048ca47948b24fa04c40648d6728823712091c74f091e048c5ff843d1ace54944309235246211d437f8ce307f62e2c6b6952d01d60f8c0b187532b15123e1de83b117bd00a60148e2888ff05dcab343e787ce2dca1c1c41308fd00a67018b73093610f401483830752124c297848e892735849138c82891f08242474383a89a0172014ce0309362dcc24e838305f60ea401486110c565a1c45b88c30826124c918886b2d16118c3a98c69073239b224ec05d086207c21d5c723228500a61d5852f190633746cb84130051126e24d8e0316e60e0c24e843d118621ac9808463077a2efa251c5b520c5126e7018b7307061274461886b0935088e1de8222893b085431685b517f5126e115846307760c145d6449581ba00b2249c413081e31721d5c3ab0752124c74e95bf19b9124e6268c1b01ea58ca247c45718790ea62fc85f51905029e37d86f3014d030e4a1952c804f184401340b1ab6e4a24058405d9c56030c1d4805d0f7e0c1c0ef848996e611be07283f188f6407a061cc890186527c02ecb7307e2380c02e85ff087a489c17d8d6680bb380c06183a907e22dcc16c805d09124a84237405d9912181402e4489935e306c1378c8287e30ea40618b731c060fc421e95bf2cd6218491a848907c62e2c6714489a7e21924244800a87e3380c1d480c307e23222145c5c705150fc65b983f1090f18740f8949707e6567a04fc3b5013d0ea62438e291c060ea45b9440d90761032202c405081912362fb862b250e513a1f3c10b07cd0dee22385f701ea0decab343e387c6338a138c78104e10dee9f3881729a648e41bd448b8eb65c52243cb73090e122c04e8e23191e40b46e5448b96e60c1c072847b09160e0c808448b8e56407a244c75b1bc5121ea4f80c28907576cadb447b88f603540698c3c88f735840688c8288e3184c3ec9566827703d409d40c39c56030c5ff426f8c3210ec2fd841512122ac423086e10dba2184918943724821a7c3978468818709bc23880c288f31b3c34f872f0dc211a638288e308d111de29c931088eb48c49208ce286371e5418d426f85f609ba0d5c605035509be09980c304de11c65b9846f9c3a22d46b34007800e1a2a09ac0070269003e003800e88d7001c3e14469800e2232206c00711391026003935e880f001c3e24405800e1f321ffc0070f8d09be1378e1d16e657c4ad3426f96e609bc1f8cd9d2426218491a956719c509be644842f04de1924005875b1bd10eae21d843919690aae217826e81872ffc1d58e03026632241808e1d16e656dc404923501861f94671830707e1030e5b980d303b21874227953d24020c1c0728e652ab6004c061955905564c4c80081371b890fee3c58de887e3559c69843ed853a1f521d5c13316e60eac701830102161efc1f3cce320da0f8e07a8d9c82372e2c867811a87570eac09943c1885609ba1d5c18b1c0504ce7148e2b16e604cc1d4c383074717dc20a9686826704cc701439181aa1f5a1c7c5f504110e1e2fb842106e718441b941339c520c0409943838a5e3872099ce2b16e62ffc09985b5277618442fb8629117248e493d8dc485e3453c3959136826704cc29783070c2232241b18d60826718442fb862b11721fbc91c813305e251746e241338bee184431588b924721fbc1c18133189a568c92585b5297e04c439d83571afd04ce15685f70c2218ac45c92390fde22dc918844710061ed43808c8903a656dca8695a32496539406581330cf21cbc37488d70a2214fc44543838c223224a578d6686ff001c20f84490bee18ac40188b7117248c491c952d2d3e1e74397869f0cf21b7c4634373887a01021b8c609036d0dae2f4850486c716d4a5842f1a4f63172172c0f50b6a534a16fc313108d0a0611d91bc84a30c4c128407ba8e6093403d93f882f718741b187b9134103ee22a8949040a05ec07d426f8c0a4b7c232804b0437114c10d80bd258908c6a2387b4845f182c72d4229885208a418986a284570ef4140417990c222dc47d845f12b21e144c2413b821641b201ac22f26b200d207ec313078a5572006cd6d001a2e2a033c21f04de1dd4a3491c725f90036003874100c2) (ReplayFast.packedGroup 6 0x43fa0cdc19b1f2a3e8c0d78faa848f0b247e4420f8bee17d45fe41f581ea2e62074c41b083231da040d2790f3d006626a84c91fa1001610781f5010221b400280192cae11d40748611048e18aa074c00508ea00640fa808110da595ca5d80e8848f22dc91a82fb048e0a3c66895671b150a3e0588ccb06f63612123cc452ace304a107c00516bd03a6308963b0925039e3038978812b03a4666400585f600142d2801901ce5abc3088629060a230c590886b1b31001600c80e72d5e020418f8571056a067c0fa914f059e1d4c2a0815921460c14ae2843d29062c84882820f051e12b41239135187e1aa4971806b021621f4442906d0fea1f8c00283bb222e22bc01b9003012a42f40dd8fb4851f590c0db828f04763f12167c1f5229e0ad40738081001615040ac886d264a089416781fb0b3e072427094c0859f18440b1843d16ee2c4c20a877f12cd0ad60fa80e7229e0a8e2da8ae883eb0204b3a81f4852b184431483bb2d050a3e5a8852b16a5039e040967501ce16ec14781f58c421f02073c01901ce0a5404096752cae07d40738019052a188404096752cae002c3e08611051e453c8a1862b116e230c43582a31196085c67342a389ca1dec8ab42958a5e336c09ac36b1901039e17d80812cea006431087c1051e16ec31096750f8252ecb2b8541026a450c0738159264a091c61f40e78c4259d43e0914f2976187c2a082950ea61ca48ab878101cd0a5600582950b3104d6297813519010a56272830522ae0f743be9116851f188429d84d72285091e35b84290ed64de4331831706b615ac385822d217e136c167872c826b104c1238a670269091e430886324621fbcad38e212d161d4c1c3932517f104d66ca80b11b4103b62978c80811316c463f408181122d7c04085bb00320224b5784ad0ae22d24581893b081e4fcc0768611162654cc21d8993299a259c57488af16ee2184431886902c6181c91a87ef111207fc911862b00c202e40988135298207244428b6d09c2125c28e86f9225d03b6044801916062d2404085bb0a821844a998ae9264a1d4c43f80ec83d70ec421e838c811302240f5801918e2093c6fd41eb9b5e022600c80890a5e32040f5836b19b507ae00c8081011214bc64081eb2a0e091c3f795f8848f16ec2a081d90a5e488ca2e81311c422fe4303818105f6137c2b441eb811206162978dbc8113115c04440ef83d603ba044c019011217d464040898032022462d4081810206145af42258b622d9a0c2c081003203b4b57886911122d9c2d8952281030064040822500320614123861318e217e431588b7246a559c17d8d86848f06140408ccc830b0064123843b06d60a3c31688c3030a316a147c36b0b6231ea123c081048e1dbc65f42478b623352112c5311bea33541b58c7a832717dc2fc8c7682fb14ec8a140e981ea361a040c4d70a8200643108081032616f40cc93252a8603a43a9845502f902060ec86f90c0e10c473587ad010216f40c082fb09bd0206395808083271f040c941f58ea606de30896c08333060430f835d26490206a5d8080832752ec1ec806d222d05f6b2b817d094e18440c9417dacae1844a1b891112262224435817d0c55064e31584e92a2505f6310852f04a6484c6c6416188724db20a8c43b26d9052e17090fc827f10bc23240db8c2658c2040c06d07b2442a036c081044a01b2040c2250101029e1ec911681030ef41d88bd480db2f941db8da48033066403680812ba205442d28745067654bc21e86110032054c03a886501b605f409f968b0f6e1d4c37f94a90b3e127c05a80a7054504fe09f891280330664036808102a200642d2833b2a5e1844305842f15ca052c23281610942064c43088cb1625064e2da95cf15bd0546036833b010206640a885f516d90546a9188c3027f21ac076d5cf169102060cc8b5e80db01b4a97808100eb01d4a0840818c1201b431087c10332595421782ad15ca02048a793bb029611940db82b507ca156c2ac819322ca449c85e867f06061d5c3ba83df22ae091c1478299220a43d414a8fb481032b94b2a80ec80db01b421786092a5e16ec192941102a61b4434881f501b605f404093050e6e04fca3e83e4810354bc217860902a607d406d817d0da216ec16181510e920294250813f01023a640e643258b76182431087c103325954217914f2776119409885b515be2b8c4628aee82a310bc0a882c307cd07ee2ee907281db184431488c310d652fc5a7821716b101b60368079085e03b206ed4c1260a0c92036c1fb00da5044a978075a83a1b42036c0750b4a07ec07586210f820664b2a854127760dc415a80dd0ea6168c306861f0c524bb429d88c300da450c89a886b1f6a12ec27542b594662d8c26c8b4283f710bc2dd93bb03f6504430481532a5e1b440fa930501b605f42cf41fb8b7601d631087c1033210bc1b881fb00ea03b20fdc0eb0b3e0ad43a992ed229e42f40368fb503524f9c56b40dd8332058c06e81fb161e5adc58b44ed94665a9459b44eb96b6573c5a24339887a220a02bc057067113a62238d7a81bb036c06e431d863a41dc2b244e78c5a1fc409044df8f26187c2a09609056a1d142f886b70ed602d4aa18513119113663a0823c89af14c42978e0c81cf5a2c48689112472222417182151c41037606e80e6894f14c46f9449d830e))) (q (q (ReplayFast.packedGroup 6 0x10ac18982ec86732ddc1c38b028057045c1b880e511721fbc01590550a5e10c416782758e564042015c02b0c42092407988b7246a184c94a88b924721fbc9188371000a13e4920952d1ada2e2c22886ff0ea6058c07582ff24de09d417383390a4a0b1a19cceef109214aa163c2ff0e561c9c76891390efa1dd4885913f058e3e6a13ac371053e13ac27880b10a0909261808004825314bc27241178bea16d4a9140b786723282028c79303ae10cc228831308160a94453860b0496092409480b700a2045c37a82748abb10542098c1e84f309e4a2796a08aa7306467387e5194d15466689495194514ae1ef911700760ecc98a413b8a5614bc5b5411d888e57fa033c21f057100160338d95000a019c08e8b6d0bee17e46408e21069e1eec09d8cda8a03432c69d42e58ea60644280411d80ce2fe4172806719b652ec08e42e580ce11141728b6c8a7b54cc60b411d97f225ec6f040678a7a0ab408e852f00ce043e5bb82a9083e0a8c087453d823a144e2978371165d13dea5d943118cd125e2fa851284f316d45cf411d823a0dc403385f5000a184431588b7117248e427b8279091a16d45e9427980ce0dc408e84970c2200142fa862b116e22e491c84f701aa52545e982790a6f0c2467b44f7a46250c469a8d272902112c69283c306264c3ca5d8c9e895730bc0588d34892f13dc5a04431859e407a18ac62d11721fbc18a43ab965252545ac4315a992525458342cf81aa0c5208ec067000a047416782f1075608ce30f823287570dc41d582a2859f169408e837100ce0b3c30f823300090b3e1d58611059d0eae2fa8471194e51fc67342cf965e52545bb411d859e0dc40728067000a1684a5d80eb023a0eac8098495092d04762da8bbd1806047457442cf86e20b3c2d2862d11721fbc21884aa859f10c416782f0886317d430984710c5622e43f784e487570dc407286210b4a16ec316853b117240443f7849509c9052e831814b2291019e0338431075614ac2da8bf4875700143dd84270c0e0eac948443180ce10c4295852f16cd10c600287bb0862019c31080050f760dc4072862d11721fbc29d84e5092a4112255cca729923062218c60b25523a5c9fd4067886214bc00284270bea07b41b88b1305462cf45748611165e1114a699199092e18a4255951505c2058c45c88bd0ea614043f7883f109620e45a484e5076e182c0338309164114d65c394c9177907b629785f5069e0dc415181ed09c910c6218853528a21c8c21891428a6b10c400285f50c2218ac45e87ed11721fbc1b880e509ca125429a94a502422e1c184808d185114d65de85b50b764122272cb0329922cba254c4a901a6035461744a9a9ba2bda24ac0d301aa30ea218c7bb00090cfe303833e86fb104420a8d64862f014c18b4227875e089a13bc42d04ed0d2e2f5837c80af0d2c02b40598ae201621bcc37106f1101e21d896686fb177c1be438d8c22232a19ac4310df21eb209cc91f182d001629b8139000a135c5b641398272154427284a91b2a2fe466d8e210872184c2fb853c844317dc1c641398aa2139466d86130952365421c8aa117f212b400283bd123e320419d8dbd081e220c24a896724d62184431853502d205943818701246a48c44258899112e07fcb4580f70eaa0ffc203813904421d0c19a45278b6a0ef4293438d882a0e322a8c5f5000a14bc27284a906e218445898ae9165e10ec020c41100810d9e1b38e208a8f10542098c868a7b105402044e58a6e2fe41b8861f095236546af83bd08725494430923109ca5a2c2dd8de10ea614f229fc5f908260e3229ec191267514de29b84a90bea16d401595228a6f0014299c52f15d10a7e2978b631656107c371829e8a4b11d45af44a9895237ea291c0b5134912a6002852f16bd124ea648d4e800b00141158492800b00145e644939b0e0016002822b0952124a278c37109e1124e249847116bd124e2498ccc800b00142fa8bf8800b2fbc24980051731058631588c310d60582002c6130c56230c43584f5000a2ef216bc2d71bd913c62788b5c8a33184cb20862b116e48d428c88b92472144494a851b9bae513c6a1451997da4a546e8400f8fee003a27bcb2509ee2cea289c48d289e1b8c2ea85248a232fb45f9848d1771141e17090fa8a0b59047008c771aa6184475645038bf218b445b88b924621fbc28194bf1ba1140ea1884f889ff53248658d3689f35a6c63144f78c221232274c5b5077a5ad2249c4e9092613a400284f70bea13e411584e889f308245d944f78bea001427486110c56230c43584f504562ef227ac439260113c65b1848d165513ae63b90f9186913a66fd94bb0bea0a32272c3a7286248b420888fc89bf136466244db98c613662da8026894f1d6c5f243e7a8622eda1f2c3e504120e8c1f344a19a5203546c2449796aa597c5b6428d9ba60a34a5f449384562fe222bc2091a8e1d6c0db43e58bee17d41f243e784562f0a1f2c22b17f90e1e3f28b2e85532db43718b2e846f144c1544051822e2192026c23700a2013443240e9ac9a03a46d94371860e00121aec44b1d050c962a08a848607195493b40ad8a82011418180ac862f4d342b187ac808b01240228566860701bc039940e85d31b6405a42cf8b6a2e6215ad33f26ba0e4a147c0f51b4106be17481af04c233a20d7d0eb04b2) (ReplayFast.packedGroup 6 0x85445e87ed0a5e551c1528d4f2576342c18983c502b60434a9440cd82520b2c0028029042a22dc91890371b0d022e002812900520b2c10a88bd0fda14bc13a80f3070e0c840458d3725760bfc67c408b8866182c10a88bb0fa60a0c45c8891116e48c429785a90bea1d643d883b70f1a589439d87430e7e1a644d287a90dea1c7c02690e7041a0cb4158881b036a06cc363808b010a059c468928f256a10241ff8f7d259a143c06685208643085445b92310642085445d87d3117220fc45b92310b521d6481b9417076e128469483eb07c21e3439d95c3134902de219860b042a230c43588bd0fda22dc91881d70bea0014014831b06ce49f4aba80bf016d0e1e29785a90c421f041c3427581e617d40028129005216a430880e50c5222dc45c92310fde48e413a82f10a5e16a40028621282e0f841ba8387186a13ac06a90110e3e1baa178cb2b29922bf213ac5f5000a00a42d4862911721fbc07284ff15fa30d429780d504ea407a079c129059603cc1d595d1000a14bc01485a92916156c17843ab82520b2c31087c1000a00a42d4852f0c420e1a190d0371ae10b2e0948b5e81e7001409480290bea18442d486210c5222dc918937711721fbc07982cb064240dca0b83e106ea0bec6224387a29e450c2e684e309de13f427d84ad226a449c7da91570d3602349ee8f7c864307642d48afd169e432c22987591686496427642cb8bea184401485a90c5222e43f788b724620c6c1908387161d04a60948005024616a416587bb1d364aa218ac75911e10b2e002812305960c1c180852f07564eec18a43ab8a5e17d430885a90c5222f43f683ab1a6a4aec29b43ab8bea085a18ac5f50c2216a431488b72462123481b834d1a490b2e00281230bea18442d48629117248e41838b77289e2cba094c2cb060e0f942d486110bea18a445c87ef02520f9418383ab062a0eac07287bb1d1217d430885a90c5222dc9189037060230ba1d5c5f50c2216a431488b916061fbc2d486110c4e53247228b2685970c1c1f285a90c2217d431488b924720b2c29783ab15ea0f9ea278b0687571fbc35e94c916650b2e1f285f50c2216a431488b724624ddc18382cb062a0f9418383010c2216a42fa8629116e48c49bb82cb206e1844255949518a10c562fa86110b520f9c31442cb8bea18a445c87ef07560c541658af50d4a2cca1f3c8b7246222e43f7838687cb00141be438786ea0f84a0b437d96e606e41bc846e85d34ddc1744373a6ee40dc6214367863640dc657434f8c92021a190cc7318260c6e224893285d340dc65642538b5e085e3ac96a4800b00ac0028bf8825b105421e86112d6e085c0bc8863246248e4096968a800b0d3c01582e9000a0ef41b8832104a60cec1b342538dee218491894311bc1001600284510c42092417480f306e20c840eb802b04a6182c2199575054a0c6c2da83bd06e61c2438380cf0a450dce219860b2aea0a94a45820b03ae3e6c4ca949a86cf10442078d3a84a70dc4310837d0f8210f42da96b709d2453c5b885bb04a50d3e174802b06cd0c860158c81123e0ba6124802b1bf50b9e8658dac85af10442098c38827304e4665400da4ca23ec91a800c858f25cc45c429f92f6331a13ccb0121962d1a115c501187107b65dd8ae7295e2e12087c53d197900ae0878533045617d4104822b021e00ac1b88ae917de07b406a834f092e300a115c371021e2ef20f6c5f5064214d2087c10f03da144c20885f506e507b6115810f84f200ac289852f06e214940f6810e84f317d41b882c700560a7c00282d7069e09e417385f50c2218ac45e87ed2576136417f8cfe85cf13645a742d786e217d4308862b117248e418084d90a350a7e1b882c7000a17d4180829e85972bd48658b26807f0edc20b803e858f52ec015429f89b616d4281427989b2350a06dc52f041100ae06d802b17310916208893881b700ac124824506e2001429984490c2617d431588032d1a036c45b86ff0ea603ac91a8d6d02c609e416388b7246a35b40b188c310d648c43a9829f1d62129a163c4330c1655d415281d708a249bc18d824b2936033c11b80b4853f0f9c5dc95091b322e8213cc8c310d622e43f7827929923ac45c1427995b62df41b58bb8848b0dc42fa85330892184c315968d0a2222e4461923910d60b2c7588bc2822f14bc2464051848a0a6a020d69516c500ae08b802b03ae0dc42fa8005117222f446192390fda21ac028824904f2182c219927d2aea02fc02080b78a5e188407985f5016e08ac26f40b78a5e0bb405b92bb05fe08ac64a40b7816e328a020cb0f0c222c2c21e804084f358b413c86110a5e0f942a84051918621ac45b9231246a00ac1b885f5000a184c94a8249058e14bc2248d6d17164904a96838702c603ac37f87532a1249bc125829f0c1610cc93e80512aea526c173852b01821e84174429f8a5e18843e0829f0a56588c83a83990ded0b1e124802b0bea0b1c16b42ed88a24b82163c3710416188407988b7246a184c94a9231000a35b4920952d02c61bfc3a98431058e0bb2218c37108ae374a163d2312a5a490437f927d0866182caba80bf04160b1a1c3cb2900822d3a16bc62104921f0407988b7246a184c94a88c310d648c40158371000a35b45c592412a5a058c07586ff0ea60bb416b851885db075ca84926f0a56)) (q (ReplayFast.packedGroup 6 0x12362fc92291a7911fe2fc879688df16cc49f44658e821e3447688ef113e48e42c042c18dc60364160944e88bb16f4a7c43ed80320fb222bc3f52605006622b80190519115e26184cf09a23f52218d1471f5e06b484f4409a13642440d48f9487ff3f9cb2884bd1fb50fb6b518fe487cb014c24842bb99520aec66040e1887a03821c1c30f07050eae1de961c87530e9c3ad833c86330fd44c541478632051c2a2433d867a1f6a11bc5af046d0cbe3248def00150abe21b841108b6218c0e98137061e0aba15dc21f19390abe42587ef03c20cbc19982b7055e0aea1c3c29d09ea5384a814383875e4984441404d8866182ca2b804c86fb17f416842378eb24e9481b40df819e08da016c02d01be0cfa1b3c21f1a090d0621e960e842717f41c1415586260d020a2c14502aa00b2007c00f02810846108821310ad07d60fa8bcc86bb1d0420d806886af1d6490b422d845a00b21aac689282d0b2e37182cb289d0cb61dd845c85975514481401f803e0c1c00f8c0106022fe43df82cb25d618142129575017e4e443df832d177a0d546018bcd28fe2ba21aac42503ae1e4ca2892a9293204ac205924f0612119c24c871d26362eaa196d2eb01921efc225945b07860ac45de8c030bf61b8c5e6829d2bae1d045ee42b1a8a22684387417b8eb2301a00fc17b05f6007a13bc6010ad1007e5fc801f17dd09be2108844803f30040bd9419087a0c1400f8bd304ee2b742fd8963065a2dfa00fc355283209bc2fd921310c248c421e96630e76007ca0b802905620d5c2dc805e86af0bd45c9426f86ae255c1378bd286af0d5c1488ae886af2bbc5d880f5077656f2196c605085e119409888c506590d56a0c8c02865b4eec5e2417b980205ec5fc8bef065a0d5456d8bc3087a0d5cadf8b7c86af17ec21e801f27762ed21aac32d06ae10f41aa961f116a2e321abc43d2bfa505c0148605087a0bfc980886310ce48e43f6944f15de2ec43a6802f17ed0cb63dc832d05950d5621e961f15a90cb619687b928a21c8c2c5432d80520c8421e9417122621ac6cc82ff17410c86014843d2b764c020bdcc0117f22f345f7817b04622ef20bdc2b1064205ec6014321977a2ba45cc84110642035460194510db611fca2a43218f721bf45cf4177aace05dc1f642318bf608c2132c39b061e099217ed4232b9d0bb6189835a85cf09d480f42d78bfa59ca165c27502850ac6574815d170d0a7e005926922961dec8a9428da3c2481c2658fe685070f7c17683dc84f35a3c378896a84ef2f1c1dd8ba2807700ec1da931484eb09d406a80d316f909d656a80d915b508f606492ea800f04940034231887224c2117c29104dd08ae0b1803882df4e9c5f541398eba23c205bc4410eba1eaa004c009027202dc00281232a4e4eec0da85a9011636b43ac83b7045623d4444852527d902de0048139016e001404581230b5217cc118822f047a056c236951102de331a11ec46d2d5a32f2118c4330f763a6c3d4422f88da332a09cc0b70bee022c71040b7801204e411780b700120014091422f81160014091822f036a37ea117c1b3116e48c418d8ccb206e0c04658422b8f1a1ceca4d41b58f7608bc0da41398272022c00280b7025a389209cc009277604e20a6c0051c3904e6002808b027206cc45b9231029a36b481b83011ae905360458005027206cc45b9231069a40dc70083011b3504e63088e251b7e043e2da83508013022c0028009021e17e41d49657087a04e4b3a82d7077a490c4c84139ad5a3162087c0090116001408780b71905043e48f80098116001400485f30b9e17e41d4965718de16a42138e451cbe1eec3d48c5918721cec3ac83b7082e1e3418488ed11de309c918884b043e08c2018cd65294a2dc2004c08b0012043c09c80050062015e43687210dd500c609c81b3116e22e491887ef006231bc70090371b0a0bec6a6953f16b900c60d988b7246216a40ec844f084600c464393770eb240dc11e8c6518921cec18983c306ae0d547df943d029a015c152802c806306cc45c88b7246248e43f78759282e40dc1f081e5026208ac6cd82f900622dc2115d24b0e760d5c1b24139827206cc45c87ef04560b9c637422b836622dc91890370eb222ec3e988b90fde16a430787bb084e09e41158c59076e560c3c6422ba19652c46ba82fb1a7504e60d988b7117248c43f7822b219640dc09c8dac8457321c1a68c588273432c6e18d7505f208aca9f8278821f022c0028dfd000a022c64186110b6a52fca9986291bc636fc45c83130786108ca068e451c490026004808b021e17e42368c16821f09d400486110116043c722813884eb00240459657027209d418d829e84eb022c3089657021e108c13a827706b904e618d813884ef0c4c0d988b90c421f0421183c3281a0c6c67042758636305a087c1b3116e48d438c810e80130014308808b0752320c6fe80050116337422485b5297e54cca8a91991bc600246df420d892631c20dac4330c16075c3c9844f2b720bf4081820b2aea49f41ed93f9017e4d920d9c60f1255059e002812306f9056e189815f0f662acc1e2827682530edc5a140f3854a0bb2045c08b08b217d400280f30a5e033401440f3811617d400280b716e503363ac81b6816f16a43ac8a32811703cc09485f504ea0b2c04583ab0f2602dc066828d0856) (q (ReplayFast.packedGroup 6 0x17dc2fc8b8c82b7028c1b1802b006200240ad88b71c8a083c412816e841f20945cf415ba46a48c40ad82e8816f2e740b99235116e4fb4b5485d10c4602da0bdc20f2d51056e5ce956715c104b645b923105d100c61b1802b001206cc051812d0ae20944018823102f500c619c85f90bea00c40ad8b84867310e426c42518b4e0942118c5f927762e32096c43909b217e49dd8b7a8163094c5f64031a74e2f9a015c12d060e00ac096803100ba52343dd8488811705e40048bbf0fca301a018c02b01460d8c0bc800901162efc48a8b72805704b401880a306c602c4722802b06e217d426f8338816339141b8802b046218441bd8b0b016232aa1bdc7e509322c5a015d49f005508c65788c0d28fe307a018c00506c608c409683711c8a527cb2b8c8116da184cada88170fde0dec0184231825a028c1188004861b14c4589423186e22c446528611293e305ca5885a51c8a0c34670408b81162e6a096c12d005105e60048bfa825b13dc1b1800502f213ac07383790bea08c40968d6a846308c44a88c8c82f3129c27b84eb09560de400296570a8e0d8c2228613033e05e491a81ff0c5e151c7108c811542357c003880b09e905e643084f502f2359227bc00501ce590425384eb1bf60d8c07384df09dd13c663887e51a9d13be1b88afd16c61f9459544ed8842184ca6991990c524a2400344ebaa360012274c8b90fde083226fc52f08e1129e05184a709be12acb22812c89bf339c255c0e70009129e0518ccc894b064c222861329a618a48cc88b918e2381c53b87ef2cf6001a250c5f70bf2307a220c00917350f3e1288c8c86c735dc0b3c0a306c632cc2fb816706f20ace33d96a882cf028c0b38363079e32cc30985f7293e0acc5928c2f084234b429794ad06e90ace65983d1084612843f282b30b4a2cec186c15907a256ac39d95c70ad60c2481242b3883e184c0ea85f70c5252c445c87ef247250340f3879d061a0c4c1598b3508821f2a250d49f189511fe2d3805c879f0d8c2fb812d1b0d001e030800703c90d8e0b38da101ce137423f400f806e003a0b3c0a3196600240b38add17960a0629786d284a717d426c42518bee2152081c095166d028e051810304a635dc6c3844f2a760f44184825108fd094e08182531aee00245e58add0a5e4eec5bf8611295e0c1c5d942538206028c6c3410384a6040c05183071b5d094e0818b4904a60d8ca9d8103094a12843dd842701ca0f3cae592cb06123174629899d00f630943ac82808943094c1b1953b00ba129408184a118b512961b1949f04a50f3e80f80d301a234ea129c1030146094c2528009079d12961b88123094a002456f44a58c1e00245eb81b50b4e40dc5ed820f122214bc9ff43638206028c6d742538206094c1b143cf9702111c2fc800509b22f7a1b1cb4917ba184462d83631a79094e08180a304a606d46d742538146040c6d782490246094c5f183738b4e1d6468d42538146040c6d78249024637242fb825285cb0f3cb6441038206028c1728373089e51d4a9d81b9094317e410b437396be0b94223837306f20e462fc84d886e70b943088d4f0a4a52ba172c2e5060e113ca3a87bb0722113ca3a953b03720f4439383090e5609443248373121a24443f78889160612842e480ed2395128630784a718f6169c2fb85310c490e4622792510bb656a2172d51b18e104ce28d8dd0820712ac0518009036604cc308810315aa00145c28b890bea14bc81b83910949040e22787bb020506ce0048bee826704cc9dd8c70826704cc9dd8b8682674eec31081b3026616d464685f712f65a941728c668367111c25081b30bee3232255c009000a17e45fc8ae917fe14bc22387592d19126629794ae891b40dc1bc448b8a6252ba10bc5a7042d11fe324848b00150e462da85a717110a8ea648bbe82f704b4603817b0b4e5a92051c0a31aee028c151839108fe1164a4696af01ce0cec014447f80122b721c8c0a3054612ac5a042a381460e4423f82a30e9e5742151c3790546312a23fc47f291a34bc2498c4a88ff00245e64391814612ac6d042a38b4e13a4a9040a381462d2415180a30722316c21981f10146116400280292a4e2f721c8c413091a299c1bc88690b4e2224a9042a381460a8c2fb8dc8854704b46e440a38722126405184eb05450cee27496a88547028ca4684390546184423f42a388b2169c0738028814759d415180a3067617d40048ae6867710e426f40a38676028a151c4392d5e0a8c26fc61109bd13ae22c83710052183ca4696af09c6195a274c8b724622642271c45909c511feb57847f0ba6104457a44e38b4e00a226fc5d30a4e104456d4391872259d424c439189320e44a46843908b2137407380290c1e169c23f80ed2d560e9c63344db882230ea1c8c4992776116400280290c1e002421c86eb0b4e1b6c23f8b7d07222e1226cd6a90943563c45b4499a77612645bb96af0259126624c951b087213641bc860f0942183c21c85a708fe323226cc4392c9a118443187ef094e12ae2fb812c894f35aca5c8c8c89334eec24c44a18bee10542504499893210e42538379191a169cb5b44a78c42593423088612462129ca0b8132894f59342308861246213da250c5a70ba5126620985f90872184424985d308c221849188499282e0de224cc0052c4d124e2fc843d244d) (ReplayFast.packedGroup 6 0x49459440cd828203dc00780cd02aa5ab409d40cd8bf2033469b414181ee183c0078c39186217d40a081710a9631020a0c00f18625ab461a40f781ca183c0a085f9295e05e40b380f70a962dda07bc1d30c0e0c043dd842728ee4b2c39180f701b241120bcc60f028252bc2fc800f02f23ab4b568b5c8283183c0a0816702e2595c2a58c8c82e315c430387bb084e51dc965872302f50506007817102825ab463784e9042905060a08afc81ef2d4c07b8b3a82f352bc2fc8b4716860364a5682d682e7082463b417198b20e3c62a41678602028a0aad6ad16550506b5780cc8277003c6a6824f1a6d04e686c920b0aee47ea09ace8b2d5104ce5b88b590276009a096d377245a0c9a092c4270f764b2a07cc5a701f104760078b48822f52ec01440f9874204e207bc11d2939035e31288b92472009c09940b788220cb2030cb2916b20d545a94047962e52c460f400f80c20c7c02380a3016e003c2508124816f022ca8d80b70bea17e4007831f008e028c60b40b7863e011c01585a7063e011c051800f01161374015860f025a18a2007c31f008e00ac2d3800e80c3546c045400f8116546c00785f90bee0184646400f8116546c18f80470056183c31488c310d622e43f78167088a46640b888b729a603e407b80b700c2022c0cf80d7088a0c7c045819f187659ec07381e503ce288c00740d789ea129205bc31f008e00ac2d3808b293e0184b2b831f008e00ac3078629117248e40b384452c5e022c211949f00c2067c05b94070e76035cb4f8b7681af2ccc57a892309d902de222919902e658bc5ac8141125a13b2030c31f008e00ac05b85a700c102de18f808b2a36391437586db09ba1d3c216804702ce11140ea8159005615c42fc8117016e0a7427a8411070e218442b821d137102de05b8c3280c30c7c045951b1c8a13740238167088a00ac3078571033e534c314919901ee22dc45c88c302e648d43f7886b026a13d4631820f2d3a035c03041358116546c26e81351865051607a95a4828311148cc962f02e62bea09ac31f008e00ac0b384450bf246640b98d46824b0c7c023802b042e059a08bcc63016e31ca030c1ff03fa018409281410fe611ac52c817314fd039e91a81d503fe084400340a59aa630d40aa8b2a808f0bfc02340578c2618a445c81d508421c4c27640478116015c0238793085a0294073837310d9031e391872b28a1029618983c70269011e9dd80a5008e031c02e83010441031e2d380c6808f4eec0458159018e16940528145008e184c0bc83d12b261cec08b8613191a52bc2978e20822f045cad58c8082f3381c2788dfa808f05140458159018e16940528047199a0f44ac9873b19ce56ac60c41458116031c0528d4f07a2169404581592b261cec6b58c3b249624146af92252b6d031e9dd80c7014a011c0a283012d5e184c31488b90fde0a8a0a2cb1715e22c2c3f28b10818f4eec05280470602064c0a28613018e05e408b94b118dd05e6309862911721fbc61a8155ab6e35320a2cca30346304a09ac12f05d5031e63b94b11aa502969dd80570116051409a815509c60b0c21d86130b4a593423085b110c2218c91a923903fe03ac0528b0715ea513c58040a58fde03942a096af2ce62d940528b77054a031c2ef826e826b0554b26893902690516b2681452d5e4c5c0238295161105160bc8611028905e61b583ce828b015c16f8083008e139c080c2cf22fe329202bc08b00ae039c9dd81450b4a022c08083c707a20e640aa861302b207240b1817903b908862778b5c83bb022c0ac81c902c6064c6e985250c7105e6b26840682ab011c2a98cda828b015c045810107a218841b4405780ae022c08083d1078e0e64023847f0052183c0a293bb02aa05e40c98629116e48d45ce8fbc82f3183cb26843b080e088429f817318d905562508629118621ac6cc8ca32cda2c3a0a2c3a500ba184431488b7118648d4435846319fe2e7464a410181160404924412f8626060c07981448203022c18081010b7a0bc2080c3010116137408040f383ba03ca080c08b02aa0c4c22885a5008e18843e08fb5222e05642de85c9025e071c308946d224e058c89a84b52cfa18a445b92350202097c135910522ae092c96e86cc825f155c1734101992e18bc684404788aa022c0bc831302fe0a9c1e381832422092ca599247296e178c0808145038e04bc19b804726aa0d620bcc17908aa022ca5982f1869e00a216fc52f01da52c46af42a385e22d720bdc64906ad05e604583d105be022ca9d845506e651d2045c08b063e0bec018408b82f2169c02b93bb011505e60bd93bb02f1083e631820f1a8505e600483430c2218a400488b7117248c43f7837b285a00140bc82a317110dee5cb8b7b29922e3a1b9c33903710d0e2fc85f517090b9e812855906b109e61a188b884eb5a3c13c86f10c761b5a045c009000a022c5c441ed897647f20bdc17b0c1e076418f803104ea3bc49dd800906724ee417480e505ce07b213ac17b0c1e0c7c018800905f61cac17493bb01ca07b413a9010867315c41a742e989362ba2128d0d70af647d2118c0710155083e20e85f903c905ee18f80310602056e002802880630024018802b06c6028c0ad83c30626112c1078231261e22dc0bd416f82de5aa2118c373173d083e1e1844b2bc107d60fa8ae882df))))) (q (q (q (ReplayFast.packedGroup 6 0x24d407f8b7080c304742d3834d00c22dc202bc607005a109ca4f80e5008e027c02b86130f761ea4a3b8745019e1b2406280d129720294a5840c5808e027c016949f0c0e1eeca3b8057084e1ea43a280cf0d9203945b684e500c20364052c809209648c43bd952c813f00b4023949f16060c0464085f509be312a044c2ff1859015e02b8089008e184c5b384d7295d015e0238089013e184c2fc819f014a17e42d88056814b16c43e89264813f03dc02386130112122c20e85f9005a003c0528b4d164616c436283b5013e18a409888bb0fa61e3c3a986130c5222dc91a8449297e13646b68b5900ba058c1e585bd0b3e0ad40e640a5808e184c044848b0bf200b4013800f084e1eec30387a90e7616c403080c50c522c7c0b888ba811300b4a4f8c7b011217dc3cc80470c2600b4a4f8027001e033445c923924f60292066c62b0a622c0a044c02d293e009c0448aff18f217d4066408981ee003c016949f01ae31845838089185a14c4316821f117a20e409d40d7805a527c00780d70a62036c61280f918b2024406a84e681b7035c2988607005a109c3dd87a90e76527c02385b10c5a0c0445b88bb246a1f4cab380db1845035e016800f293e2be4579821f084e1eeca2f4047805a0c2406b8101082e00b4a4f80270942011c076874124f62404482884d244a52e458483b5043e0cc41f782c1162103b606b802719cd011e00780470b9200d406b8101005a527c0138c1f15e208646058c11076a087c1e591890e5603b487340d7805a0c24016949f004e45bc07287bb01ae181c213800f28b240c410f8c0b1612093c64c4047804e335402380f7861200b2023c5b1001e009c016949f025a03dc2508611008e49ec0bd890481ef00b4a4f8027001e109c3dd87a701ca45bc1869031043e302c07b8b0882f700b4a4f802709422224308830d0c5504b66078cbb025a2c320b8c7d301b504b629880f78c2252ba06fc24f1abd036e1da9636819b30541808c472cf211c2052cc6115f2315c4c78c0f0a620292062cb0d00c22d1a04fc61304f218a202bc44900ad018630985f501b2209a016c0611a9e0184016800f019a037c30980c50bea036c06a852f09be18ac45c883f1096169c04f802881bf018407b40cd805a018400780cd0bea036c06a852f0c5a22e441f884b01be137c096809f8da21cec04f8dae825b033406d80df0a5e18b445b9231285a00a206fc02700c2033406d802d01aa14bc24b944d19a1036e0308b5e819b00b4007802700c25134066409f813e361c17f8d0a819b59046658dad1c02184c1a840c580c237ea052c61308e20dfa030c0df019a184c05285f5018a018406d40c5814a031206fc0a51abd036e315852f165d033606680a5801e05c406d8245014a2d240a888632472513c5bb40a581b6184c0b885f506420914007812d082202940a888610b4a00b49f9926b071a1bfc112849f02a61b44432833f0e8a02d406f80e2825b09145a440db801e009c016832102e2036c2fa812d01aa14bcae7886310d22244444862b0baa1484242941081b717d406d8b0c82f3061c9264173874e36a205bc33107d202da0b8c321005a009c0b88cdb08761b4439d894b1c4105c6a26802c82cf0db40b340a5882210ec0524167886e5aca0aad5bb1d61051eb568b468283087c09dc3b504e501461e68050826b5ab401441338bea137a080c02701ad00b608085250c2231c42fc862b11721fbc0164101804e003c099810108760dac5b68b2f27e654d2080c5f90c222c4c08096730fde22e4239862a82672c0c0768c81071e30ea096c02716250496a0b8e0281ff086400640f98b62315a074c0e906c503de0138ccc81d35ab462640d7801e32fa066c027194d03160078d3c814b184c4cb40618876123a021c00f1b5d0106207861103d500b61068dfa804f009c016949f2a7603945b981b907e100b601380290c3e060499e830b005a0104021852f08ea03b42498d5e8087595c3a98611001e18ac0db88b90fde48e40528061295e52040b94041804e00a4185802d2cae003c074861f03024cf43a98611296610d45bb87b5121a48e4154879c805b009c014861f03024cf42de85410b3607643c986070b220104aa18147033201e4062802c8083187c0c0933d03b216f42a0859b0c0e1e4c2c886b70ed6198c28a80c52969009e0668041004e525c0f883f52a6e0fcc0a9949f289a188407b87c101ae010c013944d293e010406680f701ae18843e085710c92169c3ac921f242e172429d40f7a93e003c69d8d370bea0cea066c027293e513431080410f82525c0f883f52a6e0fcc0a9800f00c2035c066804382fe010c2e4817c81af14bc23a85a70eb20ec44788e20819b003c030860f019a59042d380d6819b082409683a30bea379a030c1851b5e08241d185f51b85010601381f107ea54dc1f98153292e527ca26811d019a010c0b1817f008210f4030830f07361d8a021c04304010336013944d023a527ca4b81530b4a1724066817f296e4cc40e38399062a2dda066d6550266010421e80f900c101065ae80412a562d3a013c027019a2cbc2978d5e819b183c0668635019a17e409a8b6c819b009c0768b02804f183c07b81410bf203340b38419004e093c31588b7117248c43f7937703ca351409880ff0f76152c6b240278c1e169c2a580271666) (ReplayFast.packedGroup 6 0x1560028ce4805b0014ada8d9e804f546c0168301004e027c302802d0ae2037406f944d1b6603a430a843d01e603ec22a8949016e1d640a7943703de2434998804f2472043c07685c700aa15ac13a873b1a72514c6da410f8b96266a07dcca106aa32f2079ccc327e205ccb0e40e98eb2522421d81551a81037e0138dae81bb0bec01640b78c3a03ea04bc5cb012d009e05b83392d5a027c9f88026813f027c06d40b7860200b2040c3b1043e02da033c41b0bf61b8caf583ef010100b6033802d291e35dc066c02d090e0334016948f00ce051465f40cd805a523c0338b48819700145b08b6f05962cc2016c00500ce00b4030809d167d00b6a4f8067005a032c06693bb000a369caaa8db1082a0d0206dc0051b8d033603380cd291a022a066c005289a3732065c005248e176c9288dc6805b527c033802d000a032c0028b4b028a3302065c0cb013b001404e40cba91a2de2016d3bb000a36c40028415169600b4660406780ce121c04f40b1a7d608141f99572814b0e841b740a3800a37aa04fd6ad293e003a045c0051c5901a60028b7480cf5ab4a4f8027999a009c3a0841b00d217ec6fd402b800a00aa021c00501ea367a020c0051bdd00b630b894c804f5ab4a4f802680570d9c6a44027a89a381a007c0051c09002619188ed11de48c442594450f6900160028027001d0016052800500560024013802d0082247c0138009008501065eb8493176900b6002802b0012047448f8b42800b001462d8009814a00b400485a702b500b600485a701450026052802b0c22001401380090bf218a445c88c30fde21aca2e8041005a05ea020c5f90c2218a445c87ef28ba230c4358adb02922b8a004c02b000a002404f80411705009e17d8026800b0024002402d887a4c040168460800b019c0158005024610f404596ad09b217d45ed406780ce0296180802680cf032c0158bed042a22e441f80050246022c5eb802701620fac1f082fb177203540528067174d029617f8026810f0e24043402d881e2ed2015c02705f600b2013c009004e00ac5e680a386f200b2015c027014a00ac096817f15b900ae2b880a5025a009c01580a3036a036a052c02b01465ab46c380278012009a018c3b7046d009e01580a30062029406e812d004d0296574844700620292013c0310056028c01380cd01bb2e1c1278bf8819b03740168379088e0e4463840278056028c01880cd2d5a009a06ec02b014600b4b568378819b2fbc22380a581ba00b2018c02b014a00c40918447293e094c5fc40a58c2200ac051817d036602945fc85f502c1032e0be8ae8806354ec124402786f2009c574402b806200ac0658cb906c6037c0668b9081bf00c401580cb19720d8c0b8802c819700ac01880cb005a00245c840cb805600c41b183792d5a397c657403181be00c4065802b01d203cc0048b7a81e700245cb824f172503a60048ad681bf00b41bc80cb0056085c2fc84a11cbe59d40748c0e81bb05d41bc40cd8bee184408740cb8056032c2238009019a094c5cb40cb805600b41bc949f0196591410b40cb86f2111cb3a80cb04a632f2065c2170bea5ab4665402b81ba03cc06f812f01e600c406e802b06f2066402e402b805603cc0979567103a244430984450f6e1c0407a93e70d3e205c09981d50ebe04ec2fb962f063615cc42c80cb170904ee06e802b01e604bcab39235116e04ec493816e827703740158c8c825f03cc01880dd028d03ce01580dd005a0de40798363025e17dc1ae412f88920e4462840f381e604ba065d2390fde1084a86924b29ca1c4c065412f805a0de406e813b025e0d8a09dc02b2d5e060a015c0dd0056053406fc3631b4204ec5e6402b81ba037c01583790246064c0ccd567246a22dc40b9239021600b406e819912be559c91a88b7005a205c91c819908de03d470b85bb094506665ee94811805064e016814796ee2d2409d8ae881bf03740a284452caa136206ec147032603741bc81a281bb037c72f802d01b9037e22485710722037a0c9c147032606640d1c1a30f76001424441a3800a00a20ccc147088a05140ba4193828e0de40a28379088a05d20a3c147029a064c0028122832711240048253179505361b1802d293e0de40a696ad050236120a6d6ad166d051e0a3813301e605340a2814681e7559c40e891101e5051e2228147032600145b941938012094c5734147805a527c1bc9675030617d40a38b5c830711140c1802c8197032c33c840c830b1a7c234418389b20de20bfc00906c62f2c1278b7e82eb5abc26c40f3891a00b206bc429078e03cc06b831302ea060c116417da54200b2002c00506e200b20bdc02d177252c45c14171869a0de209dc2c712bd04be1a68b40825b0c1c016411d81162b7a080c06f032903fe9b5886081f3103c1d688fc81ef103c98640efa68a1e92076d2a725ae01e410040e9ad5a304a06fc0e91889037604f82b281b72f3c1a68bd281af0f1c09740cd800a1102062c7b90561011e2f280468033169400c40a585d2007a04fc009068501861b18d7880630c7c018402b863e00aa004c19f0011015e30480dc808f177c077402d805a011ca4f800f165e34f406f8c3a801b100c006404780ae027c2fc80470c26003c03094b9295e06142978813248a3882030c047013e015c0078061014a1f945bb40a5968e)) (q (ReplayFast.packedGroup 6 0x1de174830702fa07b406e80770602083a0bec0a303fe036c20e81df0306109c187839f026e085c0f04077884e0af41468077043205f4187839f026e10642fe96a7042f203442695830665083e10082590496093c12982b1053a035420b94512552522c187839f0db61cec098944a83db537c05141dd811a02620cec09d038208520a0c1dd041e07b410b8fdc81031954b7740678b8a191a01ac00500ae00d410a82bb02fd00d60338057000a003c15d817b043e105c15680e501aa050401a82b910720fac195406780ae001400782bb02f6087c20b806705460674420883f109a218c0404141907e218c420884d00ae001400782bb02f6087c20b9449108220dc02b8005001e0aec15680e501aa00d602b817b043e0ab40a0874103260a8c2e48607006a40a415387212061067602b8005001e0aec0bd821f082e0ab407280d5033a0ae436d83eb0aaa218c433884b0fda4bf43a681930c0e172401a82a720510aee2fe8760854f1cec3c087a50e4e40aa0c1c183051a03640be418381aa03440c1426f855a09bc5b280d118f10a96162844d00a648ea137c49516c909a621e844702b5098ea46805684b7096c13c425d8736103c1938ec321ee444c43082dd26d503de40580f684b7569c137424582f6034c0ba4235878a20ba119c2332366096c8ca423384d2098c8b64217841e12e47f6420f83ba07b426784b71fbd07b626984d103d907761ff965109aa12fc8fb41bd8bba41420dac42905d906b61ad831307b906962ba857721b906868d7825d0289065e85c8faf0342427a0c6c409031a06840d690b4831b3eac0d28f96831707eca43418982b211720b7c921003d0036649800c825710dc1cb410d887a06f2084c3b70c2a1d642d7846481bb00240b840bf86020582016c137250200b205ec94529a24c6a030c16705760774153808d013a018409b83b3013342547d1801d17e1021e25480d1189101d6062948b084a182c3dd87a90ac6021c94886ef009a1e4c0eb927d032e4c741ed855b06ee070c391850d00e9021e212860b0f764a4437787a90f26075c1e5927d291604ac0cb8467081501de03b8301057501de10c8077041e00241228443057901de10c82bd00120914950816f05ae08d2004c2330011012e14a808b060e51fc0ff40098316048c01381550012028c091818b126e4eec06d400986020c1c0c58123004e012c0da93f9089e08142ed9283017a042403b8a510132183409880090582088415980870411002605f8061054e0a9420b85af0eb20edc3a08008817f055404580db010f1d04018404b884a113c09181d701ba57b42f385db25064fec025810d017e021c20540dd831a0622016c30f026e5752002c00f000a0b3c1d3809d0579001600782e7000a05bc1d8809d042d0016007839905d20374002802d05d60ec4178830504410bc621e841301a24c04430886324621fbca0b81e1005204c422e42eb876205fa174c09d00d10b9e1de800e800b0014b06401f800a007a16fc005065d07ce00281f285af00144bb4021800a0082078c00501e10b3e00295548597001441642c7800a55da161c0052ad10b060028bc0857b00145ab42bb800a2cfa159c0051a650ac60028cb6854f00145e842a5800a368a151c00519210a560028e1e851b00145b74281800a360213cc00518d509ce0028da684df00146f2426b800a377a133c0051ba909860028e0884bf001466b4259800a3072129c00519bd093e0028cc8849700146604249800a333a122c005162908de0028a82845b0014705422b800a37fa112c0051bed08860028d3e843b00146e04219800a2d2a10bc00517c108560028db0841f0014598420d800a3522104c0051add08060028ca883ff00146b441f1800a358a0f7c0051aa107ae0028bae83cf001469041e5800a33f20eec00519e9071e0028cee836f001464e41b3800a34120d3c0051a19068e0028d228333001463a4193800a31f20c1c005190905fe0028c5e82fb0014582417b800a30aa0bac0051a3105ce0028d1282e30014645416f800a2bb20b3c005189d05860028d9e82b700146c44155800a30020a9c0051c35053e0028e0e829b00145b44149800a364209dc0051ab504ce22486190622243440b952d03fa1d4c115412f825e04cc09d825d21a215dc8e0414784ce09848b94145a372468c12c91d2827746a42bb90cc8267473c12e91aa825f45f4325917a825b04bc57f812d160104be640852d18f504b62968b02823b1814928805681d3187496294c7034d032e2728b6c816f02dc61080d5184d02de06880d319d901fe1a38589001501d600c811c80af01fc016c02d004e048c3689497057a5042016c075289a4a84013812302a60c2ca4b941100ae032401684e1090100b61cc85c30392061c1eb80b705fe00140168b7901962cfa054c0051aa2382c6ff947f1b1101d60138123025e02a430485410b7a011403a40a9825e02a4074812d222d04be01381230b7a054c0e8412da89a1f0208ec00507a6344a00cc3ed0032047414684c723c904762699676821f00146a896131b6103ee00282ba81e7001468e40ed800a5802074c0052c1a36c41da8d0c81bf001470a40dd800a2d2c1d88b60805b015430c846300aa218491a802c80ff1814013807f024502de0028db11c1637fc6678dd50bf60d2204fc40f02cd) (q (ReplayFast.packedGroup 6 0x2e407280f707f502e6a0c80de802f18142a085b901d2005c1f9922b2ae5029e395828a808f041c06b810f008e03c4053801f0172186c2a085b92a72202407e410781ae043c023810716d617ec07880a7003e02e430d85410b7204cca9c8c7b11f649ec9dd8b44820f035c08780470f7e041c0a480f1014e007c05c861b0b7204cc4288c7a8293357417c8d92820f1864ada881d12221efca16805d0c3616e44288c7b0266385a07ec7bd10da214463d85fd2196506469c40b988da0174a0c80b8814f1124a4f85c728f20f2c63d85fd01fa0174a0b890d12221fbc40e8d6d02c6072c09881592d4e029a07ec5c70c361504a7c81332a7204c40f18b6a81e30d8403d40d7821e035c6ed875b29be4e9ca96801f005224442e3861b0a8220746b681630072166c18186b726f20a9206bc10f008e04ac47d886101ae03c4ae78d4b283257dc6fc40f18256218440480f1165a2d145ad8d99163a08d4098815f0e1a31ea078c61901ea4f9c3a98759005200e40c3801f044637d206bc10f008e04ac43080d71b062ce40788d2b02a2366463d8d7319e2057c11a40d7821e011c095886110120004228814902a6041c6d58d4b01fa4ee40ed8d0901ae007c0599562820f00046cc95a7020e31ec07e81d7277233aa0a9c2fb16590526087812b10c20524ae78b5a8293043c023812b10c2573c6a5810f025620240e08c7b03ae000408e801f10c2573c15082f71a1210bc1da8283036104ae30c8449246a48c46b687b5285a04460b18753007200a2087c0470c3204ec0f9814d021e0894207894d05f60522087c14d03e6186472f81530bf649ec47d92352b6a0be40a44047808e205c486810e808f037c3f794c918f648e4a278047246a218406282ad02a618240eb8449277636ecae78df9084a4bac9c8949f2aea04c400f80c1076e206470c861b0a820bba023c0472472513c70b40478fde532463d80df08661e4c6b681630c12075ca26801f0e321e2c0918ddb0c36150401c87670be21ee4023410f9ada058c224952d282e1d4c06f80391c25041e6b98cfb05ee34e2073c14f246211642e794370ea61d643ad80291bb6186c2a085b9007254e40c88cd2817311b46ac4037882a10f422f88612462490430c92352a9e101c43192390fde568c2ff94e5249649c4a8686790e7a00dc19e80e702d2059405c87570d9e1012082c2fb1b2503fe0c6801e81f303e41dc83b3042903e60d383af03c903de1378c3681e305746c740ed81ca09bc80f40ddadb21242053d5a31b7501ee6ee836480ef01a404e802b00ee1d0406d407780f601a401587990f82029c04e80770f820b7c8b2861f03021a1499e40a7800a01a404e80a680f701a4030807702e20b7ca9d8155017600aa03bc069013a01dc12c827902fe03b417e93e7033203d405f407780aa028c034802b013a509493280da809b1ee4449402d8f7e025a015c02d02aa022c03480dd00560c1c034808b01ba027401592a1009a01d603a8215082605fa03ac40f08320662026c0dd00d2022c01592a1009a01dc115404d80d20374045809d00564a84026807504e608540bf95a7101604aa03ac06901160374015809d2542013417d807b00ea05c203dc26704b60a043f7886301f101d61ba87ef10c604ac007404d81e207940d9817502f6069c07b8374805703cc04e804d005603c41eb809e80b7087401a822080570274026817d01ca1eec2138301017e1e9c803805b0056402202dc07b28e6016c07d404d80ae01340e187bb0602398403a801b049a06ba015c23b005609ca076c75b04f1010e021805481bb022c06e80690612026206ec30904c5027e072817d201502660078077887a001414a896302e10106b0e8028805b01a4045807703da0104016860b01ba0cd439d809f013103760078061075e02740cf83d90416416a030c09d01b500b6020808b00ee027403080db005a037413c820d01a2041206ec171005a0c9c43187ef075e0abcad381f0805b027413381ef03320854187841701a204dc016810f05fe056c21f80dc80c3067c04e806104ce066410a839f026e0c141ea81dd034d018604e80db033e02741d7830505f60f54ad88061047203b438a825d014503b63038e6a813f182c19a948b24fa0b7c2ad80168133092412782c729160274098824b020e497c4414041811601dc0f680990df203b44d2804103a6027412540418df203b44d280eb063e1ceca4580410262092404f824e81db067c04e83d9013a03ac18282fb00c2036c16f80550c3e080c05180f328c20e7204cc08b00ee07b40cf8183013a0b2c1ec8099033e0b2c04e83d91d8604440478fa301660bfc13e90f702ce07bc110820d05660b0c076845b05b603fa0b3c09d02ce099c0cc821502b610fc187841d026e03720b3c19f059602741ec8ec301b60b0c0b3827901a2089a0b3c265055e059a088c193044a07cc13582af0275026604c8fa3022203948054099813a03ac04181ff0132580c098964b09e613f419282de83ff12b407582570d960a2413e910f21c243dc33b881522261c5c072964a8307526c39d818303a703ac04e8041800a522c0cf83d903a600a402086490ab616bc8e841d3831e055a0c1c2010492093c1638411291602740988383049505f624a818303e101de03b87bb011501de03b808a81bb074c068829d1021) (ReplayFast.packedGroup 6 0x9429c82e907bd009629c806904ae1b2c182804b033603940be82e9004a1e64015800506be02a400f9015013e1c5c391829304f6406480b8f8520121a64338808500cf019c12040a98a720c14025819b05d200943cc802b000a01a41e6809e804b0c1429c806900960bfc01280a88337012c182853900d20ba400780c705fe0096012808b116a0a52012c1f10442082415985fb004906561de8036831f0b9c1ef826c827304e412885790aea434a0bfc1731f49046608c817f211a0524844417f822205448424119a116421c0a6908e81d303a408c801702a604cc83f92af2105046684081770282423c957908681d345d41c08651254a03a48478157210d03a60a9813321110336005895b0efe1df48a24027804e048a060c0c10a2902fe89c8177223502e605c8fa51f5a04ec7d340b98172447c0a0912c8173055c0bb911880cf20a4467817e80cb3e8c88681a9215d013629c804c80ab008c183830100aa2cbc5b68b3d0552107c14e8065108608fa032c069031e0afc11e8b0280ab008c5bb804b004601a43df830928c61c743918b2100aa02cc032801e80ab01a402a864680cb03c40498ff880ab171c034404b804601a429c87bf00cd00fe7cf811520ad00be0598fa30122023c0f54023804600bc02580be804700bc18380230f32109c3dd80b90c0e00ac00f87a90e7600fc0b8402f860e019401184950f7e0c1c0a140238046527c00f4023804602fc184802f01ea0154066808d01e5033608c80c92d79015605f95d90fd100be02a802380120c1c18083090f7e4bac0cd931d003e008c0ce80e880471efc0cd801f060e4bac927802306020024ad0860506120334046808f193600bc0918195072906760468fb4833718140d540cd833a4baa032c065003e06bc183830106120a5468b8d5f011a03340728c81083a03440cd8cdb2a7a38bc7c240cd9a2e0024975810b19b603d40d14065852a0194180810b19b60c1c0d787bf019a039407a8c811abe03447ff40cd8c0a03340d241af860236520d5c027034b502409141a3833e02340ced31d1f11066e07a81190d6a1fa42e78e7883271c9c7d6404d8b7e01320c7c41d28e106360f38ea1036d037606b807f005a028603f81bf01ae07143df80a10c86178c0c6827e8143180406b407f81ae06fc050818f01ba02840c78049015e01cc0dd81c50052064c03f418f8142035c0e281bf0c0209fc2f181bd0a82190c8d28725032102860cd81c501ae14e40de80970f7202840dd81bf09c2063c014807f0c9218041e3838504ed066e0df81c501ae14e40de86b308ed06460c8912d228a04dc88f41938102124206ec04901b906460c8815102e644620c8d12b027644720c7c61b204e13840de859a831b012430082f28317186c0de838b020d035e1cc80d7078e0f2c02b8075031652ec014961d001d062e06b83c701b6035c1e5800f01ae0f1c1e5805702e203cc0c5843d00d2155443187ef2b4e094a0c5c069087615540c0c8630fde06020c1cd9910c61fbc0b88181ab4e0a5206bc06901ae527c03b417f895a1b1a00bc4cb002d05de266801682e7132400b40918122005a0b4c52d002d059e263801682cb131400b415f89a2005a0aec5ad002d056e2d5801682af130400b4153897e005a0a8c4bd002d053e25d8016829b12e400b4149896e005a0a0c4b5002d04ee2598016826f12c400b4135895e005a099c4d5002d04a626980168223133c00b40f18d8a005a076c0f101d901560048054821f569c0ce41078b82062a035c6a900d5033616c80cc800f1084003406b80d61ce41214105a34a1ab400c40ff8d0e0f9207ec4c3002d03de7d69139022a4192078c1a521b615ec90d407f80fe1a4a076d0d523fa15e490140e9993603d4679408f811e005a043c087092a34b2073c3bd0251038e0e8819b003d01860e480fe803300642868016807f039c0308419026e077c0be81e11026241c406884d01ca00fc93280e30411039e073806103be05f407283b72015039e0ef80e502fa018409b83c9038e05d40f481a301c71eec80f40df8eb22dca06bc09d07ad024e0498016818b142c0a08016814b09d400b40478b6e005e00b8df5008e0c1c6ab4047814a0ab402380ec81731e6421392cb005502963df80de808f011c1808d8f014a0314004830719aa383470b8b6702ee355a052c017044a02fc00b82250012097c0a7814d03e603d4184830702e604ec10f80d5082e0a7415c92551079011e6fa801796ce011c00b8d57116a3832023c0471c2d005e0238e17002e02949dd8c7a802f005c6db40a5882a10f4230843d01be116443088632462505c188802880f70f141144017887a037c22c8017023a31ec9388b6708b2037c00b811d18f6011c21e807b19b24fc46ed839b12c6384203dc04716ce103c30c894d0209005e207801700f6335420780b901bd01ee5b38b9505f618644a68bc8802f103c023843d01be005c5fb888310c201ec63d81ab0556364c0528dda80f710f4441886105a20df4073401788b204d400080df0c3a076421e86010a8217c403d85b9085e54bc1a5801702ad02e621e888310c248c41d784590c3211f4a968111080d01ee9388c7a808f01ec66a80471c1901ee06f80b924fa063c10d8ddb00f61d6c0059419031e49f430e81d90c061e4c10580e327d603042c940b981be)))) (q (q (ReplayFast.packedGroup 6 0x411a056c09900ce02b2058c0fd016102d60d580b5035605247e981351fb905c605582d3020900ae015817082ff1c9c394804a829306ac0a7816723b104de82e906302e6419207ec0fd022205fa07ec137029203f48ed4137a3c204dc8fb417f816205440b991d682f71c9c0254179813215320b8d11d225604d489b40b18162477c8ec814d23c902c605891f50276481a058c13502ca47f2002c0b1000905b647b800482d706b4002402d805a0012026c04d0009058613f800482bf0aac002412b825600120aac2770009018e0318004828f0bd4002414587820012093c1bd000904761458004812f025c0024117823a001208ac345000900e601c8004806700cc002405f80be0012083c58b0009040691d800481f75b6c00240f7a98a0012077d51700090386962800481bb4d8c00240d7a7e20012067d3eb000902ae9948004814b081c002409fa5e2001204ed3110009026630d8004810b18cc00240778c62001203ac5b9000901ae2e3800480d3171400240678c020012032c7b90009016e30e800480af1efc002404b8c8e0012022c6450009010e3218004808318f4002403f8c6e0012017c605000900ae0159129026e446a015c14901fa4462011d129022244b200ec14902a244e200dc759035d003ea0c8004801b1424052400580d2008c00d800d052600340078005003a00ac82d401d801e003417f8042801b006c04c8609001a003c04e8155000a0f7c017801d007e15042dd8045063a57cc870905b01f60bec021403f801e001400681550132182400d809d07be00bc00e82490496103c020401d803a00fc0678028807f15c42a085bb008a02acaf9823100e601bc82d90f7221242bc07a816b00d5006e006800f013a0554002801b07be00bc7d18025011a442c0f281a7036e0454207843b299a063443085bb246a07e4032401b8036003c015c2ff0215006e00d800d013a05540028085011e009436580f705fe0584015803f022a442c89e827b0a0d00fe12b905b20c241a41ec827b050e00fc34c835f20b219dc033402b8e2a41b40078042803700147d18f8904f60bfc7d0816105c23ec438a8fb4801f003c0158799001a02741ec800504d9003604e805700ee015c02d8075013e069c006805700ed003610a823700ae05c40078249001a08b430383350e76012c00782490892006c078826102b605fa03ac05700ea05c4002843d0302116a04fc0d700ae001404f40cf820205b485740a9811e547203fcb2f16da53241f340358342051c0a2401b806a1cac00d403580364d8c29d401b8036507c02a807f01520ba436880348153006c03f85410b7a181c077401b8b7a061c00d859f015203143b3807f0a82503c2ed85650d0e05e436640b582be052407e8fce8153061c0c580a700360154002910b221a0524884401b830e006c15a80a7879a037200dc187267e006c1c983cb08ae07ec08381c902f60c5c3e0401b8002061c3b38595254a006c00887270032029c0e4849101c2153a053c0a701523d4c0998e4a8153057c0888e52814f066c727407f8152186c053807e815301a403f85bd004600143958727015244348878111221502a61e680d680ff061c05a83cb079a01fc2de81c90ac602a205ac1870b7a045c99f859f281e1d943b385db0bca049c05a81b1019e0fdc36c93ef039d045e0c3831907261d943b385bd022e503c2ed81b1024f16f43b28189260a049c0c841b1819e4a4208bc1870b7a0ad40e740d99876248402a8b2a81a312546af80d11901028e58c80d915e500868e180a3237d003e02a800f0042549c08b4021801e0ba40d8800500d210f40b8896305d252ec01041b180ae05520d7c615087a48bca1b41a1834246120d6c6010b8a15642a485572cb100be01780688163181430e80b0808f011c0fa41ab8356477c7e8815323ad06ae0d58017028247d20d5cfdb026e3f920d4cfa5029e44620d2c3e50a9e068e32880e100364a920cec1ad07bd066e7a781291eb906660cc8fcd239a053c09491c326b647520cccfcd237e059c8e6417d877a05f20c9c4910d22020414f418fa41e059c7fa418382ca05dc7f4417f8eb2505c9ce878882fb036cb0e417b8e4e00620bac10f1fde3f5c0b98ff4821f043c8f3813323dd043e0bb8017243103e639380c481e705340c940e18ca6145206dc41309b502fe05f8fa8818f3eac0a88fa6817b3eb40bf8faa8153449c8a780171f69028e0a08fcc81174424883813b221d00d6045803501b5012e17480db052a012c054801f00d2043c3f78863001e0c9c051805b879a001402d40a98bfa57ec007405b860a027a025c04b000a01a402d822b030605d202dc00f02e2034c0704035801e541c0b84025809614e41748025006a031c02b82e9031e007a01ac539052a14e401280a9006a016c0b882e900d20e6403a954c80b70ba403481a7033203e417d80f2806b14e414a853900d200d40698170806b02a429c82e9004a01a405e80f900b605d401a81c681f307bc01a822a80b714e41748025015201a405e805b075a027a05ec539004a02f417d817101e7003c174806904d203cc43187ef021e0a52079c55501b502f60ba81a702f610f410940a98a720ba40128069003e03e4054809f05f61c8c888817d2016301416482cd017a03ca0bec01f00d209140468fa309e6441c28f82948153) (ReplayFast.packedGroup 6 0x17400e8018804701740138d1700aa008c685402b812203c47f640239852569cad6943a801701745b9800b00331d640d681488017008c02e8b7316421d4c00692b701020f9403487690d7200647dd86e702a215dc0a9800a80470174006801da56e020432483e500a20f3412a81cc803308cc0224003800601ac0cd805d0096006407c80290142029c0dd82990c9200aa00cc06b02e1000e02a806b0006006400e805d11d61ab48d292d7060a0a6c0e68159261500760358023003900ae0768139029a04440d0402380d605ea00cc00300ba01ac08280b1052e02d2001c06b00ba000c082802b0007006402e806b0052014c95b802302fe03140248491015e000c348806f00e2571c01a812f06522d240b48dbc804701ac011815b00c64bd404c4063818a03f402494850232044c590405380d601749f2935b0199006602e806b024e014c00c806302c100ae035802a80c751ec039802a803302d400c81cf00fa23a2029c06b00c6158c029907d2389018e0e8804911b9008e035806302fe0076011801d034d008e011912a80c70174013818080bb037439580aa809b381c3718b2a806f00cc02b806500c614a46388037199a016c026811d003d0136019805700ca018c6388037199a37ec0698e072b6e1f9435e88131a9e24344008835120e492c39d82fb060a361c6858447077e0234092940b020203ac0989543109e09c46e94033809a017405c8529006637ec66d806701dd02e602a8b5e80670174026816900aa00cc666405d8172017400f40b9809a02e405f80f719b502fe04b8168817303dc589405d80ba14a422c8921020e00a202ec04d00c63064096803380b600ca026c0630172015402e812d134e3204638804d045e3232026c00f009a036c00d8c8880bb02e4031805d001e03440a1405d80aa02e401bc0bf154237ec710805d006e0ef400f40bf889202fcadf8e06817f17f4224861903aa1084adb848303ee1af440488130dba145c370890d0422241c44587b70f6a492c398818480bb37ec71080c3052217fc1d4898d0ea61d646ca8de11b7a127402e40b980aa018c05bcb5f160624ec5b683a916aa02dc5bb80370fca4fcc1dd8b2f00f62c8205bcb0316be104c0078fc10195028e5af8b77082a0ef4a66812b10c1018e29480ab00c5024e6668cdb19ce10f420a85fb077a117c431923924f60b8c65f873b028d018e02a81230a52018c00f80931bf62d7c0b4846d199a016c04e4093824614a40319527003d021667396ad00b237240a28dec80c7018c01340698a861cd40aa404590623ee201ec04908f500ee1f18b7280173e747fb93991f950006035807500d200ec000800b01be023c048875917590006000806b00d202cc03a9371264202e201dc06900ea01ac0598001007a3e9403b803a807b01ac03480b300023e9401e8fad02ca011405f403d80d601a4059803d1f5201160208fb4807b019c2948727008900ee7d480e302ca1ab47d64001802a015c034800100ea06e404285590a9201ac00f804f0076024c0478186807701ac03480b31c7a15242ac8015010a01a4000804f007601a400a80a316da01ac0598721002200f428e8f84814715242ac8015010a01a4000804f00d60104059803d01e6028a027c06703ae4dcc09f85f1009e3a8a051c07500d238f47d3874b235a00ee027803a807b01ac03480b3002a01047d4403b8a92019c9f185f0802b01542ac85490aae01ac03480b300ea019c014801500ee00ec00f92b7007a0f7c1ee819d277606d41fc80e5025206340c480111f3e3e1415b80d101b100f6035801f02d614aa01dc0770a92155c033816d0f521a341fc80132942063200ac01500ea15642ab806b00d202cc00f92b700760f7c1ee819d10da06d421580e50252028c7c3803d016d028e00f812901ca02cc5b680a3007b00f47fc8feb11d605340d540a381463e1a094c093011e2c8c5b68b2f0fca2bca01dc06b00d202cc01d401580ea15642ab806b00d202cc34386cd050a1abc95b907d002a00ee0b5803a802b019c1ee819d08ae005402d8044807700ec0cc40e3835204d40b38fa6802300440718faf029e44ea008c011225d038e7d7801101c644bc0a9914681c701048ae409981fe038a008c011090a02640ba812900823ff40bb8041244104a604c80110306063a04cc72701ba1ab2008c01101323b7c890810f83460b4a04ccf6b1e6a1a1c09e40119dbe02647eb8e57021e3fec348849100260044169809b02f1043e08787811fdd043e2ab81af1ff50266087809905a604a42c68559032d0266087813302520b4c04c8f611dbe0694218412985a604cc0948f611dbe068e04c80670a8217c40d184910026004404d41afa6423d2a094c06b003d043e09486bf021e478c02091f28313062434641ad835a3f840a88ff6835b054c0999202835748140948fe2834f45140a6913683431d648ff40fd81fa40fa0cdc0570095062e03380770a92063209dd05f0276419205ec09900ce15040c64017817a005c0bb81332239055e0ab920523ba05dc7f14157831604ec0ab8fd8831b0b542f8418b9ff205048f84189802652820c3caf312422c6a0c0c2c9254d01e60ec80cf040a01e43a58455275216120a4cff12436055c8ff4017802e02f2030c01500c1005e8a28017223d031e063813302ae44aa07ed03d029a)) (q (ReplayFast.packedGroup 5 0x14a4737952710ce00ec3f680930242003c06a8ca68033047c3f688671cdd002e02a84490026000c00f8025011e00342948019085e002c08d80c92c2d002e0078003003e03d404a828f145e36542fd800b10c2218c9189239248254b417184790bad002e04a84150016117a00cc0130c3201542248003003e009404785291cfe02a40818d2f1b2a035409087ed0016219ca924013962601545af80130c32000c00f8b2f077a11b4208810d080e2dcc3a981630071004e0078018801b00340098055016d0066001801f00aa028a009cb13001b01540128003003e023c006810b002600640208fb5001a000c0858025002600640208247203e0034001801f0016000c01280b30e464d1c14483052c9e12546af4019804a000c00f808f1f5602cc12390130e2e09f4182814b010d004e0018046801b042c001801f004a003400c808f1cfa39ec7c4810f08024694039890b002604dc04d80fa803300340858025000639f473d810f20ba00747ff82c9048e4ac400c817720c900760128e7b1cfa043c82e8b6d0a3e419c38f906c801b0154006810b0006009400e8b7316062d7c001816e803b417c00e8f8902a601d4831401d80ea02b2006c01d0006009400680b3060a034200ec01d0216008c001801f004a009c7ff82c925de0e0432980c1031602f40748b7302ba3e3a013c0250006091c7ff40238216000c00f8025011e3ffc1238f88803b0074085802500063ffc82f905d048e05047c4401d8216008c0858025001a007409d905c80472db4012905d0a3e04ec38d9066803b000c0129380801b0094001801f011e042c7c6810b004a000c00f808f001a1ca47c8400d804a000c00f808f021605440068f8e803338d471b8025021e4a9495392b11f16196c7c880c102e603ec7c7400d80823e4a005c3bd0129000e001802d003a002c666800b000600b40068023004e37ec0068003005a006408b802501a600dc7038065001e03948224027833e001e2ff84210c2e07543ac8449192650b49f3890d12221fbc389881d000e07f2011c00b000600b408b8c708017000c0058003005a003400c8117004650ec3ac801b2b4a244ca44841301ea21ac6288d990111008e001802d001a045c00e855d00350076006805d01ae0d3a00cc01d0046000c00c805d004e00b4703843d282e24343f79239060a01fa011c003005a006400e8e0700ba009c583841311562c8a00ec9a3000600b45af40198006002e0328096800701ac0018729001a017400593e505a646943ac815b243647ac0bb8ff0801b0174006400b8322017400580490325002e02e800b001b0154014400b8016056c0158023001a) (q (ReplayFast.packedGroup 4 0x2ec6d780670156380c003805900b6027c6e9809d00022d7c22980e101d601ec6a7808f1f8d00261d58921082a3232003c00717fe2aec7018e2b19c606546444007801600245cc8c03000e2e1a005cbef08da3332004c3bd08da587420a8ce6800b00140128003003e00340478b6d01060024020805500161ca4391801102ae155c0b6800100ea0c14014817d0099002e004803f05aa002c02d80252dfe01e2004c00b00b61cac00b40058016017c9dd800b00120094001801f001a023c04180410026039c0028009019e0384b7f8453002900169dd800b00120094001801f001a023c073801300820b540418019000a5bfc0074019801200bc02d8003022a057c03c801587b20082006c02500061ca402a872b001a02cc9a3828905fe0b9400a800b00b6005e0338042802b002c02d8003004a00f410180e1014a5bfc3b983fd08a60d4c036808a801b1cac7da400b80aa003400a800a801f1ca40ab400d801e00340128729002d005617f800080270b5403b85590a92013a007c003004a003400f800f0026000400a872b01b9005601482d302ba031c8a24013804a000c39280ff20fa005406e8060801f0bfc005400d8016000c01282ff0165002e02a800b004a000c00f8013011e14a466680190016004c001801f199a336c012808f001a) (ReplayFast.packedGroup 2 0x80050066450a000c0650006000402e8007180638ac23680850011001e0008415003601740dc400180ae000463893bb00ae000c5f780651c0e00146d780ab0e82380c00581090062016c0b186ab1b0d000602b800317de0194703800503be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33061 : (runProg 6 (evenMask 217) (s33061,get4 s33061 0) p33061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h64 h72 h80 h88 h102 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R (R Z6902 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4294,(R Z7781 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5723 u102 102),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z139,Z3647,Z7130,Z139⟩,⟨Z1023,Z4531,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5157 u39 39) u102 102) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3876,(R (R Z7418 u16 16) u80 80),Z340⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4759 u72 72) u102 102),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1864,Z5353,Z1864,Z1864⟩,⟨(R u63 Z2802 63),Z6396,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z545,Z4122,Z7517,Z545⟩,⟨Z1393,Z4908,Z1393,Z1393⟩,⟨Z2212,Z5527,Z2212,Z2212⟩,⟨(R u60 Z3066 60),(R Z6708 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z6946,(R u65 Z27 65)⟩,⟨Z903,Z4350,(R Z7836 u64 64),Z903⟩,⟨(R u29 Z1510 29),Z5073,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R (R (R Z5794 u39 39) u102 102) u103 103),Z2435,Z2435⟩⟩,⟨⟨Z176,Z3718,(R (R Z7200 u16 16) u80 80),Z176⟩,⟨(R u93 Z1070 93),(R (R (R Z4589 u39 39) u102 102) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5209,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6228,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3988 u72 72),(R (R Z7448 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1309,(R (R (R Z4791 u39 39) u72 72) u103 103),Z1309,Z1309⟩,⟨Z1946,Z5403,Z1946,Z1946⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6512,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z567,Z4152,Z7550,Z567⟩,⟨(R u60 Z1417 60),Z4937,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,(R (R Z5564 u39 39) u103 103),Z2240,Z2240⟩,⟨Z3195,(R (R Z6780 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,Z7010,(R u1 Z45 1)⟩,⟨Z960,(R Z4436 u102 102),Z960,Z960⟩,⟨(R u29 Z1565 29),Z5100,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),Z5976,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7309,(R u65 Z227 65)⟩,⟨Z1120,(R (R Z4628 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1828,Z5242,Z1828,Z1828⟩,⟨(R u60 Z2637 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4027 u72 72),(R (R Z7466 u16 16) u80 80),(R Z483 u42 42)⟩,⟨Z1345,(R Z4824 u72 72),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5441,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2959 60),Z6576,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z606,Z4194,Z7699,Z606⟩,⟨Z1434,Z4961,Z1434,Z1434⟩,⟨Z2275,(R Z5620 u102 102),Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),Z6807,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R Z7074 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z998,(R (R Z4483 u39 39) u103 103),Z998,Z998⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5125,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6036,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3820,(R (R Z7400 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1167,(R Z4739 u72 72),Z1167,Z1167⟩,⟨Z1848,(R Z5283 u102 102),Z1848,Z1848⟩,⟨Z2751,(R (R Z6332 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z506,Z4079,(R (R (R Z7485 u16 16) u64 64) u80 80),Z506⟩,⟨Z1362,(R Z4854 u72 72),Z1362,Z1362⟩,⟨(R u106 Z2181 106),(R Z5475 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3012 63),Z6636,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4231,Z7742,(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z4986,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z6854,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,(R (R Z6933 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z776,Z4318,Z7800,Z776⟩,⟨(R u93 Z1498 93),Z5049,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5738,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z148,Z3658,Z7139,Z148⟩,⟨(R u88 Z1027 88),Z4546,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1735,(R (R Z5166 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6152,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3880,(R (R Z7435 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4768 u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1868,Z5363,Z1868,Z1868⟩,⟨(R u120 Z2820 120),Z6420,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z550,Z4130,(R Z7521 u64 64),Z550⟩,⟨Z1402,Z4915,Z1402,Z1402⟩,⟨Z2221,Z5537,Z2221,Z2221⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z6952,(R u65 Z31 65)⟩,⟨Z920,Z4370,Z920,Z920⟩,⟨(R u93 Z1531 93),(R (R Z5080 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5823 u39 39) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3724,Z7209,Z187⟩,⟨(R u93 Z1088 93),(R Z4598 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z5217,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6252,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3996 u72 72),(R (R Z7453 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1322,(R Z4801 u72 72),Z1322,Z1322⟩,⟨Z2030,Z5420,Z2030,Z2030⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6528,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z574,(R (R Z4158 u39 39) u103 103),Z7579,Z574⟩,⟨(R u60 Z1422 60),Z4942,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2249,Z5596,Z2249,Z2249⟩,⟨Z3207,(R (R Z6785 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R Z7021 u64 64),(R u65 Z65 65)⟩,⟨Z979,Z4446,Z979,Z979⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5106 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2487 u80 80),Z5996,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z247,Z3769,Z7314,Z247⟩,⟨(R u88 Z1125 88),(R (R Z4642 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1832,Z5253,Z1832,Z1832⟩,⟨(R u120 Z2660 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z491,(R Z4044 u72 72),(R (R Z7470 u16 16) u80 80),Z491⟩,⟨Z1349,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1349,Z1349⟩,⟨(R u106 Z2164 106),Z5449,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2982 106),Z6592,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z613 u80 80),Z4206,Z7709,(R Z613 u80 80)⟩,⟨Z1444,Z4969,Z1444,Z1444⟩,⟨(R u106 Z2283 106),(R (R Z5630 u39 39) u103 103),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3320,(R Z6817 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R (R Z7078 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1005,Z4494,Z1005,Z1005⟩,⟨(R u88 Z1641 88),Z5132,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),Z6064,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3830,(R (R Z7404 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨(R u88 Z1177 88),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1852,Z5305,Z1852,Z1852⟩,⟨(R Z2757 u56 56),(R (R Z6342 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z517,(R Z4086 u102 102),Z7490,Z517⟩,⟨Z1374,(R Z4863 u72 72),Z1374,Z1374⟩,⟨(R u106 Z2185 106),(R (R Z5483 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6652 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4256,Z7750,Z696⟩,⟨(R u29 Z1473 29),Z4997,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,Z6858,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z6938 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4332,Z7805,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5061,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5759 u102 102),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z160,Z3672,(R (R Z7173 u16 16) u80 80),Z160⟩,⟨Z1031,(R (R Z4557 u39 39) u103 103),Z1031,Z1031⟩,⟨(R Z1761 u102 102),Z5185,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3885,(R (R Z7439 u16 16) u80 80),Z354⟩,⟨(R u29 Z1267 29),(R (R Z4775 u72 72) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1894 u39 39),(R (R Z5374 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6436,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z557,Z4138,Z7529,Z557⟩,⟨Z1409,Z4923,Z1409,Z1409⟩,⟨Z2229,Z5546,Z2229,Z2229⟩,⟨(R (R u60 Z3078 60) u64 64),Z6742,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z6958 u64 64),(R u1 Z37 1)⟩,⟨Z931,(R (R Z4390 u39 39) u103 103),Z931,Z931⟩,⟨(R u93 Z1535 93),Z5089,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2466,Z5874,Z2466,Z2466⟩⟩,⟨⟨Z191,Z3739,(R (R Z7298 u16 16) u80 80),Z191⟩,⟨Z1102,(R Z4603 u102 102),Z1102,Z1102⟩,⟨Z1820,(R Z5226 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6268,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,(R Z4008 u72 72),(R (R Z7458 u16 16) u80 80),Z459⟩,⟨Z1329,(R Z4808 u72 72),Z1329,Z1329⟩,⟨Z2048,Z5425,Z2048,Z2048⟩,⟨(R u49 Z2901 49),Z6544,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z585,Z4166,Z7590,Z585⟩,⟨(R u60 Z1426 60),Z4950,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2259 60),Z5603,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6789 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7039,(R u65 Z69 65)⟩,⟨Z985,Z4452,Z985,Z985⟩,⟨(R u93 Z1590 93),Z5113,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6004,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3794,Z7347,Z261⟩,⟨(R u88 Z1135 88),Z4687,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1836,Z5266,Z1836,Z1836⟩,⟨(R u49 Z2688 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z497,Z4056,(R (R Z7474 u16 16) u80 80),Z497⟩,⟨Z1353,(R Z4839 u72 72),Z1353,Z1353⟩,⟨(R u106 Z2173 106),Z5459,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2994 u124 124),Z6604,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4216,Z7716,(R Z617 u80 80)⟩,⟨Z1451,Z4974,Z1451,Z1451⟩,⟨(R u45 Z2298 45),(R Z5654 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,Z6840,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7084,(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),(R Z4518 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u88 Z1650 88),(R (R Z5140 u39 39) u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),Z6080,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3860,(R (R Z7408 u16 16) u80 80),Z305⟩,⟨(R u88 Z1181 88),(R Z4751 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1856,Z5330,Z1856,Z1856⟩,⟨(R u120 Z2764 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z525,(R (R Z4092 u39 39) u103 103),Z7495,Z525⟩,⟨Z1383,(R (R Z4874 u72 72) u102 102),Z1383,Z1383⟩,⟨Z2189,Z5510,Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),Z6668,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4270,(R Z7758 u64 64),(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5007,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z5700,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3399,Z6867,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R Z6942 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4339 u39 39) u103 103),Z7818,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5777,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z165,Z3690,(R (R Z7194 u16 16) u80 80),Z165⟩,⟨Z1035,Z4567,Z1035,Z1035⟩,⟨(R Z1788 u39 39),(R Z5199 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6208,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3979 u72 72),(R (R Z7444 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z4784 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1936,(R Z5385 u102 102),Z1936,Z1936⟩,⟨(R u120 Z2877 120),Z6496,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z562,Z4147,Z7546,Z562⟩,⟨Z1413,(R (R Z4929 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2236,(R Z5554 u102 102),Z2236,Z2236⟩,⟨Z3158,Z6766,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z6998,(R u1 Z41 1)⟩,⟨Z936,Z4422,Z936,Z936⟩,⟨(R u29 Z1555 29),(R Z5093 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z5964,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R (R Z7302 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4616 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1824,Z5233,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6288,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z473,(R (R Z4016 u72 72) u102 102),(R (R Z7462 u16 16) u80 80),Z473⟩,⟨Z1341,(R Z4816 u72 72),Z1341,Z1341⟩,⟨(R u120 Z2073 120),Z5433,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,Z4171,Z7620,Z594⟩,⟨Z1430,Z4955,Z1430,Z1430⟩,⟨(R u106 Z2269 106),Z5612,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u120 Z3304 120),Z6797,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7069 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z991,Z4469,Z991,Z991⟩,⟨Z1606,(R Z5118 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3813,Z7375,Z267⟩,⟨Z1148,(R Z4735 u72 72),Z1148,Z1148⟩,⟨Z1842,Z5275,Z1842,Z1842⟩,⟨Z2731,(R (R Z6324 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u106 Z501 106),Z4070,(R (R Z7479 u16 16) u80 80),(R u106 Z501 106)⟩,⟨Z1357,(R Z4847 u72 72),Z1357,Z1357⟩,⟨(R u106 Z2177 106),Z5467,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6620,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4222 u39 39) u103 103),Z7734,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z4981,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5663 u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R Z6847 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7089,(R u65 Z127 65)⟩,⟨Z1018,(R (R Z4522 u39 39) u103 103),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5148 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6100 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3868,(R (R Z7414 u16 16) u80 80),Z317⟩,⟨(R u88 Z1229 88),(R Z4755 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1860,Z5341,Z1860,Z1860⟩,⟨(R u120 Z2775 120),Z6368,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z536,Z4104,Z7512,Z536⟩,⟨Z1389,(R Z4896 u72 72),Z1389,Z1389⟩,⟨Z2199,Z5516,Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R Z6688 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4282 u39 39) u103 103),Z7771,(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5021 u39 39) u102 102) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5715,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R Z6873 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z6903,(R u1 Z4 1)⟩,⟨(R Z772 u80 80),Z4306,Z7785,(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5034 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z141,Z3649,Z7131,Z141⟩,⟨Z1024,Z4533,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6136,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z3877,(R (R Z7421 u16 16) u80 80),Z343⟩,⟨(R u88 Z1238 88),(R (R (R Z4760 u39 39) u72 72) u103 103),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1865,(R (R Z5355 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u63 Z2805 63),Z6408,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z546,Z4123,Z7518,Z546⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨Z2215,Z5532,Z2215,Z2215⟩,⟨(R u60 Z3067 60),(R Z6712 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z6948,(R u65 Z28 65)⟩,⟨Z906,Z4361,Z906,Z906⟩,⟨(R u93 Z1527 93),Z5074,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2446,(R Z5802 u102 102),Z2446,Z2446⟩⟩,⟨⟨Z177,Z3719,(R (R (R Z7201 u16 16) u64 64) u80 80),Z177⟩,⟨(R u93 Z1077 93),(R (R (R Z4590 u39 39) u102 102) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5211,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,(R Z3989 u72 72),(R (R Z7450 u16 16) u80 80),Z406⟩,⟨Z1315,(R Z4797 u72 72),Z1315,Z1315⟩,⟨Z1947,Z5410,Z1947,Z1947⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6516,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z568,(R Z4154 u102 102),Z7554,Z568⟩,⟨Z1418,Z4938,Z1418,Z1418⟩,⟨Z2241,Z5579,Z2241,Z2241⟩,⟨Z3202,(R (R Z6782 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z7011,(R u65 Z62 65)⟩,⟨Z962,(R (R Z4438 u39 39) u103 103),Z962,Z962⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5103,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2484 u80 80),Z5980,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7310,(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R (R Z4630 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1829,Z5245,Z1829,Z1829⟩,⟨(R u60 Z2643 60),(R (R Z6305 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4028 u72 72),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z485 u42 42)⟩,⟨Z1346,(R Z4827 u72 72),Z1346,Z1346⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5443,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z2961 60),Z6580,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z607,Z4198,(R Z7704 u64 64),Z607⟩,⟨Z1440,Z4964,Z1440,Z1440⟩,⟨Z2277,(R Z5623 u102 102),Z2277,Z2277⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z7075 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5127,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3821,(R (R Z7401 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1169 u24 24),(R Z4740 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1849,(R (R Z5286 u39 39) u103 103),Z1849,Z1849⟩,⟨Z2754,(R (R Z6336 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4080,(R (R Z7486 u16 16) u80 80),Z512⟩,⟨Z1368,(R Z4857 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2182 106),(R Z5476 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3018 63),Z6640,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z693 u16 16),Z4246,Z7743,(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z4989,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z5674 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z6855 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R (R Z6935 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z830,Z4322,Z7801,Z830⟩,⟨(R u93 Z1499 93),Z5057,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z5745,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z152,Z3661,Z7145,Z152⟩,⟨(R u88 Z1028 88),Z4547,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1736 u42 42),(R (R Z5167 u39 39) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3881,(R (R Z7436 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4769 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1869,(R (R Z5365 u39 39) u103 103),Z1869,Z1869⟩,⟨(R (R Z2839 u103 103) u127 127),Z6424,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z551,Z4132,Z7522,Z551⟩,⟨Z1406,Z4916,Z1406,Z1406⟩,⟨Z2223,Z5540,Z2223,Z2223⟩,⟨(R (R u60 Z3074 60) u64 64),Z6738,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z6953,(R u65 Z32 65)⟩,⟨Z923,Z4374,Z923,Z923⟩,⟨(R u93 Z1532 93),Z5083,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5826 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u72 72),Z3733,(R (R Z7293 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1091,(R Z4599 u102 102),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5220,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6256,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4000 u72 72),(R (R Z7454 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1323,(R Z4802 u72 72),Z1323,Z1323⟩,⟨Z2041,Z5421,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6532 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z579,(R (R Z4159 u39 39) u103 103),Z7581,Z579⟩,⟨(R u60 Z1423 60),(R (R Z4944 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),Z5598,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3208,(R (R Z6786 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R Z7026 u64 64),(R u65 Z66 65)⟩,⟨Z980,Z4447,Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5998,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z249,Z3773,Z7318,Z249⟩,⟨(R u88 Z1132 88),(R (R Z4643 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1833,(R Z5259 u102 102),Z1833,Z1833⟩,⟨(R u120 Z2673 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4050,(R (R Z7471 u16 16) u80 80),(R u106 Z492 106)⟩,⟨Z1350,(R Z4833 u72 72),Z1350,Z1350⟩,⟨(R u106 Z2165 106),Z5454,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2989 106),Z6596,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z614 u80 80),Z4208,Z7710,(R Z614 u80 80)⟩,⟨Z1445,(R Z4970 u102 102),Z1445,Z1445⟩,⟨Z2286,Z5638,Z2286,Z2286⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7080 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1009,Z4506,Z1009,Z1009⟩,⟨(R u88 Z1643 88),Z5133,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),Z6068,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7405 u16 16) u80 80),Z300⟩,⟨(R u88 Z1178 88),(R Z4745 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1853,Z5317,Z1853,Z1853⟩,⟨(R Z2758 u56 56),(R (R Z6344 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z518,(R Z4088 u102 102),Z7491,Z518⟩,⟨Z1378,(R Z4866 u72 72),Z1378,Z1378⟩,⟨(R u106 Z2186 106),(R (R Z5486 u39 39) u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6656,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z714,Z4258,Z7752,Z714⟩,⟨(R u29 Z1474 29),Z5000,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R Z6862 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z6939 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4334 u102 102),Z7806,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5062,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z161,Z3675,(R (R Z7188 u16 16) u80 80),Z161⟩,⟨(R u88 Z1032 88),(R (R Z4559 u39 39) u103 103),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1765,Z5196,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3886,(R (R Z7440 u16 16) u80 80),Z357⟩,⟨(R u93 Z1281 93),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z1917 109),Z5377,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2874 120),Z6440,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z558,Z4140,Z7532,Z558⟩,⟨Z1410,Z4924,Z1410,Z1410⟩,⟨Z2231,Z5549,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6747 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z6963,(R u1 Z38 1)⟩,⟨Z932,(R (R Z4392 u39 39) u103 103),Z932,Z932⟩,⟨(R u93 Z1536 93),Z5090,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2467,Z5956,Z2467,Z2467⟩⟩,⟨⟨(R Z192 u72 72),Z3741,(R (R Z7299 u16 16) u80 80),(R Z192 u72 72)⟩,⟨Z1105,(R Z4604 u102 102),Z1105,Z1105⟩,⟨Z1821,(R (R Z5227 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,(R Z4012 u72 72),(R (R Z7459 u16 16) u80 80),Z460⟩,⟨Z1330,(R Z4811 u72 72),Z1330,Z1330⟩,⟨(R (R Z2051 u39 39) u56 56),Z5426,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u49 Z2908 49),Z6548,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4167,Z7599,(R Z588 u16 16)⟩,⟨Z1427,Z4952,Z1427,Z1427⟩,⟨Z2260,Z5606,Z2260,Z2260⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z7053 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨(R u93 Z1591 93),Z5115,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3799,Z7362,Z262⟩,⟨(R u88 Z1137 88),Z4688,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1837,(R Z5268 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4058,(R (R Z7476 u16 16) u80 80),(R u106 Z498 106)⟩,⟨Z1354,(R (R Z4840 u72 72) u102 102),Z1354,Z1354⟩,⟨(R u106 Z2174 106),Z5462,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4218 u102 102),Z7720,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z4977,Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z6841,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7085,(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),(R Z4519 u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1655 u80 80),Z5142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z306,Z3861,(R (R Z7409 u16 16) u80 80),Z306⟩,⟨(R u88 Z1184 88),(R Z4752 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1857,(R (R Z5332 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2769,Z6352,Z2769,Z2769⟩⟩,⟨⟨Z531,Z4098,Z7498,Z531⟩,⟨Z1384,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1384,Z1384⟩,⟨Z2192,Z5511,Z2192,Z2192⟩,⟨(R Z3051 u127 127),(R Z6672 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4276,(R Z7762 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z5010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z5708 u102 102),Z2329,Z2329⟩,⟨Z3412,(R Z6868 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R (R Z6943 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4340 u39 39) u103 103),Z7821,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5067,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z5781,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z166,Z3691,(R (R Z7195 u16 16) u80 80),Z166⟩,⟨Z1039,Z4568,Z1039,Z1039⟩,⟨Z1789,(R (R Z5200 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3980 u72 72),(R (R Z7445 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R u93 Z1293 93),(R Z4788 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1937,(R Z5388 u102 102),Z1937,Z1937⟩,⟨(R u120 Z2878 120),Z6500,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z563,Z4148,Z7547,Z563⟩,⟨Z1414,Z4931,Z1414,Z1414⟩,⟨Z2237,(R Z5557 u102 102),Z2237,Z2237⟩,⟨(R (R Z3181 u61 61) u64 64),Z6770,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z7000 u64 64),(R u1 Z42 1)⟩,⟨Z941,Z4426,Z941,Z941⟩,⟨(R u29 Z1556 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,Z5968,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R (R Z7305 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),(R (R Z4625 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1825,Z5237,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z7463 u16 16) u80 80),Z476⟩,⟨Z1342,(R (R Z4817 u72 72) u102 102),Z1342,Z1342⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5434 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2946,Z6564,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4183,(R Z7622 u64 64),Z599⟩,⟨(R u60 Z1431 60),(R Z4957 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2270 106),Z5615,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u120 Z3305 120),Z6799,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R (R Z7071 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z992,Z4470,Z992,Z992⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5119 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z6020,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3816,Z7377,Z281⟩,⟨Z1160,(R Z4736 u72 72),Z1160,Z1160⟩,⟨Z1845,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1845,Z1845⟩,⟨Z2734,(R (R Z6326 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z502,Z4072,(R (R Z7481 u16 16) u80 80),Z502⟩,⟨Z1358,(R Z4849 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2178 106),Z5468,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6624,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4223 u39 39) u103 103),Z7735,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),(R Z4982 u102 102),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z6848,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7092,(R u65 Z128 65)⟩,⟨(R u88 Z1020 88),(R (R Z4523 u39 39) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5149 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3873,(R (R Z7415 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4756 u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1861,Z5342,Z1861,Z1861⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨Z539,Z4114,Z7513,Z539⟩,⟨Z1390,Z4904,Z1390,Z1390⟩,⟨Z2209,Z5521,Z2209,Z2209⟩,⟨(R u60 Z3060 60),Z6692,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4284 u39 39) u103 103),Z7774,(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5023 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,Z6875,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z6907,(R u1 Z5 1)⟩,⟨(R Z773 u80 80),Z4308,(R Z7786 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),Z5042,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z146,Z3651,Z7137,Z146⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z1712,(R Z5160 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6140,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3878,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z347 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4763 u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1866,Z5358,Z1866,Z1866⟩,⟨(R (R Z2810 u39 39) u56 56),Z6412,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z547,Z4126,Z7519,Z547⟩,⟨Z1395,(R Z4912 u102 102),Z1395,Z1395⟩,⟨Z2217,(R Z5533 u102 102),Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z6949,(R u65 Z29 65)⟩,⟨Z907,Z4362,Z907,Z907⟩,⟨(R u93 Z1529 93),Z5075,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2456 u64 64),(R Z5805 u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z182,Z3721,Z7205,Z182⟩,⟨(R u93 Z1082 93),(R (R (R Z4591 u39 39) u102 102) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),(R Z5213 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3991 u72 72),(R (R Z7451 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1316,(R Z4799 u72 72),Z1316,Z1316⟩,⟨Z1948,Z5418,Z1948,Z1948⟩,⟨(R u120 Z2883 120),Z6520,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z569,(R Z4156 u102 102),Z7555,Z569⟩,⟨Z1419,Z4939,Z1419,Z1419⟩,⟨Z2242,Z5587,Z2242,Z2242⟩,⟨Z3205,(R (R Z6783 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R Z7015 u64 64),(R u65 Z63 65)⟩,⟨Z967,(R (R Z4439 u39 39) u103 103),Z967,Z967⟩,⟨(R u29 Z1567 29),Z5104,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z5988,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7311,(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),(R (R Z4631 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1830,Z5247,Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z488,(R Z4032 u72 72),(R (R Z7468 u16 16) u80 80),Z488⟩,⟨Z1347,(R Z4828 u72 72),Z1347,Z1347⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5445 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2978 106),Z6584,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z611,Z4202,Z7705,Z611⟩,⟨Z1441,Z4966,Z1441,Z1441⟩,⟨(R u106 Z2279 106),(R (R Z5626 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3318,Z6811,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R (R Z7076 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1003,Z4491,Z1003,Z1003⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5129 u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3823,(R (R Z7402 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1172 u24 24),(R Z4741 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1850,(R (R Z5287 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2755 u56 56),(R (R Z6340 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z513,Z4083,(R (R (R Z7487 u16 16) u64 64) u80 80),Z513⟩,⟨Z1369,(R (R Z4859 u72 72) u102 102),Z1369,Z1369⟩,⟨(R u106 Z2183 106),(R Z5479 u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3041,Z6644,Z3041,Z3041⟩⟩,⟨⟨(R Z694 u16 16),Z4247,Z7748,(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z4991,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5675 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,(R (R Z6936 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4326,(R Z7802 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5058,Z1500,Z1500⟩,⟨Z2382,(R (R (R Z5753 u39 39) u102 102) u103 103),Z2382,Z2382⟩⟩,⟨⟨Z158,Z3668,Z7146,Z158⟩,⟨Z1029,Z4548,Z1029,Z1029⟩,⟨(R Z1737 u42 42),(R (R Z5170 u39 39) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3882,(R (R Z7437 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R Z4771 u72 72),Z1254,Z1254⟩,⟨Z1870,Z5368,Z1870,Z1870⟩,⟨(R u120 Z2868 120),Z6428,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z555,Z4134,Z7524,Z555⟩,⟨Z1407,Z4919,Z1407,Z1407⟩,⟨Z2224,(R Z5542 u102 102),Z2224,Z2224⟩,⟨(R (R u60 Z3075 60) u64 64),Z6739,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z6954,(R u65 Z34 65)⟩,⟨Z926,(R Z4386 u102 102),Z926,Z926⟩,⟨(R u93 Z1533 93),Z5086,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5830 u39 39) u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z3735,(R (R Z7294 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1095,(R Z4600 u102 102),Z1095,Z1095⟩,⟨Z1818,Z5223,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6260,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4001 u72 72),(R (R Z7455 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1327,(R Z4803 u72 72),Z1327,Z1327⟩,⟨Z2043,(R Z5422 u102 102),Z2043,Z2043⟩,⟨(R u120 Z2887 120),Z6536,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z580,(R (R Z4160 u39 39) u103 103),Z7582,Z580⟩,⟨Z1424,Z4946,Z1424,Z1424⟩,⟨Z2251,(R Z5599 u102 102),Z2251,Z2251⟩,⟨Z3209,(R (R Z6787 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R Z7030 u64 64),(R u65 Z67 65)⟩,⟨Z983,Z4448,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5109,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6000,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z250,Z3774,Z7321,Z250⟩,⟨(R u88 Z1133 88),(R (R Z4644 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1834,(R (R Z5260 u39 39) u103 103),Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4052,(R (R Z7472 u16 16) u80 80),(R u106 Z495 106)⟩,⟨Z1351,(R Z4836 u72 72),Z1351,Z1351⟩,⟨(R u106 Z2170 106),(R Z5455 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2990,(R Z6600 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z615,Z4214,(R Z7711 u64 64),Z615⟩,⟨Z1447,(R (R Z4971 u39 39) u103 103),Z1447,Z1447⟩,⟨(R Z2293 u124 124),Z5645,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,(R Z6838 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R Z1010 u24 24),Z4508,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1645,Z5136,Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z6074,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3858,(R (R Z7406 u16 16) u80 80),Z302⟩,⟨(R u88 Z1179 88),(R Z4746 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1854,(R Z5318 u102 102),Z1854,Z1854⟩,⟨(R Z2760 u56 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z519,(R (R Z4090 u39 39) u103 103),Z7492,Z519⟩,⟨Z1380,(R (R (R (R Z4868 u39 39) u72 72) u102 102) u103 103),Z1380,Z1380⟩,⟨(R u106 Z2187 106),Z5494,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6660,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4262,(R Z7753 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5003 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,Z6863,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z6940 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4336 u102 102),(R Z7811 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5063,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5763 u39 39) u103 103),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z163,Z3679,(R (R Z7191 u16 16) u80 80),Z163⟩,⟨(R u88 Z1033 88),(R (R Z4560 u39 39) u103 103),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1786 u39 39),Z5197,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),Z6196,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3923,(R (R Z7442 u16 16) u80 80),Z360⟩,⟨(R u93 Z1286 93),(R Z4779 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5380,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6444,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z560,Z4142,Z7533,Z560⟩,⟨Z1411,Z4927,Z1411,Z1411⟩,⟨Z2232,(R (R (R Z5551 u39 39) u102 102) u103 103),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3509,Z6984,(R u1 Z39 1)⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨Z2469,Z5958,Z2469,Z2469⟩⟩,⟨⟨(R Z193 u72 72),Z3756,(R (R Z7300 u16 16) u80 80),(R Z193 u72 72)⟩,⟨Z1113,(R Z4614 u102 102),Z1113,Z1113⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6280,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,(R (R Z4013 u72 72) u102 102),(R (R (R Z7460 u16 16) u64 64) u80 80),Z465⟩,⟨Z1333,(R Z4814 u72 72),Z1333,Z1333⟩,⟨(R (R Z2053 u39 39) u56 56),Z5429,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4168,(R Z7611 u64 64),(R Z591 u16 16)⟩,⟨(R u60 Z1428 60),Z4953,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2261 60),(R Z5608 u102 102),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7054,(R u65 Z71 65)⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨(R u93 Z1593 93),Z5116,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3800,Z7364,Z263⟩,⟨Z1140,(R Z4733 u72 72),Z1140,Z1140⟩,⟨Z1838,(R (R Z5269 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,Z4062,(R (R Z7477 u16 16) u80 80),Z499⟩,⟨Z1355,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1355,Z1355⟩,⟨(R u106 Z2175 106),(R Z5464 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6608,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4219 u102 102),(R Z7722 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1460,Z4979,Z1460,Z1460⟩,⟨(R u45 Z2303 45),Z5658,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z6842,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7086,(R u65 Z125 65)⟩,⟨(R u88 Z1016 88),(R Z4520 u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5143,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6092,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3863,(R (R (R Z7410 u16 16) u64 64) u80 80),Z308⟩,⟨Z1200,(R Z4753 u72 72),Z1200,Z1200⟩,⟨Z1858,Z5335,Z1858,Z1858⟩,⟨(R u120 Z2771 120),Z6360,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z533,Z4099,Z7499,Z533⟩,⟨Z1385,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1385,Z1385⟩,⟨Z2197,(R Z5512 u102 102),Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z6676,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z722,(R Z4278 u102 102),Z7769,Z722⟩,⟨(R u93 Z1485 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z6869,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z6944 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4346,(R Z7822 u64 64),Z883⟩,⟨(R u29 Z1508 29),Z5068,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3697,(R (R Z7196 u16 16) u80 80),Z167⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5203,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),Z6216,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3983 u72 72),(R (R Z7446 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1304,(R Z4789 u72 72),Z1304,Z1304⟩,⟨Z1940,(R (R Z5392 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6504,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z564,Z4150,Z7548,Z564⟩,⟨Z1415,Z4932,Z1415,Z1415⟩,⟨Z2238,(R (R Z5560 u39 39) u103 103),Z2238,Z2238⟩,⟨(R (R Z3182 u61 61) u64 64),Z6773,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z7002,(R u1 Z43 1)⟩,⟨Z958,Z4428,Z958,Z958⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5096,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2478,(R (R Z5970 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R Z1118 u24 24),(R (R Z4626 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1826,(R Z5238 u102 102),Z1826,Z1826⟩,⟨Z2626,(R (R Z6296 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z480,(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7464 u16 16) u80 80),Z480⟩,⟨Z1343,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1343,Z1343⟩,⟨(R u45 Z2095 45),(R (R Z5435 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2947 60),(R Z6568 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z600,Z4184,(R Z7632 u64 64),Z600⟩,⟨(R u60 Z1432 60),(R (R Z4958 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2272 106),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3306,Z6800,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R (R Z7072 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z993,(R Z4478 u102 102),Z993,Z993⟩,⟨(R (R Z1628 u24 24) u64 64),Z5121,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6024,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3817,Z7386,Z290⟩,⟨Z1161,(R Z4737 u72 72),Z1161,Z1161⟩,⟨Z1846,(R Z5279 u102 102),Z1846,Z1846⟩,⟨Z2742,(R (R Z6328 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u106 Z503 106),Z4074,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u106 Z503 106)⟩,⟨Z1359,(R (R Z4850 u72 72) u102 102),Z1359,Z1359⟩,⟨(R u106 Z2179 106),Z5471,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3009 60),Z6630,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4224 u39 39) u103 103),(R Z7740 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),(R (R Z4983 u39 39) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),Z5666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7093,(R u65 Z129 65)⟩,⟨(R u88 Z1021 88),(R (R Z4524 u39 39) u103 103),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5152,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3874,(R (R Z7416 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1232 88),(R Z4757 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1862,Z5347,Z1862,Z1862⟩,⟨(R Z2785 u102 102),Z6388,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z542,Z4115,Z7515,Z542⟩,⟨Z1391,Z4906,Z1391,Z1391⟩,⟨Z2210,(R (R Z5524 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z6696,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4291,Z7776,(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5027 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5719 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3425,(R Z6877 u64 64),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R (R Z6932 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z774 u80 80),Z4314,Z7797,(R Z774 u80 80)⟩,⟨(R u93 Z1497 93),Z5045,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5730 u39 39) u103 103),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z147,Z3656,Z7138,Z147⟩,⟨(R u88 Z1026 88),Z4535,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1733 u42 42),(R Z5163 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3879,(R (R Z7434 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4766 u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1867,Z5361,Z1867,Z1867⟩,⟨(R u120 Z2817 120),Z6416,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z548,Z4128,Z7520,Z548⟩,⟨Z1396,(R (R Z4913 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2220,(R (R Z5534 u39 39) u103 103),Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R Z6730 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z6950,(R u65 Z30 65)⟩,⟨Z908,Z4364,Z908,Z908⟩,⟨(R u93 Z1530 93),(R Z5079 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),(R Z5809 u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z183,Z3722,Z7208,Z183⟩,⟨(R u93 Z1083 93),(R (R (R Z4592 u39 39) u102 102) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),(R (R Z5214 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6244,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3992 u72 72),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z420 1)⟩,⟨Z1321,(R Z4800 u72 72),Z1321,Z1321⟩,⟨Z1950,Z5419,Z1950,Z1950⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6524,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z573,(R (R Z4157 u39 39) u103 103),(R Z7556 u64 64),Z573⟩,⟨(R u60 Z1420 60),Z4941,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),Z5593,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3206,(R (R Z6784 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7016,(R u65 Z64 65)⟩,⟨Z970,(R (R Z4440 u39 39) u103 103),Z970,Z970⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5105,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2486 u80 80),Z5992,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z244,Z3767,Z7313,Z244⟩,⟨(R u88 Z1124 88),(R (R Z4632 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1831,(R Z5249 u102 102),Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R (R Z6309 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4043 u72 72),(R (R Z7469 u16 16) u80 80),(R u106 Z489 106)⟩,⟨Z1348,(R (R Z4829 u72 72) u102 102),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z5446 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6588,Z2979,Z2979⟩⟩,⟨⟨(R Z612 u80 80),Z4203,Z7706,(R Z612 u80 80)⟩,⟨Z1442,Z4968,Z1442,Z1442⟩,⟨(R u106 Z2281 106),(R (R Z5627 u39 39) u103 103),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R Z7077 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1004,Z4492,Z1004,Z1004⟩,⟨(R u88 Z1637 88),(R (R Z5130 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2517 113),Z6052,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3825,(R (R Z7403 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u88 Z1175 88),(R (R Z4742 u72 72) u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1851,(R (R Z5290 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2756 u56 56),(R (R Z6341 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z516,Z4084,(R (R (R Z7488 u16 16) u64 64) u80 80),Z516⟩,⟨Z1370,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1370,Z1370⟩,⟨(R u106 Z2184 106),(R (R Z5482 u39 39) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3045,Z6648,Z3045,Z3045⟩⟩,⟨⟨(R Z695 u16 16),Z4254,Z7749,(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),(R Z4993 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z5678 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z6857,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R (R Z6937 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4328,Z7803,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z5756 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z159,Z3671,Z7152,Z159⟩,⟨Z1030,(R Z4556 u102 102),Z1030,Z1030⟩,⟨(R u106 Z1753 106),Z5178,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2555 113),Z6180,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3883,(R (R Z7438 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R Z4773 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z1879 45),(R Z5373 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6432,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z556,Z4137,Z7525,Z556⟩,⟨Z1408,Z4922,Z1408,Z1408⟩,⟨Z2225,(R (R Z5543 u39 39) u103 103),Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),Z6741,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z6955,(R u1 Z36 1)⟩,⟨Z930,(R (R Z4389 u39 39) u103 103),Z930,Z930⟩,⟨(R u93 Z1534 93),Z5088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5855,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u72 72),Z3737,(R (R Z7296 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1101,(R Z4602 u102 102),Z1101,Z1101⟩,⟨Z1819,Z5224,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6264,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,(R Z4004 u72 72),(R (R Z7456 u16 16) u80 80),Z455⟩,⟨Z1328,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1328,Z1328⟩,⟨Z2045,(R (R Z5423 u39 39) u103 103),Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,Z4165,Z7585,Z581⟩,⟨Z1425,Z4947,Z1425,Z1425⟩,⟨(R u60 Z2252 60),(R (R Z5600 u39 39) u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u63 Z3229 63),(R (R Z6788 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z7038 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z984,Z4450,Z984,Z984⟩,⟨(R u93 Z1582 93),Z5110,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6002,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3793,Z7323,Z255⟩,⟨(R u88 Z1134 88),Z4686,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1835,Z5263,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,Z4055,(R (R (R Z7473 u16 16) u64 64) u80 80),Z496⟩,⟨Z1352,(R Z4838 u72 72),Z1352,Z1352⟩,⟨(R u106 Z2171 106),(R (R Z5456 u39 39) u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2991 106),Z6602,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z616 u80 80),Z4215,Z7712,(R Z616 u80 80)⟩,⟨Z1450,Z4973,Z1450,Z1450⟩,⟨(R u45 Z2297 45),Z5653,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z6839,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7082,(R u65 Z116 65)⟩,⟨(R Z1011 u24 24),Z4515,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u88 Z1647 88),(R Z5139 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2522,Z6076,Z2522,Z2522⟩⟩,⟨⟨Z303,Z3859,(R (R Z7407 u16 16) u80 80),Z303⟩,⟨(R u88 Z1180 88),(R Z4749 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1855,Z5322,Z1855,Z1855⟩,⟨(R u120 Z2762 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z522,(R (R Z4091 u39 39) u103 103),Z7494,Z522⟩,⟨Z1382,(R (R Z4871 u72 72) u102 102),Z1382,Z1382⟩,⟨(R u106 Z2188 106),Z5501,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3049 u124 124),Z6664,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4266,Z7754,(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z6864,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R (R Z6941 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4338 u39 39) u103 103),(R Z7817 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5064 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z164,Z3689,(R (R Z7192 u16 16) u80 80),Z164⟩,⟨(R u88 Z1034 88),Z4566,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1787 u39 39),Z5198,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6200,Z2575,Z2575⟩⟩,⟨⟨Z366,(R Z3976 u72 72),(R (R (R Z7443 u16 16) u64 64) u80 80),Z366⟩,⟨(R u93 Z1287 93),(R Z4782 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1927,(R (R (R Z5382 u39 39) u102 102) u103 103),Z1927,Z1927⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6448 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z561,Z4146,Z7537,Z561⟩,⟨Z1412,(R Z4928 u102 102),Z1412,Z1412⟩,⟨Z2235,(R Z5553 u102 102),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R Z6991 u64 64),(R u1 Z40 1)⟩,⟨Z934,Z4414,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5092,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,Z5960,Z2472,Z2472⟩⟩,⟨⟨Z194,Z3758,(R (R Z7301 u16 16) u80 80),Z194⟩,⟨Z1114,(R Z4615 u102 102),Z1114,Z1114⟩,⟨Z1823,Z5230,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6284,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,(R (R Z4014 u72 72) u102 102),(R (R Z7461 u16 16) u80 80),Z471⟩,⟨Z1335,(R Z4815 u72 72),Z1335,Z1335⟩,⟨(R (R Z2055 u39 39) u56 56),Z5432,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4170,Z7612,Z593⟩,⟨(R u60 Z1429 60),Z4954,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),(R (R Z5609 u39 39) u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6793,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7068 u16 16) u80 80),Z88⟩,⟨Z989,Z4464,Z989,Z989⟩,⟨(R Z1604 u127 127),Z5117,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),Z6012,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3810,Z7370,Z264⟩,⟨Z1146,(R Z4734 u72 72),Z1146,Z1146⟩,⟨Z1840,Z5272,Z1840,Z1840⟩,⟨(R u113 Z2714 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4065,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u106 Z500 106)⟩,⟨Z1356,(R Z4844 u72 72),Z1356,Z1356⟩,⟨(R u106 Z2176 106),(R (R Z5465 u39 39) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6616,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4220 u102 102),Z7733,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1461 u124 124),Z4980,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2305 45),Z5661,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,Z6843,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7088,(R u65 Z126 65)⟩,⟨Z1017,(R (R Z4521 u39 39) u103 103),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6096,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3866,(R (R Z7412 u16 16) u80 80),Z314⟩,⟨(R u88 Z1228 88),(R Z4754 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1859,Z5338,Z1859,Z1859⟩,⟨(R u120 Z2773 120),Z6366,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z534,Z4100,(R Z7500 u64 64),Z534⟩,⟨Z1388,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1388,Z1388⟩,⟨Z2198,(R (R Z5513 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z6680,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z724,(R Z4280 u102 102),Z7770,Z724⟩,⟨(R u93 Z1486 93),Z5019,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5712,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z6872,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z894,Z4348,(R Z7832 u64 64),Z894⟩,⟨(R u29 Z1509 29),Z5071,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z175,Z3716,(R (R Z7197 u16 16) u80 80),Z175⟩,⟨Z1065,Z4584,Z1065,Z1065⟩,⟨Z1799,Z5208,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6224,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3984 u72 72),(R (R Z7447 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1307,(R (R Z4790 u72 72) u102 102),Z1307,Z1307⟩,⟨Z1943,(R (R Z5395 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u120 Z2880 120),Z6508,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z565,Z4151,Z7549,Z565⟩,⟨Z1416,Z4935,Z1416,Z1416⟩,⟨Z2239,(R (R Z5561 u39 39) u103 103),Z2239,Z2239⟩,⟨(R Z3183 u61 61),(R (R Z6779 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7009,(R u1 Z44 1)⟩,⟨Z959,(R Z4434 u102 102),Z959,Z959⟩,⟨(R u29 Z1564 29),Z5097,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,(R (R Z5972 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7307,(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),(R (R Z4627 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,(R (R Z5239 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2628,(R (R Z6298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7465 u16 16) u80 80),(R Z482 u42 42)⟩,⟨Z1344,(R Z4821 u72 72),Z1344,Z1344⟩,⟨(R Z2107 u42 42),Z5438,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z2950 60),Z6572,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z605,Z4190,(R Z7696 u64 64),Z605⟩,⟨(R u60 Z1433 60),Z4960,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2273,(R Z5619 u102 102),Z2273,Z2273⟩,⟨(R u120 Z3310 120),(R Z6805 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7073 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z997,(R (R Z4482 u39 39) u103 103),Z997,Z997⟩,⟨(R (R Z1629 u16 16) u64 64),Z5122,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6028 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3818,(R (R Z7398 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1164,(R Z4738 u72 72),Z1164,Z1164⟩,⟨Z1847,(R Z5280 u102 102),Z1847,Z1847⟩,⟨Z2743,(R (R Z6330 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u106 Z504 106),Z4078,(R (R Z7484 u16 16) u80 80),(R u106 Z504 106)⟩,⟨Z1360,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1360,Z1360⟩,⟨(R u106 Z2180 106),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3011 63),Z6632,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z671,Z4230,Z7741,Z671⟩,⟨(R Z1465 u124 124),Z4985,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),Z5667,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7128,(R u65 Z130 65)⟩,⟨(R u88 Z1022 88),Z4529,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5155,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3875,(R (R Z7417 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4758 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1863,Z5352,Z1863,Z1863⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4116,Z7516,Z544⟩,⟨Z1392,Z4907,Z1392,Z1392⟩,⟨Z2211,Z5526,Z2211,Z2211⟩,⟨(R u60 Z3062 60),Z6704,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4292,Z7780,(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z5720 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,(R (R Z6886 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33061 ok33061)
