import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 936825693676109836) (lf 57349)) (node (lf 53328528793625) (lf 105564056043584) (lf 15570108464) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 86868935426078) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990851) (lf 1008923970718318664) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3187075) (lf 747678904554356756) (lf 92919001325701)) (node (lf 11745452171) (lf 702645112269930520) (lf 130856380121176) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 116559507521614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 1044920335097200652) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980732527781374738436) (lf 918841536836894748) (lf 9076545764274534137878) (lf 83418980732527781374738436)) (node (lf 93091568025198314593222676) (lf 954846691403137048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 7527136368864564609070) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 138003205521456) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 107213927071788) (lf 14496235552) (lf 18143619751945)) (node (lf 864792845495992472) (lf 918820093407363100) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 7896071254737473241142) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 9076473698983914684424) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 954875276826345539) (lf 1108013059601662000) (lf 10773348927598900822020)) (node (lf 42336097181701) (lf 1134993975972691998) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 9298113888429124780108) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 107212852977692) (lf 936830091722620948) (lf 13758472331)) (node (lf 130303739076749) (lf 864783497632940056) (lf 9003083079038570184784) (lf 130303739076749)) (node (lf 53331750412361) (lf 7527055302971760164908) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877742) (lf 137998641790996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670533) (lf 783715955963707422) (lf 118757322850326) (lf 117108525670533)) (node (lf 65424767508503) (lf 711654508266242076) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621101206) (lf 954858786031042606) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958553) (lf 13154607172) (lf 958553) (lf 958553))) (node (node (lf 101715094462601) (lf 1008913530592428078) (lf 1099005860212703264) (lf 101715094462601)) (node (lf 1466539) (lf 1134992876461064220) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 100064014483510) (lf 16980386013) (lf 16980386013)) (node (lf 3375385) (lf 9127198728) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 6789140487533087719438) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 116555749425219) (lf 8781587028970692018232) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 819754099502661684) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 117656200593486) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 89620398850072) (lf 114359142055956) (lf 9961448981879698046982)) (node (lf 105015105872015) (lf 7084360455804573614104) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 918828887084433452) (lf 16309182611) (lf 16309182611)) (node (lf 62129722499121) (lf 16845553686) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546404981246148614) (lf 86868935335966) (lf 882795691481792544) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 92369446748188) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 864790092018352180) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703804) (lf 15973179502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269907) (lf 963869287243235380) (lf 134151425392676) (lf 1269907)) (node (lf 12953559213) (lf 783713201815928862) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 918839882334961728) (lf 6375989279) (lf 6375989279)) (node (lf 3277089) (lf 129751499767816) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 135249460641806) (lf 11208302727)) (node (lf 128105521160359) (lf 123153758814275) (lf 9076734940747651481668) (lf 128105521160359)) (node (lf 59928820162573) (lf 954868685393788992) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 123153758945376) (lf 16040943819) (lf 16040943819))) (node (node (lf 13959807116) (lf 92369916755996) (lf 82466593570838) (lf 13959807116)) (node (lf 3691421747) (lf 864774698855563288) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 963864886713696300) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 11007123492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7895918115861830975622) (lf 116559508168788) (lf 882806686598234144) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 819740901605031964) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 7896161325630509187124) (lf 680011) (lf 680011)) (node (lf 1024097) (lf 6789068426640514777096) (lf 1024097) (lf 1024097))) (node (node (lf 18144022421519) (lf 1135007172595253302) (lf 134151559610406) (lf 18144022421519)) (node (lf 4228243487) (lf 864777994706092062) (lf 4228243487) (lf 4228243487)) (node (lf 123709823844560) (lf 963875881829974080) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522863) (lf 8559928838321111941132) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560117989505461846028) (lf 1138821)) (node (lf 53330676293661) (lf 10939383880) (lf 16509747248) (lf 53330676293661)) (node (lf 12953567420) (lf 8265096195010743402526) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 123152819290184) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3416479) (lf 9932374036) (lf 9597722763)) (node (lf 26941055131685) (lf 6346391613663047041048) (lf 130857453863016) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 116559507750996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 698140415144149006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 1008895937198424092) (lf 1071939182068629526) (lf 99516071190675)) (node (lf 134702591025317) (lf 963853891597418520) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897046) (lf 864786793483468846) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1112522164304265398) (lf 130850138996784) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945329673) (lf 94568939651116) (lf 16375513120) (lf 48929945329673)) (node (lf 1007677) (lf 85770363322396) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 100060793208886) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 9127067656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 9003074034455920082956) (lf 2483101701)) (node (lf 125905692598437) (lf 1135019264605519939) (lf 107764488110136) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1008900885806055468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 963882478899740748) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472325) (lf 774708756306296856) (lf 1098959680723877908) (lf 13758472325)) (node (lf 1062952877763674252) (lf 92369178312728) (lf 9003056061838852423768) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 7822230229749414133804) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 1071941933398343700) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 819744752982736926) (lf 7969930271034297679894) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 9297870667660967264284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 1008901981559586862) (lf 5973401685) (lf 5973401685)) (node (lf 860217) (lf 1071964473856475204) (lf 860217) (lf 860217))) (node (node (lf 119307280490633) (lf 1135002771931029550) (lf 11006246948) (lf 119307280490633)) (node (lf 2056363) (lf 819747501761806366) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 963870383332311094) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1098953083654111240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 9529851918) (lf 13221666949)) (node (lf 100616656707719) (lf 117658683834454) (lf 8781695115361749106744) (lf 100616656707719)) (node (lf 57730333745161) (lf 1008905283852566580) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 138546921832526) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 1008895936929988632) (lf 134150351650836) (lf 11745222795)) (node (lf 1071952929991475342) (lf 810731503327019032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 1135001672419442732) (lf 46734814781461) (lf 46734814781461)) (node (lf 7583965233) (lf 137999849668640) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421443301511) (lf 89620801896478) (lf 91262686642208) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 774704906270769180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 954862082686779444) (lf 123159866687700) (lf 123159866687700)) (node (lf 8523800687) (lf 16510050422) (lf 8523800687) (lf 8523800687))) (node (node (lf 51129505521685) (lf 1135006073083625524) (lf 8707908128071660404772) (lf 51129505521685)) (node (lf 12685058205) (lf 7822230222052832739358) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 9298077853035035983936) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 8781587002582412951560) (lf 3260709) (lf 3260709)))) (node (node (node (lf 747680011046158471) (lf 3408225) (lf 8781695092272004923406) (lf 747680011046158471)) (node (lf 128104447385737) (lf 138551552344176) (lf 8707908145663846449220) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 105564391587904) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 10402988040) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 774704902311346204) (lf 972859988789952534) (lf 1543675923)) (node (lf 16308936883) (lf 1008889885857742872) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 94566456623148) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 882796796832153638) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551422750854) (lf 138549740724348) (lf 1044936275599491104) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 864776895597117468) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 963869283820683316) (lf 1827037) (lf 1827037)) (node (lf 925793) (lf 8707529810309797806088) (lf 925793) (lf 925793))) (node (node (lf 86441664369572614550798350) (lf 105557948653632) (lf 12348489776) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1135012667536048192) (lf 1892581) (lf 1892581)) (node (lf 3260721) (lf 738667307118886924) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 9076680866765797359628) (lf 1138823)) (node (lf 319523) (lf 117653516124227) (lf 1098992666072973360) (lf 319523)) (node (lf 565315) (lf 8265105202209998159902) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8456634440) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 1062930883167911956) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 711652309242986520) (lf 135255768875116) (lf 59926672416805)) (node (lf 12322848423588720623630) (lf 1135024765116842070) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69826572574767) (lf 882790748645785614) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 1134996726765027356) (lf 8560117995003019984918) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 83571340345368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 1135002771931070510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913337) (lf 135247849455643) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092911641) (lf 94568939765804) (lf 1071971067906097184) (lf 48932092911641)) (node (lf 1548467) (lf 954848891365916700) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1135007169977581622) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1062924286098145288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 9002677718788222386190) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 117653516173379) (lf 114361557975096) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 95668786495534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 112158642667596) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 810737553325326360) (lf 8707691946493453205524) (lf 95118293049477)) (node (lf 61026184060967) (lf 9297933715856727310360) (lf 9076870059731589120088) (lf 61026184060967)) (node (lf 15034097868) (lf 819749695013699628) (lf 15034097868) (lf 15034097868)) (node (lf 7584211025) (lf 738675561106538518) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309060) (lf 107212987498526) (lf 8781623039076013375510) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 810740302372831260) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 1135002772065714222) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040507) (lf 16846028880) (lf 1040507) (lf 1040507))) (node (node (lf 972861642219094152) (lf 864790088998453300) (lf 8707691955289546227748) (lf 972861642219094152)) (node (lf 4362575901) (lf 1134999475678314526) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1008906380545622070) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8781478916191355863048) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1107963581577953294) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 117658683949142) (lf 118760409858116) (lf 8486322024707362447522)) (node (lf 12101532535098593320968) (lf 100066833006646) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108541542568) (lf 1135023662652325972) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 783713206178758790) (lf 1134996726496591896) (lf 8560262109091584475156) (lf 783713206178758790)) (node (lf 62125695688749) (lf 7896026202248525037592) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 7896125292435443646508) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 107762541953056) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 95668787241006) (lf 107756703318048) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 810733699665920028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687640) (lf 98964502806580) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523849793) (lf 1071984265065775208) (lf 8523849793) (lf 8523849793))) (node (node (lf 85837127663780156267462668) (lf 100060390514742) (lf 972868784883105830) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 810734802801426462) (lf 16980091037) (lf 16980091037)) (node (lf 6510223393) (lf 105560633098304) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 8781623031379431981064) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 675621310113693716) (lf 9740205143286557491204)) (node (lf 8560118005452542083208) (lf 138549404876924) (lf 118761215164496) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 117659019165768) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 698139315498287116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 810737553593761820) (lf 1107967979624333334) (lf 12013723795)) (node (lf 1482805) (lf 918817892102406168) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 810743598894448686) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041811574325428) (lf 1071947981182058534) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301653) (lf 810742501865848876) (lf 1107986671322202144) (lf 31337759301653)) (node (lf 106115288719513) (lf 864776898818342940) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 9298167918430513791028) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 6051207670890045292552) (lf 3260675) (lf 3260675))) (node (node (lf 999886538786652302) (lf 105558351306816) (lf 1071957873766367280) (lf 999886538786652302)) (node (lf 12819226783) (lf 86868935376926) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 112157702848584) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 1062926485121400844) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 129751768203276) (lf 1204363)) (node (lf 1400995) (lf 10939777096) (lf 1071975465952673840) (lf 1400995)) (node (lf 1663171) (lf 1008893185466564638) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1135019264605536332) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 90169885884436) (lf 9887797112474035109892)) (node (lf 90673421238059478307651596) (lf 774711505085366296) (lf 8781695128555888640080) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 123156577632352) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 1071941932995690510) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 92369916772382) (lf 107762206408726) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 918829989951537198) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 1130522266074546232) (lf 7986815065) (lf 7986815065))) (node (node (lf 84628054252200188107210760) (lf 864786790463569966) (lf 1071975465952673824) (lf 84628054252200188107210760)) (node (lf 1564851) (lf 1008892085954936860) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 918834387998048310) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 8707601867903835865096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 78068547059726) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 138546787237955) (lf 130854232637496) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 1008901985317683246) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1135023662652096590) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 83567716098072) (lf 8560172037099036901396) (lf 1171471)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 9076870068527682142312) (lf 61026049777679)) (node (lf 14430150867) (lf 7527136367765052981292) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 828744803063103510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 89620801503262) (lf 9076843001849941131286) (lf 47830836387863)) (node (lf 101717107859607) (lf 954855490448949276) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 819754095744565300) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 15570264168) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 918833290969448500) (lf 118758262374436) (lf 237595)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1008911876090298432) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 9076680864566774104072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8781532962685419290638) (lf 2617368583)) (node (lf 101716168335525) (lf 123152819290179) (lf 134153572876356) (lf 101716168335525)) (node (lf 1053954476615417994) (lf 100066833449014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1135024762163953750) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 83571339976728) (lf 9076843000750429503508) (lf 14026907785)) (node (lf 1369155862660497452) (lf 864774696171208728) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400632852) (lf 954857686519414828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 127553751547936) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 11275624520) (lf 129749620228128) (lf 100615985488007)) (node (lf 3825655861) (lf 9297969746852769595420) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 918833288486420532) (lf 761931) (lf 761931)) (node (lf 8523751521) (lf 1130538762373087342) (lf 8523751521) (lf 8523751521))) (node (node (lf 990895282651873428) (lf 963870386754863158) (lf 114360350015526) (lf 990895282651873428)) (node (lf 8523358271) (lf 8264961087021922041886) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 954868681635692608) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8781713103371979554824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11342520455) (lf 3285391) (lf 8559964871516177481748) (lf 11342520455)) (node (lf 3154485291) (lf 756690509505986584) (lf 134154378182736) (lf 3154485291)) (node (lf 114912724033677) (lf 11275321416) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 882790748511567884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 864776894858919964) (lf 9076536757075279380502) (lf 29139004497941)) (node (lf 64324987297813) (lf 918817895323631640) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 819750797209681966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 107762541953072) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233367) (lf 107213927022636) (lf 1044942872669356064) (lf 48930482233367)) (node (lf 101716973658265) (lf 1134992876326420508) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 1135006070600597556) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 18144022470681) (lf 105560633008192) (lf 1071964470836232240) (lf 18144022470681)) (node (lf 35737953509409) (lf 918821192918990878) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892515) (lf 8456355912) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 8707601870102859120652) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155659) (lf 3522871) (lf 972854491231944716) (lf 155659)) (node (lf 53330676293663) (lf 105561572532288) (lf 15838576688) (lf 53330676293663)) (node (lf 106115624304824) (lf 1134993975838097438) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 117655261069384) (lf 1990819) (lf 1990819))) (node (node (lf 11342651529) (lf 3219847) (lf 81367081943060) (lf 11342651529)) (node (lf 15772016811) (lf 9297861658262689251352) (lf 134154915053656) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 11275206734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 1062934733606715404) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840614172431630340) (lf 85767142006812) (lf 828744798566744086) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 954846692342661144) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 864786791201767470) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 127553751547952) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338296188949) (lf 954857684640227372) (lf 15570108448) (lf 31338296188949)) (node (lf 833265998702641304) (lf 9298077833243826683932) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 864791191529979958) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 74770012176392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3408201) (lf 8707836057283482812428) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 1071986461069115440) (lf 88255274414894044026257412)) (node (lf 46734143692805) (lf 783720904437121068) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 954875279644983372) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 1044916484390125588) (lf 112710479093899)) (node (lf 846771849111306380) (lf 92369177870360) (lf 9076870055333542608976) (lf 846771849111306380)) (node (lf 62127843434569) (lf 783720900679024684) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 882790749048438804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 878297595452440606) (lf 127553416003606) (lf 117110136348821)) (node (lf 30239992635415) (lf 7822131141761518780444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 9298113871936450363438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958521) (lf 13154345028) (lf 958521) (lf 958521))) (node (node (lf 119307280507017) (lf 95668451278894) (lf 91270471270436) (lf 119307280507017)) (node (lf 1466523) (lf 774711505488019486) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 954863184077553718) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 1044909887320358920) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 90169483231246) (lf 11074117765)) (node (lf 100617059377319) (lf 1135023665269669972) (lf 8560262128882793775160) (lf 100617059377319)) (node (lf 57730333810761) (lf 864790095776448564) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 123153758814286) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105863866925062) (lf 954852741401444376) (lf 118757188632596) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 810731500642664472) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 954857684640268332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 1130538756467507222) (lf 7584161873) (lf 7584161873))) (node (node (lf 87421443301523) (lf 107212987826206) (lf 11006148640) (lf 87421443301523)) (node (lf 135802505322647) (lf 6420241642551826022428) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764505) (lf 9298023803242437673012) (lf 119311441764505) (lf 119311441764505)) (node (lf 1139548161054572732) (lf 16846274670) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 135250937036836) (lf 1269899)) (node (lf 12953559197) (lf 783713204097630238) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 7822338327135587500096) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 130851011411976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 8560262105793049591822) (lf 10134610055)) (node (lf 128104447402121) (lf 123158389571680) (lf 8560262135479863541828) (lf 128104447402121)) (node (lf 59928551661581) (lf 1008911880922333248) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1135030259856408672) (lf 15772246187) (lf 15772246187))) (node (node (lf 13959807112) (lf 92369446264860) (lf 828744798566613014) (lf 13959807112)) (node (lf 92487031301390908245950482) (lf 9298023787849274884120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 1008900882047959084) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461493) (lf 16845668388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551489900690) (lf 117659019796566) (lf 12348489760) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 819740902544556060) (lf 4362543157) (lf 4362543157)) (node (lf 1007699) (lf 8265096207105371308084) (lf 1007699) (lf 1007699)) (node (lf 1024065) (lf 81372987424776) (lf 1024065) (lf 1024065))) (node (node (lf 86440483642843358226989070) (lf 100066497904694) (lf 135251071254566) (lf 86440483642843358226989070)) (node (lf 8523341871) (lf 7527136360068471586846) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 1008911877164236864) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 666609712812425228) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 8707691942095406694412) (lf 1204357)) (node (lf 53330676293657) (lf 5235081283) (lf 1044949469739221040) (lf 53330676293657)) (node (lf 12953567416) (lf 954849989938020382) (lf 12953567416) (lf 12953567416)) (node (lf 7852597349) (lf 1135030259721961544) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3441021) (lf 936830091722489876) (lf 11476770955)) (node (lf 59926403964965) (lf 7084261376612771282968) (lf 134155988795496) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 1135023665605214292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 85221680873486) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235091) (lf 89620667564060) (lf 1107967979624464406) (lf 117108257235091)) (node (lf 134702591025301) (lf 1008889886931681304) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 864786794422992942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 138004682096688) (lf 974965) (lf 974965))) (node (node (lf 48932092846101) (lf 107213927350316) (lf 16509747232) (lf 48932092846101)) (node (lf 516147) (lf 7896161312436369653788) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 963870381587365942) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 936823494652723208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 9076870017950147264524) (lf 4630585349)) (node (lf 99517145063557) (lf 1135019269370642508) (lf 8560172056890246201400) (lf 99517145063557)) (node (lf 117111747289221) (lf 94569275195436) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1008918474234003532) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611119757) (lf 878296495538143256) (lf 101165002326036) (lf 11611119757)) (node (lf 1062952877763625100) (lf 7527046284777389129752) (lf 9076843038133824847960) (lf 1062952877763625100)) (node (lf 12396716473473078771788) (lf 810742498443296812) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584211049) (lf 1098963531162615828) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822230220957885309074) (lf 819741998096760862) (lf 8781587010278994346006) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 711654511487467548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 1008901982499110958) (lf 48934106603545) (lf 48934106603545)) (node (lf 729145) (lf 1130537660042870852) (lf 729145) (lf 729145))) (node (node (lf 119309428007061) (lf 95668451393582) (lf 972867685371478052) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 864783498035593246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 9298122883533751631926) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 101164197019656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 972855590743572494) (lf 13221798021)) (node (lf 127004935774343) (lf 117655261069379) (lf 8781713129760258621496) (lf 127004935774343)) (node (lf 12101532535098593321028) (lf 1135006073419169844) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13282160193960349040712) (lf 963886876006727764) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 89620399128600) (lf 135249863294996) (lf 10671480967)) (node (lf 1071961176664260750) (lf 9297969744653746339864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 94566456295468) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 10402267168) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 86869874860062) (lf 1071947978161569824) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638552) (lf 1008905279020531764) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 115457101795695841518534718) (lf 16846340214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85835946946058649289785356) (lf 98966986276916) (lf 9003074047650059616292) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 8264952079822667284510) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 918839885556187200) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 9076734907762302648328) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9076842997451894620174) (lf 1122313)) (node (lf 128105521160329) (lf 10939777136) (lf 9076843027138708570180) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 112161460944968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 16845438984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 878296495806578716) (lf 1044917583901622294) (lf 10134659219)) (node (lf 12282388627) (lf 83570400493592) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1135001672554086444) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 11141341222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 11275624574) (lf 1062950674377408544) (lf 1253401)) (node (lf 101717107974313) (lf 7822284264148849655836) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 9298122882434240004148) (lf 1810643) (lf 1810643)) (node (lf 925761) (lf 8781316786604770230280) (lf 925761) (lf 925761))) (node (node (lf 86441664369572064459407374) (lf 107215269199936) (lf 936849882931986480) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 864777997390446622) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 105561572900928) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 76969035431948) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 114358605185036) (lf 1204359)) (node (lf 417827) (lf 123158389325896) (lf 1107999865461932080) (lf 417827)) (node (lf 614467) (lf 963857189192777758) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 138546921832520) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3359103) (lf 1071938082556870676) (lf 1155085)) (node (lf 59926672416781) (lf 8264852997332330070040) (lf 135255903092846) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 117659019493462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 10403037198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86321931657349) (lf 1134992876326379548) (lf 8707691947592964833302) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 1134990677437808664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 95665967923246) (lf 135804250415315) (lf 135804250415315)) (node (lf 974953) (lf 138005219033136) (lf 974953) (lf 974953))) (node (node (lf 48932092846089) (lf 94566456254508) (lf 1098992666072973344) (lf 48932092846089)) (node (lf 1548459) (lf 963856089681149980) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 100064014434358) (lf 8389369941) (lf 8389369941)) (node (lf 3326223) (lf 1071931485487104008) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 7516831779) (lf 118759604551736) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 918829992770109486) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1135019264740130892) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 819744752580083736) (lf 8781478922788425629716) (lf 112710479093893)) (node (lf 61026184060943) (lf 774702707247513624) (lf 9076897081329353392216) (lf 61026184060943)) (node (lf 1728595) (lf 7896026213243641315372) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 747682760361295894) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 918823944785068062) (lf 9076770944255903072278) (lf 1237015)) (node (lf 105015777091751) (lf 819747501627588636) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 7084369478396991160372) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 14496784472) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 98966985834548) (lf 107763145932836) (lf 972878684850667668)) (node (lf 4094074925) (lf 92369580965918) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1135007169977909302) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 107761266884616) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 8560117990604973473806) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 117656200593475) (lf 127556503011396) (lf 8486285992611741450374)) (node (lf 1663051) (lf 963870387090407478) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 116556689178708) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9597722761) (lf 1134990677303123992) (lf 9002983966861419020308) (lf 9597722761)) (node (lf 62126769446959) (lf 8264961083723387158552) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 9298077842039919706156) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1269792) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 98967322124340) (lf 393248) (lf 118209782161559)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 123159866671256) (lf 7822338320538517733428) (lf 123159866671256) (lf 123159866671256)) (node (lf 1040497) (lf 1130537662727225452) (lf 1040497) (lf 1040497))) (node (node (lf 103914386137229) (lf 107214598111286) (lf 1107976775717486630) (lf 103914386137229)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 106389051217826615441096736) (lf 1135012667535769664) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260711) (lf 8707908112678497615880) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989885655097350) (lf 3342697) (lf 6789077440436839301140) (lf 1188989885655097350)) (node (lf 1044936279962468488) (lf 138546921832515) (lf 127557308317776) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 123156577386568) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630434348) (lf 85221546655756) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161207443) (lf 810733699330375708) (lf 6789140491931134230550) (lf 14161207443)) (node (lf 29140480991253) (lf 8265060162915189489688) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 819750794525327406) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1130537658029604902) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 819749701120606252) (lf 13153894432) (lf 48929945346069)) (node (lf 101717107875993) (lf 954848888547246108) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 1008905281033994292) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 675614714117668872) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 954868679756505152) (lf 1107986671322202160) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 1134993975838048286) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 1135019264605519944) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 6789140486433576091660) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 135249326424076) (lf 1335435)) (node (lf 1466531) (lf 8456306755) (lf 1062977062656868400) (lf 1466531)) (node (lf 1728707) (lf 1008893186406088734) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 112158642389068) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 8707601874500905631764) (lf 9887797121270128132100)) (node (lf 90673421238057828838834188) (lf 783718704340123672) (lf 9076843033735778336848) (lf 90673421238057828838834188)) (node (lf 44535523156041) (lf 138549740404848) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 1130534357884059662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 107213659291678) (lf 8560172038198548529174) (lf 117108257235077)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 963865983540903982) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986815033) (lf 1130534360702631992) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252200188107194376) (lf 95668450951214) (lf 1098997064119549984) (lf 84628054252200188107194376)) (node (lf 1564843) (lf 1008892086894460956) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 963870381587415094) (lf 8389369885) (lf 8389369885)) (node (lf 3162391) (lf 9002749773083725561864) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 9529720846) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 10939777102) (lf 135252279214136) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 95668786823214) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 116556688949326) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 107212584845336) (lf 8707745989688981749780) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 783709905562746904) (lf 9076897090125446414440) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 864785691690139692) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 1130504671606538262) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 9076870023447705403414) (lf 47832447000599)) (node (lf 135802102669479) (lf 963862689703706652) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 819754096684089396) (lf 5973385241) (lf 5973385241)) (node (lf 8389566573) (lf 16846225512) (lf 8389566573) (lf 8389566573))) (node (node (lf 253979) (lf 98966985883700) (lf 127554355527716) (lf 253979)) (node (lf 8389107757) (lf 774706004842872862) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 105560633049152) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 114358336749576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 118756785979406) (lf 2617434119)) (node (lf 92919941079177) (lf 123158389456992) (lf 135253084520516) (lf 92919941079177)) (node (lf 1679437) (lf 105564391145536) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 117656200806486) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 107212585287704) (lf 9003074038853966594068) (lf 9530605704)) (node (lf 1369155863667154990) (lf 864774696573861912) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974708232082422267924) (lf 9298113870836938735660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 130852286480416) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 13087604808) (lf 130849266073632) (lf 118208171532423)) (node (lf 35737953558553) (lf 810733703289798684) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 1008905279020580916) (lf 778323) (lf 778323)) (node (lf 8523751489) (lf 1130538762775740532) (lf 8523751489) (lf 8523751489))) (node (node (lf 990895282651873420) (lf 963877534855512118) (lf 118758396592166) (lf 990895282651873420)) (node (lf 4228309039) (lf 819742001116659742) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 9298113881832055013440) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408175) (lf 9003074032256896827400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 8707538824106122330132) (lf 92919001325703)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 135253889826896) (lf 11745468587)) (node (lf 130306155323533) (lf 112161461239884) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 10403020812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190542357) (lf 85766739353628) (lf 747680004737122326) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 1008889885857792024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 9297978763947629002798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975031351) (lf 138001863180336) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 1071964470836232224) (lf 31337759301641)) (node (lf 106115288604825) (lf 85770363273244) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 864791188845625398) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 8707538817509052563464) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 107215269527616) (lf 1107993268392067120) (lf 35736342749213)) (node (lf 4362543153) (lf 9298077834343338311710) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 116555749425224) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9002749775282748817420) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 1044912086343614476) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 107215269642304) (lf 15972810800) (lf 35736342732825)) (node (lf 106115624304824) (lf 86869874950174) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1135024762163740744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3375485) (lf 828743699054985236) (lf 756688309476966532)) (node (lf 8633859947400709554314) (lf 702645113209454616) (lf 135254426697816) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 138549740404814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1071941932861472780) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371454885892) (lf 954848888547205148) (lf 882787994900496406) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 8265105198911463276568) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 7822284274044454305838) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 138004279394352) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48930482233365) (lf 963864889196724268) (lf 15838576672) (lf 48930482233365)) (node (lf 864792845495894168) (lf 918820094346887196) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 864791192469504054) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 828737101985218568) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3424585) (lf 8707908114877520871436) (lf 872488965)) (node (lf 99517413531813) (lf 112157702848579) (lf 1108016358136594480) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 864785697729937452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 963882477960216652) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246853) (lf 734173610880778264) (lf 1062930883168043028) (lf 10537246853)) (node (lf 1062952877763674276) (lf 92369178198040) (lf 8707908156658962727000) (lf 1062952877763674276)) (node (lf 62127843418185) (lf 810742495758942252) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 10403086356) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283269) (lf 810737553727979550) (lf 129752439291926) (lf 117110136283269)) (node (lf 65424633258023) (lf 7895918118056491204636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 963865985285799982) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 16845930564) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 107214061568046) (lf 9076545771971115532324) (lf 119309428007063)) (node (lf 2056371) (lf 783718704742776862) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 9298113876334496874550) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 1062924286098276360) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 7969741115451901263886) (lf 13221601413)) (node (lf 96218610196615) (lf 116559172321364) (lf 8781623057767711047736) (lf 96218610196615)) (node (lf 48933703852041) (lf 98967321378868) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365787996326) (lf 138546787516494) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9961593105864873598982) (lf 954846689523949592) (lf 127553281785876) (lf 9961593105864873598982)) (node (lf 855780147877691534) (lf 810731501045317656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1008900880974020652) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 90170355646496) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615582834835) (lf 1134996726899245086) (lf 1062939679260966944) (lf 100615582834835)) (node (lf 135801968320663) (lf 7527046286976412385308) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 864790092957876276) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548160517701820) (lf 16375832692) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 98966986162228) (lf 8707836070477622345764) (lf 1286173)) (node (lf 16980123837) (lf 783713205037154334) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 7896125303430559924288) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 134149546344456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8781623034677966864398) (lf 11208351879)) (node (lf 101716168319113) (lf 138549404860528) (lf 8707836088069808390212) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 105564391473216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 138546921832560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13959790728) (lf 107213659275292) (lf 882787994900365334) (lf 13959790728)) (node (lf 12282405043) (lf 864774699795087384) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1008900882987483180) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 1062939682415673380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026202252887867526) (lf 123156577935456) (lf 936849882931986464) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 864776895194464284) (lf 3825639449) (lf 3825639449)) (node (lf 679963) (lf 9298113875234985246772) (lf 679963) (lf 679963)) (node (lf 8389533761) (lf 7969660047360073564168) (lf 8389533761) (lf 8389533761))) (node (node (lf 86441664234464075638292494) (lf 100064014393398) (lf 8781623047872106397734) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 864777995108745246) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 9298167925027583557696) (lf 827459) (lf 827459)) (node (lf 3211569) (lf 666609713886167052) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 7969876222341210996748) (lf 1335429)) (node (lf 10625756967207516225560) (lf 13086867528) (lf 1062963868517138480) (lf 10625756967207516225560)) (node (lf 12953551032) (lf 9298113863140357341214) (lf 12953551032) (lf 12953551032)) (node (lf 7047258181) (lf 123153758814280) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3473789) (lf 972858889278324756) (lf 13624254603)) (node (lf 33538393350181) (lf 711652308840333336) (lf 135255500439656) (lf 33538393350181)) (node (lf 61028331806735) (lf 116559507865684) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 738675560569667598) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 85769423708188) (lf 101165136543766) (lf 99516339626131)) (node (lf 134702322458773) (lf 1008889887871205400) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788950) (lf 1008901980485648430) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913385) (lf 134150821412912) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188937) (lf 1135001675037114412) (lf 1044949469739221024) (lf 31338296188937)) (node (lf 94905178124558540946620442) (lf 954848890426392604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1008906378532159542) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 972852292208558088) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 666610812324053006) (lf 1409392645)) (node (lf 125906229469349) (lf 112161125810252) (lf 9002893914660080746552) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 1135001675372658732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 1008918475173527628) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758603405) (lf 783715955561054232) (lf 7969822183543728963604) (lf 13758603405)) (node (lf 1433647) (lf 8264916047727113371672) (lf 8781713147352444665944) (lf 1433647)) (node (lf 12396716473473078755400) (lf 9297969755648862617644) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 85222217744406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230218758660702340) (lf 864777994370547742) (lf 9076734915458884042774) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 774711505353801756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1135002771931398190) (lf 53332287348761) (lf 53332287348761)) (node (lf 7047159865) (lf 1107993270875504708) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007049) (lf 95665967882286) (lf 1098968476816900132) (lf 119309428007049)) (node (lf 1548349) (lf 92369580523550) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 963870384271835190) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 7969822176946659196936) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 1044913185855242254) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 1135024764781297750) (lf 9076870042139403075640) (lf 100617059360903)) (node (lf 12101460473106039078920) (lf 98967321821236) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638249700) (lf 9298167936022699835476) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222791) (lf 83570400452632) (lf 8560226080294565445652) (lf 11745222791)) (node (lf 1071961176664227982) (lf 810731504266543128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 918828887218683948) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 101165472088096) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 94569275613228) (lf 1098969576328445984) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 783712104586002460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638552) (lf 98963563282484) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1040509) (lf 1130537660848177232) (lf 1040509) (lf 1040509))) (node (node (lf 85837127663781805736280084) (lf 98964502765620) (lf 828753594659766310) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 810734801861902366) (lf 12684992669) (lf 12684992669)) (node (lf 6510321753) (lf 954868679756595264) (lf 6510321753) (lf 6510321753)) (node (lf 3162407) (lf 8560262102494514708488) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496369373188) (lf 3178857) (lf 8781713106670514438158) (lf 1188963496369373188)) (node (lf 828755251310133384) (lf 8456634435) (lf 9003074065242245660740) (lf 828755251310133384)) (node (lf 100344827939109294114897932) (lf 11274928200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1130537656016338952) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 1062931982679539734) (lf 12013707411)) (node (lf 16308953267) (lf 1134990677303164952) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 8264952088618760306734) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513849524) (lf 16845684774) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18143619768341) (lf 783720904101576748) (lf 1071957873766367264) (lf 18143619768341)) (node (lf 101717107974297) (lf 7896071240443822080028) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 963869284760207412) (lf 1810635) (lf 1810635)) (node (lf 794689) (lf 9002677715489687502856) (lf 794689) (lf 794689))) (node (node (lf 105014031999119) (lf 918839882200670272) (lf 1044936275599491120) (lf 105014031999119)) (node (lf 12819292335) (lf 864777998329970718) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1135012667670364224) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 9395503116) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 118756651761676) (lf 1335431)) (node (lf 1351843) (lf 13087146056) (lf 1044953867785797680) (lf 1351843)) (node (lf 680003) (lf 9298122870339612098590) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1008918473160114252) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3383707) (lf 1098959680723746836) (lf 42334217805837)) (node (lf 59926403915789) (lf 711652311524687896) (lf 135256305746036) (lf 59926403915789)) (node (lf 12322920488879407095822) (lf 123156577517664) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826438094895) (lf 16845488142) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339658901) (lf 89620667678748) (lf 8781478923887937257494) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 756691609286066204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 918829986730311726) (lf 119311441748119) (lf 119311441748119)) (node (lf 974937) (lf 12349300792) (lf 974937) (lf 974937))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 1044953867785797664) (lf 84628054252200188107210772)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 7822338321638029361206) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 1098953083653980168) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 738668406630514702) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 10939662414) (lf 127555697705016) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 95668786544686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 963886874261880910) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 864774695835664408) (lf 107762072190996) (lf 112711552966797)) (node (lf 25841409253391) (lf 783709902878392344) (lf 8781713156148537688168) (lf 25841409253391)) (node (lf 5839167571) (lf 819749697698054188) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 85222217875478) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17044108140563) (lf 918821190502998046) (lf 8707908120375079010326) (lf 17044108140563)) (node (lf 105015777091735) (lf 864783497901375516) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 7896026217641687826484) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 16846094424) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 98960878886964) (lf 9002893903664964468772) (lf 972878684850667656)) (node (lf 4094074909) (lf 6641602572536254922782) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 100064014762038) (lf 8523620447) (lf 8523620447)) (node (lf 3408159) (lf 7674728314962298044424) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 107761669537806) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 117660831432790) (lf 129755526299716) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 1008906383364194358) (lf 5302231115) (lf 5302231115)) (node (lf 15638249640) (lf 9298167937122211463254) (lf 15638249640) (lf 15638249640))) (node (node (lf 14026924173) (lf 1135014318682636312) (lf 8781695095570539806740) (lf 14026924173)) (node (lf 62126769446957) (lf 819738702581776408) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 918828890439909420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 2056224) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 100066833752118) (lf 114354578391072) (lf 100615985488019)) (node (lf 35737953558581) (lf 7896017197248293535772) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 918833287546896436) (lf 778333) (lf 778333)) (node (lf 1040481) (lf 1108016358136594459) (lf 1040481) (lf 1040481))) (node (node (lf 846763051944411276) (lf 100066497511478) (lf 7969822193439333613606) (lf 846763051944411276)) (node (lf 4362592303) (lf 819741998432305182) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179345) (lf 105561572622400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 8781695088973470040072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885655097348) (lf 3195245) (lf 82473304375316) (lf 1188989885655097348)) (node (lf 1044936279962452104) (lf 138551552360572) (lf 129756331606096) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 11275206728) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623227781164) (lf 738675560435449868) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7748434236364146507923) (lf 819744752848519196) (lf 90170020102166) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 918817894384107544) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 7896026214343152943150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800663) (lf 1130538757541249062) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768329) (lf 878307491996762156) (lf 936856480001851424) (lf 18143619768329)) (node (lf 106115288703145) (lf 1008892084880998428) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 1135006070466281524) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 6789077433839769534472) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 963875879145463872) (lf 13153894448) (lf 999903581552459918)) (node (lf 1581121) (lf 86869874901022) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 112158642372680) (lf 1990887) (lf 1990887)) (node (lf 3473717) (lf 90169349013516) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 8707800028486463782924) (lf 1335443)) (node (lf 1351717) (lf 13087260744) (lf 1071984262045827120) (lf 1351717)) (node (lf 1613893) (lf 1134993975838375966) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 7896161338824648720460) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 3506559) (lf 9002749779680795328532) (lf 10537246859)) (node (lf 130303739125925) (lf 810740302104395800) (lf 8781713142954398154832) (lf 130303739125925)) (node (lf 53331750412365) (lf 11275321456) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040935598) (lf 738675560972320788) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136316053) (lf 774708756708950046) (lf 9076680872263355498518) (lf 117110136316053)) (node (lf 31339772698647) (lf 711654507863588892) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176150) (lf 1008901980485697582) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986683961) (lf 1130537659237564472) (lf 7986683961) (lf 7986683961))) (node (node (lf 84122774184073) (lf 95662344003630) (lf 1062977062656868384) (lf 84122774184073)) (node (lf 1564827) (lf 1134992876326748188) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1008906378532208694) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 91268592222216) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 1071934784021987342) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 8456355907) (lf 8560226100085774745656) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 1135002774884286510) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 117655261069390) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750407) (lf 918817891968114712) (lf 9002893894868871446548) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 783709906502271000) (lf 9003083094431732973676) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 864785693971841068) (lf 16309215443) (lf 16309215443)) (node (lf 7584194641) (lf 882790749182656534) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 9076897045045469675542) (lf 47832447049751)) (node (lf 135802102669463) (lf 92369446633500) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 7527136372163099492404) (lf 6510288921) (lf 6510288921)) (node (lf 114852565098911132447113276) (lf 15838961772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 954862087988478004) (lf 129753378816036) (lf 1286299)) (node (lf 8389107741) (lf 9297933719155262193694) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1135012667535720512) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 118756383326216) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 127552879132686) (lf 9597689991)) (node (lf 128104447402149) (lf 1135030262339436640) (lf 8560226106682844512324) (lf 128104447402149)) (node (lf 59928820162629) (lf 918839888374759488) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1135024762298269782) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358739894408) (lf 734173611149213724) (lf 9076870022348193775636) (lf 114358739894408)) (node (lf 1369155863667154988) (lf 7822284261949826400280) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762974726248130400518164) (lf 963864885774172204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 747687708499165220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 112161461657676) (lf 134148203610144) (lf 118209782210711)) (node (lf 4362543159) (lf 7822239228152575868956) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 98963563331636) (lf 1007711) (lf 1007711)) (node (lf 8523620417) (lf 5534689829625983565832) (lf 8523620417) (lf 8523620417))) (node (node (lf 8117414155484147122316) (lf 1008906383028650038) (lf 127554489745446) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 9297978755151535980574) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 954868682575216704) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 9003083039456151584776) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 9002686729286012026900) (lf 10268778629)) (node (lf 11611234443) (lf 702645109585575960) (lf 127557845188696) (lf 11611234443)) (node (lf 130306960629957) (lf 1135019267558703180) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 16845471756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 107212853280796) (lf 6789149499130388987926) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 83570400542744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 819750798149206062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 1269808) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346057) (lf 918841537910636588) (lf 1098986069003108384) (lf 48929945346057)) (node (lf 7084382990303170461848) (lf 918820091125661724) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056403) (lf 7527136373262611120182) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 8781325793804024987656) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793629) (lf 1135012670153392192) (lf 13959299120) (lf 53328528793629)) (node (lf 4362543137) (lf 918821193858514974) (lf 4362543137) (lf 4362543137)) (node (lf 1925315) (lf 1135023662652096584) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 828739301008605196) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 1098955282677366796) (lf 1106053)) (node (lf 53328528777241) (lf 112155286896707) (lf 16375513136) (lf 53328528777241)) (node (lf 106115624304824) (lf 7896161313535881281566) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 117656200593480) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3391869) (lf 882786895388737556) (lf 1006739467)) (node (lf 1417261) (lf 756691609017630744) (lf 129757942218856) (lf 1417261)) (node (lf 8707854109071898132620) (lf 11275321422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 1130537656284774412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321931657363) (lf 963856087936163868) (lf 1044917583901753366) (lf 86321931657363)) (node (lf 101716973625493) (lf 963853890657894424) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 8265006131814288850990) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805122822326) (lf 130852286480432) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31337759285257) (lf 1008900885470511148) (lf 15972810784) (lf 31337759285257)) (node (lf 864792845361676440) (lf 85769423798300) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 918834384642572342) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 882780298318970888) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 9076842996352382992396) (lf 1409359877)) (node (lf 95119098552453) (lf 112163273179212) (lf 1108019656671526960) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 918828893258481708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9298122895628379537484) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988677) (lf 92369916723224) (lf 1071938082557001748) (lf 11610988677)) (node (lf 1062944631225090188) (lf 1134999475275661336) (lf 8781695132953935151192) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 7527082324569524437036) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 16845537300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6641530511650192507012) (lf 810734798842003486) (lf 135249997512726) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 711654510547943452) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 963865986225324078) (lf 48934106603593) (lf 48934106603593)) (node (lf 860249) (lf 936856485035114564) (lf 860249) (lf 860249))) (node (node (lf 101715094446217) (lf 1135002774548742190) (lf 828752495148138532) (lf 101715094446217)) (node (lf 1400987) (lf 810740302507048990) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 8265105215404137693238) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 1071931485487235080) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 828740400520232974) (lf 11074183301)) (node (lf 127005338443943) (lf 116556688949315) (lf 9076770962947600744504) (lf 127005338443943)) (node (lf 57729796874249) (lf 954862088324022324) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8456634446) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 963859940656201752) (lf 129752305074196) (lf 10671480971)) (node (lf 1071961176664260774) (lf 8264952076524132401176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 94565516771372) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 91269867290656) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879251) (lf 1134993975838007326) (lf 1098968476816801824) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 774704905331245084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 918833285130944564) (lf 123709622493337) (lf 123709622493337)) (node (lf 9335178535360133824700) (lf 16846323828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888187405) (lf 98963563241524) (lf 9002983975657512042532) (lf 18143888187405)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 918839884616663104) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 135249057988616) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 8707908115977032499214) (lf 11208417415)) (node (lf 128105521160357) (lf 138546787516483) (lf 9076770969544670511172) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 1135012670488936512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 85221278220296) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 774708756574732316) (lf 10066591766) (lf 1204243)) (node (lf 12148170899) (lf 954846689523990552) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 1135001672419770412) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 1098968479434702884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551489900678) (lf 11275624560) (lf 972878680487821344) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 7527136358968959959068) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 954862085505450036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389402689) (lf 8559955857719852957704) (lf 8389402689) (lf 8389402689))) (node (node (lf 86441664369572614550798358) (lf 107214598553654) (lf 882806686598234160) (lf 86441664369572614550798358)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1008911878103760960) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 8707529812508821061644) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8560172032700990390284) (lf 1597573)) (node (lf 303139) (lf 116561319460936) (lf 1071971067906097200) (lf 303139)) (node (lf 1597507) (lf 954849990877544478) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 138546787516488) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3506557) (lf 1044916484389994516) (lf 13624270987)) (node (lf 26941055082509) (lf 7526983234382605828120) (lf 130857722298476) (lf 26941055082509)) (node (lf 12322920488879407095882) (lf 117659019378774) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 69826572574799) (lf 747682759824424974) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 107212853608476) (lf 7969822184643240591382) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 1134990677303492632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856315822102) (lf 95665028399150) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986913369) (lf 138005084799024) (lf 7986913369) (lf 7986913369))) (node (node (lf 48930482233353) (lf 1135014320024813612) (lf 1062963868517138464) (lf 48930482233353)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 100063074910262) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1044909887320227848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 8559955861018387841038) (lf 2483134469)) (node (lf 99517413499013) (lf 112158642372675) (lf 9076680890955053170744) (lf 99517413499013)) (node (lf 954875284410613892) (lf 864786797241565230) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1135019264605814860) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 878297595049787416) (lf 8560117993903508357140) (lf 13758734477)) (node (lf 26941189316623) (lf 774702706307989528) (lf 9003074076237361938520) (lf 26941189316623)) (node (lf 15101206733) (lf 7084369473998944649260) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 82471626735638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 86866250981406) (lf 8560262110191096102934) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 783718704608559132) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 95665968250926) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 13959913552) (lf 1024123) (lf 1024123))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 101166076067876) (lf 828746454143238280)) (node (lf 4362575917) (lf 92369580851230) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 1008906379606097974) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 8707691939896383438856) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1071934784022118414) (lf 1105927)) (node (lf 6715398561535624495238) (lf 1135024762163740739) (lf 114362363281476) (lf 6715398561535624495238)) (node (lf 12101532535098123517960) (lf 864791195288076342) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108541542568) (lf 1008922873220038740) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745353871) (lf 107212585173016) (lf 9002947938064399990804) (lf 11745353871)) (node (lf 35737416622125) (lf 7084369463003828371480) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 7822338316140471222316) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 107756703186971) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 107213927809068) (lf 101158828245024) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647448) (lf 1135006070465953844) (lf 119311374647448) (lf 119311374647448)) (node (lf 8523849841) (lf 1130538760896692312) (lf 8523849841) (lf 8523849841))) (node (node (lf 85837127663781805736280076) (lf 864791188510081078) (lf 11140464678) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 9297969747952281223198) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1008911876090347584) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8707836055084459556872) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 9076870019049658892302) (lf 1188989884648439812)) (node (lf 1044928033423917192) (lf 13087260784) (lf 9076870048736472842308) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 116559507521608) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 698136016963354636) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 1071939182068498454) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 83571340017688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 810743597954924590) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 1044926383417786406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13745439023113) (lf 878297596391964716) (lf 1098979471933243424) (lf 13745439023113)) (node (lf 106115288719529) (lf 864776897878818844) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 1008905280094470196) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 675614713043927048) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 918841539252813888) (lf 1062950674377408560) (lf 855771350710796430)) (node (lf 12819292319) (lf 963857187447832606) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 954875276826345544) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 1044912086343483404) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 127552744914956) (lf 1597575)) (node (lf 1368227) (lf 138546787188803) (lf 1062968266563715120) (lf 1368227)) (node (lf 1614019) (lf 963857190132301854) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 112157702864972) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 738671705970737172) (lf 9887652997285959254020)) (node (lf 90673421238059478307651620) (lf 711652312464211992) (lf 8707908152260916215888) (lf 90673421238059478307651620)) (node (lf 12322920488879339945998) (lf 1135030262674980960) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040935654) (lf 1044920335231418382) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525703317) (lf 85770363232284) (lf 9076626829067826954262) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 918829989012013102) (lf 122610110881943) (lf 122610110881943)) (node (lf 974905) (lf 16845832248) (lf 974905) (lf 974905))) (node (node (lf 84628054252196339615170568) (lf 819750800632234030) (lf 1062968266563715104) (lf 84628054252196339615170568)) (node (lf 2056381) (lf 963856090620674076) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 918834387058524214) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 90169080578056) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 747675606019473422) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 7516831811) (lf 129754720993336) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 963865989043896366) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 116555749425230) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 878307490654584856) (lf 7969876226739257507860) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 7527055291976643887128) (lf 9003083092232709718120) (lf 61026049810447)) (node (lf 7718215763) (lf 819749698637578284) (lf 7718215763) (lf 7718215763)) (node (lf 7584194665) (lf 82471626866710) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650343447) (lf 918841536971112478) (lf 8781695096670051434518) (lf 30238650343447)) (node (lf 135802505339063) (lf 92369446305820) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 8264961099116549947444) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 15570526312) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850651272) (lf 107214463893556) (lf 114360215797796) (lf 972878684850651272)) (node (lf 8389107765) (lf 7084324430306089467934) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1135007170112225334) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 8707745983091911983112) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 8560172033800502018062) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 123156241973344) (lf 130855037943876) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 100066833334326) (lf 13758980235) (lf 13758980235)) (node (lf 15638233256) (lf 1008923972731666518) (lf 15638233256) (lf 15638233256))) (node (node (lf 14026924169) (lf 89620399243288) (lf 9003056024455457079316) (lf 14026924169)) (node (lf 1369129474381430828) (lf 819738703521300504) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762089264516544363790356) (lf 94565516820524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 114359611818016) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 107215269986368) (lf 127550328537120) (lf 118208171532435)) (node (lf 31339772813337) (lf 810733702350274588) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 9298077846437966217268) (lf 761939) (lf 761939)) (node (lf 1040449) (lf 1108016360619688046) (lf 1040449) (lf 1040449))) (node (node (lf 990878240020267148) (lf 954863182198366262) (lf 8781478932684030279718) (lf 990878240020267148)) (node (lf 4362592287) (lf 7896026205547059920926) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961617) (lf 7896161332227578953792) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 9076842994153359736840) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10268778631) (lf 3244397) (lf 7969669061156398088212) (lf 10268778631)) (node (lf 1400875) (lf 5829873772398985314328) (lf 130855843250256) (lf 1400875)) (node (lf 130306155323589) (lf 138549740404808) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 747682759690207244) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 819740898585133084) (lf 9002749780780306956310) (lf 1220629)) (node (lf 64325255864341) (lf 9298077831044803428376) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 8264961095818015064110) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 138001057775664) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338296188951) (lf 94568939323436) (lf 972885277557686304) (lf 31338296188951)) (node (lf 106115288703129) (lf 85769423749148) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 98964503134260) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 82472499068936) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 105564055928896) (lf 1044942872669356080) (lf 8191210140077751713934)) (node (lf 4362592289) (lf 7822338308443889827870) (lf 4362592289) (lf 4362592289)) (node (lf 1892547) (lf 7516831816) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 7969732107153134878732) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 8781587004781436207116) (lf 1597587)) (node (lf 10773348923200854310916) (lf 112155421147203) (lf 1099005860212703280) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 86869875228702) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 954875278705459276) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 3539327) (lf 9002758786880050085908) (lf 11610988683)) (node (lf 130303739125901) (lf 819747501359153176) (lf 9003074071839315427408) (lf 130303739125901)) (node (lf 62127843434573) (lf 138549740421244) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040902830) (lf 85222083657748) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339626117) (lf 878296495940796446) (lf 114359276273686) (lf 99516339626117)) (node (lf 65424767508519) (lf 7526983236581629083676) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270019068054) (lf 95665028448302) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958569) (lf 1130538758749208632) (lf 958569) (lf 958569))) (node (node (lf 101715094462613) (lf 918841538044854318) (lf 1071984262045827104) (lf 101715094462613)) (node (lf 2056383) (lf 85770363600924) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 100063074959414) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 828737101985349640) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 738668407435853838) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1008922875703066708) (lf 8707800052675719594040) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 95668786937902) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1135024762163740750) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 918841536568459288) (lf 9076680871163843870740) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 6715425574329711493144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 864785694911365164) (lf 14430134419) (lf 14430134419)) (node (lf 7584194609) (lf 10403102742) (lf 7584194609) (lf 7584194609))) (node (node (lf 84022336846697872777953286) (lf 89620801781790) (lf 90163174998048) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 1134999475544096796) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 7822284277342989189172) (lf 5973286937) (lf 5973286937)) (node (lf 1139548161054703836) (lf 16846258284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302683) (lf 954862082686738484) (lf 130852890460196) (lf 1302683)) (node (lf 12953559221) (lf 7084333437505344225310) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 105561572573248) (lf 8523604047) (lf 8523604047)) (node (lf 3178785) (lf 127552476479496) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 129751902421006) (lf 10134560903)) (node (lf 101716168335497) (lf 123156242088032) (lf 8781587035567761784900) (lf 101716168335497)) (node (lf 44535388872717) (lf 105564391194688) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1135030259722092640) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358739894408) (lf 711654507528044572) (lf 738672804677025814) (lf 114358739894408)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 9298122878036193493036) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 882795697320525860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 112163273637964) (lf 135247849455648) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 7896026204447548293148) (lf 3825655833) (lf 3825655833)) (node (lf 778267) (lf 98964502855732) (lf 778267) (lf 778267)) (node (lf 1024113) (lf 666607513789169672) (lf 1024113) (lf 1024113))) (node (node (lf 1302559) (lf 100063074869302) (lf 129753513033766) (lf 1302559)) (node (lf 8523341879) (lf 819742002056183838) (lf 8523341879) (lf 8523341879)) (node (lf 123709958062288) (lf 963875880890449984) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506479) (lf 9076870015751124008968) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11342520453) (lf 3449251) (lf 738671705165398036) (lf 11342520453)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 129756868477016) (lf 15772000427)) (node (lf 130305886822541) (lf 112161461354572) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 936833944040112140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 918820090991370268) (lf 91269531746326) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 83571340066840) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 864786790799114286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259798) (lf 2056240) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48932092846103) (lf 94568939372588) (lf 13959299104) (lf 48932092846103)) (node (lf 864792845495992488) (lf 7822338307344378200092) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 7822284278442500816950) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 9002686722688942260232) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749209) (lf 1135012667535679552) (lf 14496235568) (lf 35736342749209)) (node (lf 4362477601) (lf 1008893184392675358) (lf 4362477601) (lf 4362477601)) (node (lf 1925283) (lf 116556688949320) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 9395634188) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p32111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a49fcc03b01094f2e30f93ca8f9b1f34440877f00d9000e001813ea79713b49e54805912a20141c64ab5951a4fe455a53c784224f1a9fdc6cb0dfd4fe61f881eea7ef186c03a53f585ee134c08144ff833a021227dc4fb0ad613fa9f9c5c70bb9040601880e9099a071c0804433882e10ca9f8c5a903ad4fbe11f82db26ef4ddc3e653ed87260b129f5c63d04c64f623cdc8810f354f7620b93dca7d3146419e8162a7cf0c2c27786ee8c6f084431b53e58cb219c29f1c4bb0b094f862fb85f900414f7602293dca7bf1b3c1d553dd88fe10c29edc5750bb9095610b8254a7b3187c32953d7803202da9c6c21100aa18de31b938c80eb196c342407380e6000403a53d58cb61a6a9e9c6390d354f461438684a79f024c07253cb882e4f2a9dfd3bf0d014f360e9812ea797012421953c9882e187c21953c7855e08fa9b1c04126c54f160038013278713bc185812c8a2f15d424045158a2e14542c253c1856208fa9dfc5fb0dd1148620886150996109a28fc51f0ae614829dec4cd084d4eee31484eb26e54b4620b92d08f3f0c9c3cf478590ca1e129dcc1a3069f017c042434d869a0e641a753b78c3a194a3cfc2110f3d4ed610882af047e03043c8c7d110fa1e429d9c00b000e057a3e9c00702c11e7e319805b0481050610880e902e20c74120814106331f4c43c879e862b0c641c88314a76316742e285d88ecf187c326475da7621d9c3ae8c9ea763325c3a88c98a75f059c842818922cd059e0c381932119058e0b3801302c51bc6378908d22ce05c487446f18de242140bf90708de3062c0b990e28ddb03ac093468b8de217b437640a38032028c96c46878d1617ac34347d990f61f626edc6d70db2376a9d6c27905794eae3168238866f1b2c37541f5872a0e3c2e381f486630cdc19883aa84af0fbc1f88256a7530fb41a353a78c0600829d2c0eb02c14e8e2f58698a74320ac444883490e7203c439421f841e00bc14a821ea73f03ac0964707a6021bba381c7030bea1c1a907d20d241e1a8c905539d87d61022974c1bf25d216129c9c10f27254e6e10b93998c86095a571cae30e9a2b922f0c393073610222efc5e10ad2177a44fc89f101b0e34409880c8fff21fc3ff53978df21bd456b5395882e18a421a85a909e64afa9c9c5a9257d076e0de81daa723086413e8020a71f4b041bd8126a71b0c7c120538b87d2100a9c4c2e507554e1e1ca83a705454e1610b86410c094e0e34f877ea70303cc28a84c2a6ff0e542c2537d89be4dca9bdc06f0f8b1f1444187808fcf21f43f353798c9608fc34f886ca6ef22043f15375888e39aa422c87f10894dce20b803f08654dc631c864ea627083c9898222884b1044212536f841e087a9b6cb65163a07fc53e5073830205d40c69072a6d718e432653678e6a4d9a9b4c4110c1a10e421253678d9a16129b2c6e50e854d8e0758128a5a70fbc969536183760f7409b81e6a6bf06ec1f080bf03d111b637086dd0c0907ce0df81f288d311a42ac846ca6bb142c9adc7750f6d37969ac8de71bc61d3c6f25359a6b239843a88e5ea6b31d6c3b28e628e8b16ac3a241318e661d0c3a286cb0c461812095c12b001604c2206c215007a18ac1848265046d102e206838f08154d5e024842ea6ab198422c47a590fe1e929a9c61f08594d46307821ea69f13bc2a644f189ca13c42c242ed85da0eaa9a6c01902c14d2e1e583cf04714d2620b82150096008274dc27b05451e5e44187969d333a6c74c8584a68f18b40258430903b219440e534591061f121aac35515394d0e07683aaa68303ac99fc047061a04b2048c1c301214cce00c81688f674ccc3d9533d89224b363bb87b890734b3441c533b8cb61a5a99cc64304a94cde10b8256a66b03ac0af5333912a219a090c121021e0082998c10b02360082997c5fb0dd54cb613d82ca83b316a40ec532b8b4a13da98bc1bd262d4ca61e184088f1721f43c55327878a102298ac1bd262920ce44a8832a64b206c3ccc8790f3121de43e8876a6471b2c37447f98b3e120a3bdc77b0ff14c862d0931f87964c763998744902f220c40b484d912a213298dc7a910d11dde3bb88388faf22243eb485590d621523bac77510a14c6642a886b10014c3e0de930ea62f16b498ac3c303b54c4e40e88650f954c463f9887f0f554c3e2d783d103b54c3632d8682a6171fcc43f888aa61309ec16353078c761932982c61d0dd617d432653038bd21c0232bc53b1bf5195632a85e90cad4c062fa85fb0d2d4bfe2f485eb0d2d4bf63bc888ea5f718fc38052f98782100a97bc3770f5d4bd610c821b07554bce13d82a8a5e30e4c16352ef8e660f3c33f8746a5db1c3c3869194902320443d4c8890f514bae11283c705454ba607981f28fe322243f852e78832106c2c252e585c20bf2971c529096a1362970c4b50a154b7e172827b078e0eaa96ec1b90b36073296dc3c9022a4afa3bec77d109a142a96cc1db03ae0f2409652d785c20cb296ac11d036d4b4e0df814b03e54b463148432a59f1f0c34fc8810f991a7634e85f30d3d1f863bd87e0a59b21ec44d47dd90f61f72965c0eb00414b260df81f4a58f12e427c48879112221a962c8950f654b0e44e87bb90d61eea449c89511254b061ba87af877e100a3bcc7790f5d407e80e90010d52407a0ecc1bd022e076295fc1bd03b1) (ReplayFast.packedGroup 6 0x43d48a185cf03c231cca178bac8f3b5094070479787de07ba18cc2e701e904fe0b5854b236e1f0444481a9035a508c82190f500ae450c0f091af0632098c030863d04aa4edc18d91b321324704074803505ee134c09f81030f2e1e7218cc889035a06a48d790f52086450c0f0805702d642648d180e9063a46a409f82af063208ea3e0c7c1208524e631d93fa8f8303849ee8417007246dc49c81a9034e450c43e91af0c3e10cc218810b010601dc05087c1042e008249cc0e10072152c8db8939035a4eec9ec861f08664df42a391430c3e43dc01c8431082e07840418077014202b432985f90c7200848df80f507220e6420181ef17ca2c841048bfea1ef43cc87b80830e22194c31d90f8a7b324e49dd81ad235e50a48dd52d985d603d249cc0e1082e00e42a591b7228606cc43e90f503c209ac30f8433086224e49ec91be9273169443e81b304d624e403b887d04d600e40509433004124e62fc8939276e4b640f85433897603d41c8839905d60b9c204837ea86315d42ec483d907a2062a17c5c703e150b67fa9143038e42622e7d1b90b9e450a8dfc48d237d50ae27992d0a7b318e49ec4ee39dc23b8c2c254298e4a47022a5c54b284f00e407046518c361942a11d1bb087246ca2a5c05f0a96508ca13826b235d508e02f854b2846509e04281a1235d50968db91bb2086468c8d488810c66502c34f886d0c964fac30491b327ba46f2a11c54b235e097c8db8881228646a482191bb234618cc02c82af28430ffc9f7540b80b2502aa08c633047d4fae306864aa7cb0b6c9bb823a8a97152c8a153c38c3619323c8c79104754d9622f9368958f1894218454ba36e152c9dc8ac70bbe0d4c8d491b907f2173c2058db8958f46dc43e888901c24f749f587c1911221f48d491a3208646f41fc82af00b21b049f7862f27b1152e02f854b01061f041a991a907f25042562c09d00411f061a991a923720fe40c893e48a971f0413191b700be21f40d18353235246ec1fc843923664eec8e0854b2786426418a818305ee102c560454ba3820d4c2a584ed21320c540c182f7158a128456347c180be1f040419364a83f0fe49f2541ba6021bfa9b2c35323520fe49b294118aa24f0c84c818327cb102c56c5365a36e4d948dc487fa5fe4daa3e0d1b700be020c07083532352468c82183f9055e01643e08551278642640c1887ea78703ac9d28165277b0fbc9dac5c7259121fe43f84a308162b8243fc40b15b51fa631c933a8f830fe444491b927ba173c0c891bd0d820b6c3f187e90d3e1f0411d887f04194de62d183c903b54d962e781910bbe2ba29a8c5a303ad030e0618791047d21f643e91b8a5b315cc27c48958c82094a444d1b9086e46ca440d1a90d8e46ea43fc1df0636058a002c799000921f622191ba90f74b9ca08487980b24ed2435c1bd25b12196319937890c706fc9de4101830a0402430c4172835217e0d593c290bb1aa49f24849841e4d420b3c18d02cd204e3999364839b06e40e641e38376078a0f4c1bb03d11cf6397873c8447083c1114221841e08820e7c1b9039d07460dc81d0839706e40e54429882210a20f5c1bb03d5079e0dd81e683cb06ec0f2423b842208ea11fc211047d08f6108823c8e971cc43a54811887a2042401c81310051ef640987bc8f63204c3d8480990d62022407c86b10911dc640787708f27203c3c9477390ca1dca3c6c8650f1920be43d882e904f21ec413482590fe20923f9c87f0fe5201e44488068fd722243f5482b911220aa405c89510151fee44a87fa8f8321e43e0483d90fa20f23b7c8810edd159e431856690b721742b3485990be159a405c8590acd20264308566900f216c2b3438d90120e323f6c80b07191fae403838c85c71fac17147718fda0b8a002c77100091dbe3b780048ee71dcc00253f1837a4fc29e2c1ab27894ec62a093b084af085c12b53ab842a4eaa10fc613043d4e0620d9380a6ab10649aa47458e661d129afc5c126bd4d5e20b9356a83b0fa497c534b842a4d2a9a9c41726a503d60e080f4850b08641424253842e094a22cc41908b107560de81d483af06f40eb41dd837a077211cc215047108de10a8236846708541194235842a08d2127c217049d10be20b842e886b105c21a46658e6e19923a1c7330e851d0639987408e7f1ccc39f42ef84360bba261c41b098508c610a823083e306fc0f841f7837e07da0f7c1bf03dd1d1e39987468863105c218442d882e10b21a2c06706894d1e20b9346a5df16ac977541b88f210c2a0cc4b90a350aae0a18020854f0a9c1c982aa902300d440854178cb61a029eec62527b94b7e1f692dea82b15ac28d541388ae121a197c32f07554de610882b10d5e4de299cc03f27710d1610b834526714ef610b825703dd094610b833b0c860942051c5ad0145210e44488429023104430693bc880320442005411a6ce161407984c2a81f03bc2c244278822109a120c21104814e660338217068a4e62038c027031201c29e0c2112781503628388518ace214443f885ca81718cc9e35409811a1612a03c60d0c621abc3254873877e10223c3c78710e6192aa02c6f715dd4fe60d393f8a807138c2c2414180b60502441c5a509f121d644188748f1f22043c753e58526184423193e4a8034ddc16c53e9834a4fa29ffc01901a14fbe10893eea7fb)) (q (ReplayFast.packedGroup 6 0x1e9c0e880f701f22c3c2a384f70ae6176a145c59d037244bc6d983df0e620ecc17087fb10162014259828b05fe151c2a0840b161e39641a986f702760cb217fc4f709ea03dc36981d126220bfa418c59d03720ecc8978db305c212bc4148831258a202c40287b1096609e40e88d2d01ee03e4587854709f213dc3148861086201f406d81b10172033c09981eb18395296a51948f294a52ae3a68d76a94b0eec337859708aa1264a5286d70e7a2234417846b012a52a63a68b9ea94f06e40dd8b26a94b0eec33785970932168c1e181db012611ac417888d0dae1cf2a51d48f095e12646fb8d5d1c8a0ecc2cb866f294638dc20f86db0e7a2234417846901265194a3154a3a25e523c72284af0d0e1674a5194938b8a524aa51cd9f1c8e19bc71e86fb29431c0c948549fa8421192447c5910766528433786db0e7a2234447882f0ef21194a4f841f16ed52862c88e0f173a107c04a949f291a119aa4fc3b30b220254a4ec0ff03a1526e06793b4a933151ca4bc59d0bb552561bd840aa92715042ed5491a59a07aa3f0c7e11075523e673874d19d1523641787aca91700f4042548790aa2272552cc2b18f62a94337919703f22cf2957cc2b191219bc36a92aea25f0f9c204840b078a0dbca435063a0c646540f0912ea91330743a68c1ea90f32743a68c9aa90b11642c25483911a20bc23554818156076aa3fc7a90f4551f6151827f0d0151ee27c84f528f3012456346578cae2bac29b8b008caf14fc32b50b7a2ee071c85b54778c461baca3ac5fb0d0151ce1f387af86d21ebaa38c66f193551be0238230a8db51a4205546b84860b12a34c36f0ca9519e72280bf1a5908ce3108232a8cb168c98a546399ae385c04a8b86a8c302fc61d545f83f22ddaa2ec5a303b531ce1f38c72a1ff43fc7ce805b1eed43fe029805521fd516e30c93d8a74b06749d2545980a201b29bec18726fa1f1403954578d3617ac32652cb80c64b2a177c0ed05dd51560329034a67f13bc99f53ff80c64ffc0b4537b80524dec30754538b9207caa28d035058605740685449a8921f523f6c2bd0fba1fb23cec4d30f3921663bb8858912b019444a544f8fde0bf2a26c5fb0ddd512e0218234a86718b4a1954498f0a01ba183c047060d511e2e492c88d9f1b3c17753cd80824f32001c1e100055116033833904a9510e4278506a8830114217543f8d8a4faa307c60f27b150f60469354a8771f9c16c47878c1e1e1aa1cc5fb0bd61bba107c60f0c621abc10793d8a86f0094028806ea86b00940375433809610ca3c3c78700dd50b62769356a85718b443054298c3e2182a13c049285521860228860a84b11aca10c82f10b143e612e90f8a78318d49e0430784ce18841838236a83f1864212541b85ca0d2aa01c5a126394fee0308084a7cb0fe40f08baa98d7117c63553d9805e0a3c9b7537d806a0bd41105371807a09a49dc536580b60c74120479b908a216a3c7c62b046d1e3605784848f13051c07a45e580be0684042420fa68a21bc32540c1810e0a3c0178057041e03a40e380970f121e343b787cb0bca4dba001c0570f1e1e6c00180c0a38315cc2ec51bf84d602128d7c059055e18cc9f750f98c7a188487bc25504a608dc96f8234a1eb18b411b504387360aa2820c62d046940fe01e823089171fac3fe832c80e301540384485890a15b424550358586190499b489585862252819c3ef069513a6274940298e70dc4201429f853e197c0454c5b87ce10125f7c2e5061d2ad6321825289e713cc21a42858be61a02045c08b05092a8e31f941a910315cc27b47c1a5fe4dc23cbc5a10e7d1e4e1c981da8a97167427b413f8b3e1202062c54b027e03143cb80610f8240cc3c9825f207e410481a8177283d1f063cb8061027e1f043cb8061027e46dc4408085004600fc01c803b237646cc7fa888908be021c40c878b285a0262440c54b027e03143cb90f504be2202088c11101e922068d48881235d222601893649103450c0f0817707f22a345ff8ad88f2f1e5c821479d8c2a109a3cbc13f0a9603143ce88810f2e43d2440c26b234646a48d782af1dc243d48a181e102ee2ad241fc83f17de04dc6c5483f827604e45ea4797907e1e5c43e479d818a1e7243ecaa318e204e45d6483f954631c409d8c508477098c04240c5a08604fc062823b00c21f061318793a84e021211dc0c500c208ec09f854b236e508c01f808504be46a48d790f5228605dc0f083f90aa250bc2058a8a8f2300fc30f84308b9f1d5c60240c58b9e19542e7826b0a9646dc87a8057018a128c8d791a3228646a418e82af07f24f92062d1a30b9e09ac8d7854b21ea450c18e805703c2031415791a8818b1e4406245cfa346152c87a91b723520abc2e7805722862204a1045cf8c6646ea11dc13f236e173c11d90428b9f222401f8061010a098c43e44ab8c76194a11dc23b236e152c43e826b111200fc30f843108b643d48a191a901c24f740f08057236e468c2e791bd055e1b042559371237d12ae06284ab0f2620fa11dd1b70a9646bc87a914323520fe40f0817700ae173c8d1820d063a0abc3df869f047504fe09f87c1035a31cc0419035208240fc1fc840b18b531ce3e0813f0a9606b4639509987864afa639d0f5228646bc0f0808323520fe45d68c5b17ff0fac0f747c1a086152c09f8083236e) (ReplayFast.packedGroup 6 0xa2c1e084af09320f4c1f483eb05fe38c47328e47183e34bc22a8743263a02fc36986672616396c2e285db0a4a1514a5142ff87d60fa41e9828b07822a94a408779095e126420582ff092a30745fc8bf118024c7422a841f0b7e199ca48846485ff0f04a588f2d111a1d0c98e867d0da6199c82c86951a2e115420f8465105220b4426884505fe34942e285db0a4a151426e80fb15754166262842d1c2e107c26286f719060dd41bd86ef1aba04ac36580ff217d1256145840b07820fa434e84c5154a52043bc84af092a37dc70b8e45170e107c98e867d085a45ec0fc8afd06f6320a24ac5c30516102c1e083e90d3a0fac1e9839d0736131455294810ef244bc257849928c6024c06a80a7085e125422a905928ce4c74333846b292320a44499490a0b3115482c8493083e20d4707882b263a199c23544958d3a2e0424a8d170b8a02fc2ed903d0a8a07e457a54638b86131415182a90c4e518ca50845308aa38bc24a87430b8a0c24a59d3670ddd528624987771136524637b874aa8c702e4a3380db081a1d0a552c77905160f0425784990b0e16742d0939d295e10247288e451c5e383c7328c1d1e5a0e6c2df8455083e519c249883510561194a4884668ef30a2c1e0912f28c6161c2ce85a3081610241a9839b154a1d346bb8b9f1b6a394c17083b70db603fc17e87f70fe61de444581d10e7a524604986670551518e552828b0782520439c912f095e1264a57939d08120f4c3a68d771c622e7c6da8e471a5e307c22a80bf2616396c2e294930bb6394c34585450dae03fc0958b1103f24252985c5c1027a4cf40f548399072123a957d4910925499e07c81cc9eaf4c2c17e4f558e9a2c42446c88d170d32d618b83a10549195e14583c1225e12bc24c94af273a524c24a428b85160efc89784af093252bc32b859d1026524c9ce8495196a39146d98e65183a3cb472c84550b7e0f74a3386fb19af124c41cc8390e9512567188d971c2e345c7128bf907ba16fc34a86fb017e1d2c41c8494998f048c95f4cb585162a9620583750e9a3272446c6951699195e257828b077e22342eb85a30b424e74205837706ea195c3438baf154a326a580c66f1739223614583bf295e44bc2578499160222347ab8e30911b499c2578499225e0a2c1df94af16021a1c7aa888d257e0454205854f0cae0dd418592ae911b126489784af05160efca578b0124ce3d542cb872f0d0e32d41dd866f28c622346d18e4b0df2528265accb5198e335c66e8cd9168e149c22a85b90df212d40dc940c911b165c36a873d111a20bc235846908aa107c6fb5463a8c6025422a8b7716c22e4c5c6841f0a4e16e437c84b508ca141c42688289eab39147078db319ce394472c8455083e149c2c885b90df212d42838f55109d499e24c84af225e0a2c1df94af16023d5c732828b093212bc89783bf295e2c047ab8e5305161264257912f077e52bc58085c50bb615142928f5724ce1b54a51866f19d1499e2578e309eaf3d5c926c74d1c5d3d5e63d874d1c8a36cc6738e511e5a16fc22a83df0dee164420f874b112e3d56415846701260254a328b9c9e5b391434a8d2c98f71d347074b01877e1ccc3a1931d0dbe1b8c36986670d0a10b42f9865d0cb61c0432692670b8a176c292854529461cc45808d8f1be237dc6fd94b107be1bdc22a85910b7e3d547ab874b0b0a225c259880696032c046cf8e171c6e2bf437b841f06be48bc1ba8c8296032c047968d971a2e2bd437b869506be49341ba8c7a9e5b11547964b019a42368c58086950dee0d7c926837519113cb62c8841f08ca20b442284d50966161479687491e51528e7088e471c62394c58884550b22107c232882d108a137407b80fb257e2e7a933d2671c2236d47188e531cb6107c37c925aa4cf1cc4a5183df24ce37c46fb8e031bf652c437b84550b7e164425a874b1eaa2026404889ca4cf52cc70b8e3d1c6e1bdc20f926724d6153c3948377245d52cea598e4b1c4a349420f86f70d2a49baa59c6fb2966496c68b841f1a41528e6cf8cf91b521bd4a59428ba25e12bc14585a1078a1d0c98e86230d0a17ec2f9865d296a1bbc6da8d8f0b421ccc38094931b521bd4a5154b5895e44bc14585a1078a1d0c98e86230d0a17ec32e85f30e6652d437787012926384472d86f9294552de42284d4a96b0a2c1e284af0b421d0c98e86230d0a17eca5a86eea4cf107c2939266a96b0a2c2d09493225e0a2c1e285a10e864c7431184af0d0a17cc2fd870107be1cc4a57865b296e349466e8e3d1ad21a5413c85bf07660b8437b94b4a96f44bc14583c50b421d0c98e8623095e1a142f985fb0e020f7c39894af0cb6197439985bb0df6528c6a68cc71a1e52c41d982e104f252d67aa889f913e1d2aa59c695252552c66fb86951a1d52be1f48408a9473d24a5185d5295b14bc94254a587d20b2aa51c5db20db13842c2428b895e0a2c447ce2f10631d3471842ff8b7e1bec29384b50a0d0bee2d190988517523c2578687225e528c22a94a51b6635d473282e1076616fc1458b9d0b460f0c0ed92bf01aa03dc17f87ef07663994204840b07d20fac1a98d2d0d3a307417d8695017e413c148906c85ff0f7c398840907d20fac6968c1d04f206ec402428ba25e36cc1ef8731076612640e28599012a223c728859d106211ac233841d0516))) (q (q (ReplayFast.packedGroup 6 0x126ca9c88aa92f706f40df897f123a239c4bd894d12ee020c24d88a92a7307e476b55378d7e262a4b7c1c1038625bc4b68020aa6b0a4473a553382720792409c5a70796204aa98c095039d54be10c8217058954b62c79266aa574c3c020950682b7055c0ad8020aa530c34a8946e38dbe1b8c302415d87de17240ae81f2aa4f17d42f486ee82970fbc0a581eeaa4b17240a681f0aa4712443bb8852aa4317240a681f2aa3f0fbc0ac81eeaa3b10ec7d54301851e0c02a8dc4ed0905546632e8458aa2f12d429584d8a907165ca4194e8aa0f16bca83549187260e3ca4855158b5e0f443a154e78b5e539aa89c62b04710b36122826c85930b341cd82c8aa23045c9f8411587920452a87c4b5101554362d185dca9c71bd4a71550b8b464b6a145c28b29155426056930ea9175414a45550787a24afaa82c7570ed63842a81c3d1261e11ec3a255018ec61d5c70954ff815a075a98cc5c50a8a176263ac6d70db237f2145c28b263231d2a58c2e1296131d6a4a8c74a9fb0dc420554fb8db60bf2a7ac3c518e5536e1e2931c95d3170c1f286fb15d14c6614587532631517e032824ea26b44d40f09066a89b151c2ef52af895e177a686c7690ea6383208ac11503a91f861f086930b82115405f92ae857b02fc15e87e10925332e1f492f6913f1d0c98e85598c465134342428b9a1a1564a69828b113e08043a98cca9a9709141268382999738341e185a3257e51946658d4b25871d7c7094d4b8e8652bca6d8df90d3a344c06a8693017e0b448274d0d85161d4c68694d2998b0efca57428ba9a60a2c6624d0d96f607e45774cc5a8be2baa574c13d09171d2c96181ea85171564a69848b0786168c95f8ae90e860a2ca6d4ae998f63842245d4fb29ea2ba46628e0d09161d34705448b878638341f28731037616bc3a194af0816102495f8d0d06a60c2c1f382791a9636341d986f7026e0b8424554fb84021d5457754f98fbe0af2a7bc067049d53d6a7a8a7d03fa2ba2a7ac1f904022dd2a79c7ff07191f7e3dd87dea9e30d4c20554ef877e31caa76d4e925fa0742a49c59d29254c5e1ba840a901f18ac31387468fef02b498b456585fa1fbc3fb8805101e159426c54eb84f20b4414c54e98cde165c39e54e787a24c72a72c3d103b111ae22a846aa9c712d4294850aa9c3153ca6fc5c50bb953763118074a9b717742ef85c509de153aa6cc24d2751535e03e80e48ab31564a6954d587821022a69d4cf17e953461b78402a99f1d4c5f854cd844a0b9c1874be186ee102a2acc55917c2522aa65c4af0b3e1762a62c0a729895326112830ea98f18f432654c5813e0082a61c22504d9416625780af0cfe4162243c575090d2f860fd8be12979530624194bf8c4a10ca5f0d36d17c11dee3bd884a97c3080c0fd8be0a97b1dac5bb54bb8af6121aa5cc5a10e8552d622a8464a9630f742de813d0df207ac19694a78ffe1edaa51c629086152461229490a9431d346de536d879a4db2a4dc4bb01e9524606682c4a91736eca3ac7531b7d519e2e285daa8c71ec4425536d8b4652025f0cbe1261e1d8c705488d8156075415482a302264db22acc55926322232a18c5c1017e07aa9b6c627046d4c66205837b18f115663a98558a2f70f04a574e09897214722acc5590eaa382289ec74d0eaa382a6c8c0ab261d2f860558b748ab322345f087530ab20f04639840b06ee364486ec2b70bbd36462a28547034a1c0c345874d1b21362e37b8d8a9b2336446a78e051bfa1bdc09e86d9227915661e08c7307ea1ce45bb8d8f0ab21bdc15b840b0bbe0ddc2a281ab0a8e35343818dfb29621a7407f90dca25f17142a285daa17f11542495059a862121a796c11d0625383e2f69474951b1b5436b8d48911b22345464db980ba0342546caeb113f1d4c577488d82d607fc0fc8201113e2a344464cd784ca522a546ccd7151a1d4c5f08b769a3f1bdc1964a8d96ea3824a4085af0e9e382a446c88d151a168c6dc4cd79c1a2dec5f0c0ab28c92b669668492954b0f9c2044a8d913e5204446489f87820f34446d36d111a08140fd8a8c911b2b640fc8be08ef3171c96946578e621bec170889e8ab3383c6dd8505878a52ba24ac3f129350bfe05f85c10e621a54249883510761ddc40387bd113607ac282874a856f12bc24c912f05160f043bc8aa529020adc6c78d9f1b2e36cc6da8b6108aa4c7439885bf03721664a57939d0812199c67c8bdb07a602fc34a8493106a20ec3bb882b100e1ef444d846503d61d2c20f85051b46524c6d442b7895e0a2c1e08aa529020adc17f84c50ab21de424c94af273a102c204835307a6195ca4984950b32204c5c38cd7164d0bfe17f8b810b2a387a17fc5910b322e3215bc28b078212bc24c82ff295e4e7420483d3056e38dc70f8e531a42302c22a85bf017e223215bc28b078212bc3bc8aa529020bfc24c94af273a10241e9849508160d4ca5388130cae524c7968e47170e300468f8d5d1c7a1cc437b85c3076a0b8409e832d0ffa20043ff87eb0f7622640f582b70e953cb622a8cd7183e2f0c37b85bf10731a5441c4cd78b82335c05f8d2f1a1e33bc69286f705c204f4297832d2632143a66bc5c119ae22349858d2499af4c2c72d488d8dee1a5466b44959c8a38bc7288d2d183a1154a4980bf2616396217fc28b078210242628aa50ef2) (ReplayFast.packedGroup 6 0x3bf41d38395054625ec4a7445f88723c82017c583041e00bc2b8821713de120c22f8395074e096c151812500fe24da480c60f117f50ec3e3445f9e5e083c017821713de07040e188bf007a00844808f2108be39ea480c5830ae2120c4af48bf9dfa083c01788bf1202085c4f783a7072a0a8c2c18571090639ec790845f198210e479b49378382070c01085ef0bfa1a12480c28712f600f44c048bf805e18f410782630ca20492444c3ff07f63b32017c395074e2404151820f1dfa00bc769897b111100be0178efd041e3cbc4808395074e0a8c49b85830ae2120c45f89791ce63b4476c843912ed25e64bc897b8b0615e42b8857f1cf60a3c7714979837a25e401d807f1d4a4f4473d4937926e00ba444c9ef007e253c0419436805f0e9c4808f2f041e3bf4092839d058a39ec4bd8e8f186631ac017828f1d1a183c3e387cb0f16207474b888913113a5e312803f0862116c2308e929d1b3a5c1578eee98d73b741578e8c9867196c9e9497b9dfa39ec1ce83a7058a0e5448082a312f625b41478ee092f73cbc1ce83a7058a083c2c181c10ae2070c4f78483117e25ec01049ef8382070c20b803f004125ee2c18571007e120c03f8c351862126c6194977837e25dc145807f18d63b424bbc1c1038600840df828b12ee0a3c7624937824a186c4bd864c923f189401f843092033cbc0e181c12692160c2b88483042a083c01e8021117f083c1ca81bd073a06fc73d8f2108be240449b8ed3038e07e40fd8ea5117e27bc0d3840291d7020ca1b8021123e23ac0fc88aaa86f06f40df891d11ce07e4454494f8382070c4a6894f00414f460e38b2ca74f0a8c342536b86f209b2666c06f27064f023e6c0550f9a4f02107c20f199a3cda73cc025005639e2666d36b024a186c1d3839d199a531c163539984ce1952997d32f0d054dae09287e926d54dee790843f1e654dae1078f36a06b011ca944cd3837e0a2c76c420f824a0e9c0e083950386083c669903526d64d241518894a6d71e0c73450359cd2083c2238f2e99a703941078efd024a334c7348449088239ec733c0250b0615e42b8857f1dc63c847a08f33051e183c3128ea308ee012421686af0f8e1f2c75284eb0fce1e147a282d90ece1c3415682b11d7e3d249cc8eea99a7083c73481c303824d243c1c4411e41083e77e8e67041e39ec3c18025038607049a481bf1e823c84a03860d10de21c440b8785084e01cc03784c502d60154029936b1dd63afc752815f030e334a3c1c20f1cce3bf473d8125038607049a48f210c1a196c01286270d8a516431786330d363bac15682c31d2650dc3c08783102e1f9c21282d908b64f4244ac625274d083e77e8e67041e39ea323c4eb0859083e32385830af215c42bf8ee326f6083c02a805100a63d047758e931d7e225481a833904e954de2fd8688aa6b0a2c7685459804a18349f5886f10e2205c3c2842700e613140b5936b1d4a06047694e67837e0a2c73353e187f2071c59a53a788ee01d29b5c1c1037a011c0944f298cb64e12793c22f05453b960e081c30c024e9a751c6251d0b11dc2184e7f8382070c9f0497b874e0e740e181bf0c7218f416380d080db1f1403641259dfa049479e476780a605bc0364461810e026a092c395074e0aa44bd81251cd239ec14981bd007e00ec2308ea31da2071c03f8b2c88c315c42c1803f09120a4c742421f84d61952092ce7b08c225ec1ca83a70552049401182931e6e1aec10f87810f9e1f9416c82ad0ece01247528e7f1d26502ca2c8eeb02de061c32093371d7e334e19c8f148ecf160c2b884891e42118c2208cc0843f18242c181c10af215c42bf81c3102e4d1410f8ee326923c84231844108490496092846112f63b9431c8571072a1d1c30993d90f9620741498023074e0aa47a285830ae21d9c2448f2108c610a436a8cd29de33cbc2228f329d0718e43b3412588c218e44bd81250c421932092c293072a0e9c15485711dca1d1c7738e830c7201ac2c18571024a1d9c244412599a61d9c36b86d5009a329c0928cce9dcb18749b54e838c72118c3b38ede9ceb01ac06d485da68a1f92230c461055a25ec011885d1d0639d4309936f0f8e1f9c16c86a91e81217623082ad10b93a6619c93b290bb070c0e093491cf63d04354829305b21f9443a885d1e4139d62c185790ae215fc771446188c233360e181bf01a2036a32cc055278111864bd8ccd1e823a0c74c8e750c2600fc354865900464dbc3e388770fce19c423080d71d5239ba74cc5710b0625ec01f8489072a0e9c1548ccd1e821aa432c8e831d32184c10f87c710ee1f9c42e867108c23aa406b8e909d530acc16c4e99807e3b7c742c46300fe309a666c97b072a0e9c1548583038206f42b881c32692011c2448ccd1e523a14754846305262d140e38eda999b15c42c181c303824d242448395074e0aa473d82931e42118c6508cd50d2a3332741ce992a6a3a0a74cc28f05263b92747ce8f05660abc7784e8f8b0615e42b8857f1d1e0ac474c4e7f838606fc068497b92f63bf24c4cee9055e3a424c0c1c1038626024bdcf3d12f60a4c73d4981846a08542f7802092f70e541d382a91e7a07040e1897b2a6e00824bdc6bf131111864bd846108ba39e24bdce7f08c63c9a4bcc1c1037a070c0df80d712f600844c0897d123e23ac4a789790106)) (q (ReplayFast.packedGroup 6 0x30e1bd826c80a3253c0288f3d074e06f41ce81bf0386117c030807900ee0b14061841d12ae1fa47698efd1d1e2a6c59781f91749030e0288f33073a0e9c79e80510386117c03082c500ee01e402f80c3126e3be47488ee91d7a3b4c15781791535030e0288f3d041e4f74797804f1e7a110c7498e7b1dd63cdc04387e901863d0222fc02f01b24f74107cf331e5e10dc79041c3924601440e085790ae2070c0df820f005e03642ec828b1dae117c0108a13094211ea22fc1bf05163b2c745839d042e54bc4cd82af1d8d083e1d38579073a15fc0df806100be01e403b82c50a3a30c443e8eb51d660abc74440df815e1a02028c0251cd2014479e81bf01be083c01793dd08be20f223dc1c103862824506802088bf117c797420f81be248c0288f3d074e0e541ce83a3037e018402e82c51dfa3bac7978e9328160abc36387d1041e1f9c22f82d90c4a4eec9b993dd050e25ec276823504720994189420f80f2083a06fc05101b200bc06f8efd00be01847758e7b1da63afc037c63300dd037e02e8e9280a3014479b406f810e078443c405180a201bc03c865480df00947344053806e18649b74051804a00bc02880391cd1014679e861b1cfe1932012cf3d00a218c479e80510fd23cf40378781004a4dec7518ef0804b3cf43c08f411dfa0144035847b00a64f749e5802f009e037c03187870faa1e143c18025004e39c23c3d3c11dd51e0e75287671d7d11ee79e806f1e823bf402881c1037a3a8c23d8f211dd601549e087cd0f9e05ac9a28ed3030206347528f1510be049c9cc8f4505e23b8430a822088f700a401581bd03863a8c73c8edf08f62602037cefd1e7a0144318806e8f0306fc41e42098412080c53b477f83fa29ea318c63d278501be7758f3d00a218c43f4802300aa01bc3bf869f27823d02318c007005e011430d805308f64f0c2f980a70d09014e790843b1e5d014679e897900a24f743c18f3680a3334c4bc8f3d037e18c40288023005600a4029847f2a69014e0de81c3016e0a849ee8ede80a3014c3c38f3d037a070c797847b01aa02dc749828705420144770806f0f8a2122029c7870f3a1e04037807300aa01440298e931dd63afca2a8ed30672063478a479d9e7a160c0de85790ae215fc0e18817268a21943ce936908b602dc14382a110923b8a432d3dd1e791e760df95348f0f3cf432d80a70152010c0208045037e1e1c3c0806f00e60154029816b1e423a947708eeb1d7e18349be8e991e291e1e79088171e7a3a943ce8f450c461a12318c979038206f40df8865042e3bf44cf8f410c621abc3c394070c1a21bc43888170f0a109c0378073098a013c029816b1d7e057c19c8f15030e4d8c75247879e7a07040e18f21082e01140108989009e1e1a4cfcf3d004600ac01489898b0606f42bc85710afe070c77189891e4121964328efc931311fc4c0c2a1016d2196775897910ca06fc1458eda90cb015479e81bd03861abc9e08865024a1f5430682870f0a01bc01180b708fe3c824bcc02f1cea0194775802f1cea01944c08f3d12f2267c4c4802f009e01bc3bf869f28223d041588efc933f00bc0278f031d023bbc7a880251999260679e899f12f325e44c08f36933f39d479e865b005e018c032804f1e6e39ec7758ebf004a01bc3bf869f28221e7c15688ef1e9126260128e7a9303111c797844112ee3c824bcd3871dfa3cdc73d8447088211247978f21112a399a4bbc477268d257e021895e92eb1d54723494f80ba253a4afc627054208d24a7c0d3005d248e0038039005d246e0e081c3129d23be31f869a8c8f18a432348eb808202da061c2b90c6a1234061488991122f940fc8ada911308140fd8a90894306fc250883d85163b4a33dc5c303d1118600380d0884b20f4212422980ca0342107cc6d186202fc5d64125856250049e04005800a040a017c125041e00bc48d8efd074e0e540de839d037e222423082a30452089c33d821504b639fc772860511d63b4a230c889024a083c017891b1dfa07040e18461042a00f412d80211cfe3b4c1d381bd073a06fc475c0d7095e0b149ea8e8f134223bc0fe892288c3083c48d8efd08c225ec0e081bd038606fc03f88ea88c30494107802f126e3b4477e820f005e222473d845b00623b14147945b0f8e1e2c23080d71d152226107891b00fe22224abcf211e6e10f479948898382070c444894f8bde17c40104889824a083c48d83a703820e540e1894f004217f44448269274d222673d81c30382253c0108125041e00bc48d8efd072a0e744ab807512be097c12d840512f622224b7c3fb13d52226444897492bf0e9c0de839d058e035c74788ef12de02544cf4957824a083c017891b1dfa0e9c1ca82870546096c79b895701ae3bac7498f4128161abc9bb8ea892af39fc1d3839d01ae0b149ea494f824a0e9c1ca82150bfe4e9a49bc625007e3a1248dc02f041e3bf41d3839512360854151894d126e0a3c06b82171cee0e74a978e6f055e254249bc2151dc1246e10785830af215c42bf891b007a3b8c107891b072a0e9c01e82a31da6253c01d8efd126e0a3c73849379da60e541d3820f123600f41518efd037a24dc73d494f837a06fc5d18b2d03f201f454c4937851e4f4248dc1c3038200842f7820f037a0e740df88e5123624dc11b808525ee255c0fd8ed2926f) (q (ReplayFast.packedGroup 6 0x2e945d5553d805e16123d9c7b303cd54ee54f835d154154e61d08393062d54d6173810901e954ce31084aaa9bb018c0328eda9ceb4bd473a83aaa2970acc157914aa3cb0acc15791e4a4330ae490c536b8bea17a437451ab844a4daa3cec0ad0f39400e8018295235553462c6858b0b123882a41c56b01e92e965d282cf174539be0088e6ea89719bc1dd948283c70f840dd81e2a70716f409e81eaa01318042f786ee9313025433689889cef40240e390ae98ab5454a6e94e6857730e415d8c549c9b169c23687428fb71b64a2543298a6604e4970883c856b2c3460d81f91735078e96287fb100a078c15a832885771a442e181bb05c20f7c39882d129f609e444b87b50fb61d2c0f383270575296e17094fa8fff0f0ca68422b8456296a318c3dd0ffd01c6318938300e135c631586ea9ac7358c7268d709ac71b5c6b14c118b52076a115cc111ced02c6058811303a902061bc822b010209b29d2c3dd274952761da85952939399e1278e6700ce06ba059c5ad022602ca491c14512454da61ef93689ac71b546b15531a73a3062059c0b303ad3d5e7ab94eaaa5f12fc07a83a50b0954b6a9686728fff1edc3ff8cd2aa5b1edc3ff95298dee334aa91c3dd07ca36c2a7dc27907661faaa7cc3c32739334e170835719a553ae1db873ca9d31fc417e54d98012006409654a78d3a1912a40d5072a5604b2a3fc3cf075551ae0798584a8b31aac8ab46818546196c3138680a8970ed4a2593a8865b0d5c1964e4d8db2393273cc5331cf14c469888b2ca613090c1f69308a8a317e42ff86968f0f0f3c3c353698b764da2a25c0ff274534763478d1c95bf2b7c3b58b0aa8771b2c38054378b4e1d0aa0fc3e729a1504607f8e818db20bf24c4d4eb1d022622a01c6cb2a4e1c02a00cd6f27af1d4c6b952dda5ba1eaa491c2eb12454f4e1b7840aa65f188c99753d185464f1e31393c6a79b0bac1d553cb8086188411b53c7807a08da9dfc621054d4eae07f94faa7530ed42ca80ff03994e9e01d8126999b0f7466650f5809643d29d2c13d0b7a0cb4a5381e6a7474c4417e4f2f8b360ef479787c4a70f0aa415280430f1d369e9c38da71b614e1e37b86f91cad0a5e1d78296a6ff001c094537d8b860f940f3537b87961b942d387468cf70f9433d5215a42a00f418747af87da1eba8d3c6210c3a0c52608c13b026e30427fed1ef234e0a547fe5215861e485411a5377848e0b229b4c6fb0e954d8e2f9868282b305640aa8020a6bb4d2403382c4a6930b2c162864104a94c2e9ee84fca5fb12fc2c252e18f6e4b763d28194a4cf4854a25830ea42b0c3c31583129e8309e47a051498ea6306a672c75319c9416607b95069dbb16f42958edca083165c334873ca07322743a55033807604a27a8c06302bd3bc67468ef09e93165407d853b09b93d161ed83e31b613d063498e729e6f1d4c5cc4f338df212d4294813d0a153cbe3d88ed89d1b1d5c7464f21897e147278ac0410251212637c84b50b7a21220cdd47f03353be62ca8ef89e07541c18595149dfb16541d88ef981f60732778cde71bc53bbe0a794d89bcf1d4c6f34eeb81f6545a774c5f70bfa1a5a772cc991dc71d4c64a432386461eda770c3bd25b93b7e37d813b1f013b7625a88489b4f1bd46d34edb85ca0d1a191c7a503310afe19182be9db3224439e4ed783e6018c9644ed1a29240e415c915a9d9b017c0af4ec787420a8a05ac5a901693afe31d87009d7b130c2c24eb3a8c6545a754c6931c853a963fd87a69d33017c0b24e9785960b143208e9380c20952351d219242a1a8c90b4e918a564b82669c137065919d62d48cd28ce7170c9b045e38cea178c3394e8f823a0c52746c76b1cc13a2e2b5851c9d13086c73a4e85a5fa1f12243c569090d0aae0a482aa8287050ca4d4e818fb21eb273fc10d023e008273dc5e9274539e609d81949cef2c1409e8a9297b304240104a5b95a6369c09c8bd894af295c52d86049ceb0b9c0104e73a6be0f84a7c4e71858e0b2c03282548e0b17b42f487049cdf00640b24e6780c2093a700c22f054d334e09181dc92f316a44bc4a0d87922832666c13d0b7a079a05ac3c7024602d40ee4cc785021f32660c2e5206531b61e492be98d70f74985446f8b5611ba619c06728a130c62d0905881470024051420f8c2e083a597c2072a591d9e2de9532804f009c3b34b2d876a499a038c44900e12b6e02c93c685c7084c171477184261dc254dc3b913111f161de87c4953300dca0f4a9180be4e9253bc3bb29d1284e1e69480941b16a46634a0987d64ed2367c3c303b111f6313847c860b0c1436744f38c5213ca4f7c04b208126861e29402933f012c9d5446f8e6611dc237937f2639266e1f5952093131664a9849818b8e151c2ed497ba68e4f741514979a57e076c0448120929f164c07d83bd0399248e12193a890fb02ac08a4865815a5442424d35d03cd00b61cd838f05490016043802d000920f62de813903cd1f361f6946a8f8b166c0e7479d8b5a076a3c3c67f0e8911f602182a1047111ce239847d0b0907962e0933d03c91e0e12b81f28f0316e425a95230a11074e02081d327ae4f32367c0ed0d9d18c602a941089e7012427944a180be03ac0ce816488f714fc29e85331c01117e31193be841f0be411041c380c60342028c1e11749009601280511cd1) (ReplayFast.packedGroup 6 0x1824325805b1d460dd477f8f3f0c5a18fc3cf462d8d760ea41cf82c71e860ac4305cd2f0eae3422304c0550c12182c3168f53088e50d49ee8e868c973cc4223864b0d8e3bfa2f1c02b04e6090434f886d028218cc3e8844127d61b142f147d18e3e3caa120c141005609cc319805504820c6c39a8eff27823d0c97d879f9e8e18de3868f4a80b7267c02583a9072e016a316c6090c163d4c4bb8f4c8bc71c7c78742738e6a1ccc1848d70828300ac1338f3a80b750ac75182a8805700ac000827280573c5c015863b0c6d00ae10a86210c1a3c5c02d80010e6e1cd478c86051e4a00ac31681410bc618de38b8f4a8bc71cd42f1462d8e6a1ccc31b86ff0e0214640a9862d1e691cb6202896e8c6f3bb402a8f4b28924e32316c19311b61d3446a460d800239aa2f1c5190dfd14862208f24847b1cec2f1405b874a0e7c1a38001075215dc399857d04e6016c11e8639058e148c2908f1f1dea3c4c7618f59063a0ac467d874d19f914861cf83a5068e3c5c1d4839f058e3bfc7768f43063e0ac417bccf50dea33f211ec215074a0e7c1a3800104e6188402d87370e6a18142bb857d0a460e941cf83471dda3d2c104831f064e3aea104c9e70dea276a0a0cf351e4a10fc735405b8e6a3afa000c25b04ca016c000820902820e941cf83470aee15f428e870282833c741d2839f068e1cd43998f171dda3b04381850102823a9c39287011e8e17a427786e884130994396805a8003016c000826504b60bdc1048f3508863cc2104c25b073e00f4132800100b608f4290862d08620e5c2b788610806076c76a87330106183425782091bc90bde11e85212866146427682f68a43017c1cb839f074a12b431581a30a3218341a48403266a3c5c77f8eed1e963a9c76a831f287d08f61cf83a5047a0d2425085210346058c17b860d0c573cc421c8f248c1b15dc1cf80d725910bde01e83a9072e0e94316843127760c4c11c80af055224dc1cb83a506260e7c1a48f171dfe3bb47a58ea71e8e3cc418f82f70d8e34e2290c3a5073e0d241d48397095a18b478b8eff1dda3d2c79a831f08863cc449b886108063b5479f82a91cfa0fe41498cae895b3cd421e8f24847b3c7478b8eff1dda3d6c31f8f430d5e0ac4381831b047a1f443f382db07f23b52213c3f9235d016e1348f3a800309a479d862b0d3e099439b8eff0002109c3198ec100b64d943cf823f27823c6c78f82ad11dd109e000825b0aee0e7cab98ec88003096c78e862b1dfe000475084270d3e4f0411f82ad0e6e1832213c2651e2e18ac34f86371e95000640a800104b609943158eff095a21bc40b869f0e6e3a842138521056218364778f428a433c5c1cb839f08063b541fc8cfe884f0ea439a839f055a0b1c11e863f06363c643848f250a3218342138f35098a20442908ea71e8e06749a04ea184b63bb240ac2650e5b3c5c38dc71b1e9518ae13282690e662054ac38f051dee1c94787862b0e363c4c3968f0127763bec991860d098a109c27780351d41561e436826504b609a42568f3aa87f0fe40c18ace9eb71cd437f4f4f8bd21bfa78cc7370e6a085420b862d0c0912b62568f191e3a50fc7924f1d8c663bb278cc7370e6a085420b862d0c0a18fc78c872d0e323c7a78ccf4f1e323c7c9dd870d1e393d3e3928f5b0e363d3a7add3bb0e363d6a256cf171e86501c392872d1e4a3d1c9dd8f34884b11743088425095956161e28742ab0717b4261558185224dba7fbc2911fed55fe148957b00a555f69b7957b90ba0b72abcc629258d1e0e19c8782aaef18e4320826ea073170c1f1935f0d2a1eec81c557581f64b7477c4f41817e3d02ab9c1f3051555c62e383eb03e555be09b936106ae4b82989c6192625088e0198617044513fe02f803b09fd55b607f8b3eaad7125434d4c118786304266cccd90cde387a704c5c51c1155a657a8aaf012a2a02989d3130851559e0308252a6ff004c9bf4c2d8cda30b2963c59d0a824b1a796c2e506da3cb2ab2c0bf15b1558e1da81cc83d70f940f5555d8dea143a9c1d201088247d2799c5bd1e65028e0de80a2a43307fcaae51e587ba4e0a491c3731245050e0858142930316744c0420f8066083a8e8c3c127392cbe1da8b2ea0cb0e9c0128667072a0aa2825c029236d227e2d0889e8caf0f7c32b42ff87ca0bfa446c3cd111941168e8904520ca0ac482551d1a3ca48648e855618022001c05b478982121e222dac5b50b6e16cc60b555f8c5210d2aaec3d71079146e1f983aa868b0d1428d555ba8be3ef2aacc3cb0e8d48463889210aaaf0e641c78310aaab03bc094554b842a552aaa9c5af0e8d4e2e1df938a8ceb0f2433a411189760442aa8c4bb02d1553e73f92be8c6b0ac431a554d8762073aa2fd45f24f9552e10c82a4aa933ef4a2fc44124a1506e33380248f1312fc3c453efa8be2ad4a0d501d85220a3c80e51d5a68e10b49ab8629062918d631a93eea21f443c923832723a944ce37c9132aa8f1bdc5af4ebd85ce3af2a9bc5ed2a6d3af61d282e91d791dfe10a877eaa8b10c40068604aa8702a4010411185ce0442aa0c5f10bfe1a223c4c2e70f1141b60b180f489cf139c8364cb5908613523bfc21704d9082e1e38cb4841308243bf82091516081c58d4209841608223bfc2010efd54fe312842c97b300ec5ec808497532eac1ae8ba8974b))))) (q (q (q (ReplayFast.packedGroup 6 0xc4a2f2c5ad29fd152e7d584412451106e17083590df24e92189c2e506d20c4a20cc31703560c4202bc5a10e66106420d8056881f1484145422d845a103c534422d8ea6103c53a4057837e08b200fc01f00ae28544f5875b1439007e00f840a881f1d7c3a68a6e822b0454513866f13150456334866b12f9007e2ef8057003e0dec4ad401f80ae22ec00f80d5141224c4145811506ea0dbc4db89d307ba54b450e411580ae256a00fc05728ca256c02b88fd1176007c0078375136e049c07c854b2012283c29d86d921a504061f59446812f480c8d482951ffd015e31b8097082e015c393925280af040440a80970c9617bc00b800f087a015c04280d701b2460c900905d202e04548ee82af046e46ec1329235032222dc457941d271608e211bc28f0f3e516a08ad0172402460c12f825b246a46ec0c8828f116e22ac1e0840307360a8a02bc097087a015c08a923480af025c21e81010c9648048c180d701b2020c02b905c822b1cac04b4101812e04043e7843d086e49ca080c64b012e045421b81010e5904562fb85ef0ca6192c04184170c9609ac9148815012e45cc0c8840b116d0406135872b24610306135865280af405c04380310bde103c00b800f010a17949fc9123218a040402b80e9038e03043ca91bb0ede08dc08a88a0902b025c40a872d10b921b6436886f87fa0ffc8f3486da2c20fec8a84815812e192c40a826b10bb217421e920107fe460a42ec41723ea0ffc8b948178b46176a2a5c4170836152a40ac7d5102347a41ff91628fab0fec1fe91528fa3480421e91f48f9f105c9298443249d08d61478f2e80a70a44029422d8b8e161204bc64b012e08d48ed825f2466098c1164235882e49442fb85ef046a49c421c864d24f908d632580d704691e6e1f492f0846b08d48dc80970c96416c3cd923304d647fc93e940b0f9e4d1430780d920291e6e8ff905b0f3608d48dc864b055e26941a980d9230240541fc828f13f650744c5479f90ba0b5a3cdc6490c6e49f2319d2cf0c1d08d604b864b04d20994919822d8e5249f204bc5f70bde194c00780970002005c2f785f7082e255c87b91ff0c96021411a823710fa494493e91db087218cc93888e501b2035c80a918120b6071c04390c310f2067411640978bee17bc04b865324f9025e8dc841724a200dc00780170c9602140b585f7087249c406c80d7202a47fc8c0905b051e183c04387c30f8e1a7c3c5940b012e476c0e3825504a6430c18d82ad033a000c8904737851e408a396c5f70bde194a38dd45f089210fc92946db806e4c4a338c43d1f7d192e32584170bee17bc3388fb3087a19347df46718c96105c2fb85ef089210fc32692528c97105c2fb85ef0c961934a2f464b882e55247e686378bee17bc326462d88823eea315c2e5078e5322306c4d308510cce5c08bf903f6371a197c333065d182632d865f0595179e2f485f30d09178e56d85e70ce1176607e80f9167116066238b3101f62a722bbc06127f115be1e194ae8a43171c2ed44cfa7063e82266c1fb040a2a1a256c617051e22fc9ec42118422460223cc52f0a6e301a1d2c649175d09ce139908709964252139c4cf099a45f2120c4f7294613e2118c6132b0108b689081e120b508468bf8443230507de2ce85d882831684ac2402b8aee15bc2ee400587f23172000c00500021ccc01540b5896a1e6ca8b40738ebe1d4c64f405b98ee31bc36d8c4480b3002c003833902c9014601e93b8805731e43a68c76800b000432a8f3b000a00041cb805121ea50cc0158e6b08923cd427585431e8e3cb4381863680570004002805113de4d1c87a9433016a00ac23c89771cd61ccc2248f3f1cfa3cd427584ed1e8e3a9c76a81c703021cec54140518a4239aa015d3751e610016002805d00be01841cf83a9058a15dc0fb80011d2a3bb47608eff1daa0abc0284005807a00040428005082e17bc2fb8235046e21f401584ad0c9e3cea015c085073e105c2fb802b25ee03649fe81ad1e2e3bfc73e8ed527c23a9a015c397074a08b4315802b276e3cea002c001007a02141d48581072e0e94002805900e6090402d90f480e716041d48001007a001402c8019010a0e5c1d28215045a4ff40d68073298a499c1184073800200f404285810752001402c822d035a4ee41cb839f01220324201814127de3b6c7768f171dfe3b54760831d07f2313a02cc0d901ae0242002c001007a02140b583a9072e0e7c1d2857d042a008407380730482036406b814105e22f6407a81a1028a48549a482a91cce24dc79a8eed1cfa3a547928ea70422016420884cd0009090600086551e6a3cc42218f3a845b3c9479a84371e61050600083a9072e08c411b8627055101ce9dc93fd01e9016e9dd802ba7fa06b4189400180e600ac12e80011cd63cec223844908823cc479a805b1e4901ce015825904ba3c5c79d8073045a0902039c1410056097479d8eff04b23c5c30682731e8601cca0342738e6e1cd49c28eff1e2e0e5c1cf872c84831cd439987251ae23d1a0a0cf250056096412e8f190c863c5c38d8f3a80e721c43c28073031a3b5202dc02b04b20e5c1d2943309d613b4189805a8097190c37f402b8056050402582730e3e3bca025c00100960504120871f1cd90906139802a8097090434f886d0faa1e140a08633005609cc2f1804b1e32) (ReplayFast.packedGroup 6 0x253437586d704693c3e1e1840b1e3201ac1e183bf075a0fd42f8800d003a180c10a835304d60dec1b7938f0dd63c4c4e48971116226bc4d9853f10f226f411a8f0f0f8a1eac3d2819902761d8438f89c1138615048ca4235a2ba08d48a34f138be2180c37582151e263c6c8ae9095228e03e41478f2f11a13c6e10b82151daa03e4841908120fe423c14786c51fc646bc069902c9e273b24742d0950e3e423a0e7c3c3077e085c006801d042a073c4b8894d11ce09b4061938f1e2622a20e7c3c3077e0eb410b800d003a08540e7826d01864e3c78c8f0f1d093c66488874d12293a1678d8e851e313c6e4688f1313913c3e2ff85f1042a3c3a78cc59b0e7a3b547898f178e9a272a789c5ff0be203e43419090839f0f0c1df83ad11c2254c4b4859b039e1ec444886d729d5073e4b4859b0bfe17c410a81cf1e1f1a0c76040c3842e08540614959842e085413784cf12b13c1636b891094cb271436b8a649e03270c36b8a5c9dff0fac1e292f49df7060c7ae416782ce06140c781911ec1059e0b38fad03063d920b3c167030242b276ecedd1df605d40c090769df73b747b2816d1ef13b760c2818f02f23d724f7c9ef23011d463a88edc9def244433588e68ecb1b4c17e47518ea21d945354d1b8b7a04e468d4ef59ec6430421d90b49de706ec2e0845528493bb6158874a9dd306f439983d125e93b864e4866b13893b763b58a649daf25c436b898c9dab22c436b88d09d9325c445480f911cd3b0e2db85c30b82390a465c8cb0cd62342760cebf228a0a3c8ac4ebf852a0a4c89f4ebb93921b645214ea78daa26f2196c2e106593a8e24f90be94c70b2c53182c49d434b747704e9587d64c9a744c13d06b21be41ee92d6909314a44244e6d8022001c7364e878e5e164c4034e7fa2e2459c38c91689cfb171c5624e7587e24ed2735ce6b1b061d5c6da4e6d8b8e0aac06581f09cd739ac7368e739e06102a736ce4d1b5e39ac1e187f71b22437446a889e9cd736cc3a68db49c430f0c2d1945d1c424afa733d2c91dae25e2726c7551b693886ab88c75141132b6a8b8cad10791c2613d932d058a4bcc38482a29ae314ec1b395749aaf171c9da800f03e535562d085da9a3707fc1eb8cffa5c2079a3b7c76f039933ee1e5874299eb55949af47958b2a03fc3ca4caf82723b72656c8450f6d32ae655874f0eb6319a655cc9f0eca31a2653c321063a474a18fd10b063e43ea63ac0890082003a62dd2c9180f0e3c0ed4bd98b42171c1e892bf28ba54ac9da81f30112003a59cc63f263a196c0984b31870e453a56dc5c528312b162cf84af0bb92ad60a2814f12ad1ece2db87b30ba52a763148746951b19740468458801f003c9654a87801e5512541c00f2a9d29e60078e8894eb003c73a4a6f801e3932534c00f1cfd056600781588557003c1554979801e25e2531c00f1e51056e007815a94ab003c99846e3801e1b8a090c00f024128ae00794c4944f003c9c84a1d801e4e12236c00f08d904c600781308c0b003c3024021801e008250ac2672a65283e2f98458940b1cec2698e2093f7011c87c49ef9f1210fc8b949eb82ba153a4f3c03f085d093e55a834b049d276e4ed89e7194e19a465549e78cde19ac6aa49db9aae32b43368d7493a700ec02f80eb02ca4ec409649b7936e274c692868f1a4d274e34a86931cb526de7208d1b0d2238f24d2cc75151a353a4c7c0ef25d20e3c95f498b8972150427a4989877a0254a76497d87420e4c1874901851e24024add423236d255e00780a12a85239600780a51589233e46790e31f0a05bc84248cfa0e63d840b68f74916f17645508363153917661b28367188516062ec85808fa72a1c55081fb14f11c2600786271e51192e00587d28c031d543b68dca8bdf1c4494f400f801e17bc3b58a6e8bdf1d5c007c00f0bde28122fbc845105917be007875313f5106621d8f88882f204c2a640578172015a1d4d05123a60ae49124057a2963b42007c00f00ae192a116c3b91df108261f2883c80af1da402b4115877e239420c40578eaa29ba00fc295051e483200bc3a9116d003e00785a10459003e4ad89570b8a3ba4384822d00ae04542fb85ef0c021bfc4be8209001e102c1bd88cf0c9a005a007c5f70bde194c0074017802e1b0c35592a2802f4a6c35892b8801f255c2e2897d041217dc30086ff12b608b40a08057003e005c007828b082e02145f08547201125f64b7822c92ef111c7d9495b92ae1714116895b12df0f9c993495b8bee180437f82092315255e2ee8709845a26843338733003e175401292e68bfb02bc24141158fee4db42fe85ef0d0a268408a81bd0bee1804994839f07ce4b9c2e2870904124a424a1c5c712630fbc0f9490f872e102247ec6d5205123be1fe83ff23d523961cc92f691b70efc9ce48cf921e250c0fc88ce822b0454534898f0cda28aa46ad51509de541a45dc54518e61c0a104c2090dee1be452a48b780020a92457c3b9131122ae1e1840290e3163c4384417882e496c7e3844125192286927862d24e521e677c80fb033521c610385d326362cba42ec0f90329205637b92908f9f000487b479f8b2a1b649714795a7521dbea3184d88a97152c91a472d84f202fc739446b893e11aa139c2732119192e30085ef0bee17f452b875314c518de1e881dc86d30da462d4313877e)) (q (ReplayFast.packedGroup 6 0x347a144c3e707d2265c1ab82e107661fc417e80f701f2541c47641cf8e6206ec06083e907ce0fac1e9828908e613ec0e78571003a0f9c00a83eb02be180c2fc870107a6169445886f7026e43c22d2c73103760b84a7d952d115113ee27d89e0839f030c23980c107d20f9c1f583d3039e15c64d786830ae1030e04180c2839f03041f383e907d60f4c4a9873103760b8434181ce89f7263452d89c888e703041e985c305121ed40f483e90bfe17e410b86a100ad0a261448731037603041f483e707d60f4c23985a509f61a0e30185f90e0217fc2f880150036050437794930d42034434189d513b21a5405f86898dea41ba341c73103760b84a7d897f0b0626122d2c5f10c0627244d781410dde524c4dd89c10b071a5405f8ae888e717c430185831392270c10081fd116211cc47845838e6206ec06083e707a615c417081cfa9f6073a2b8c75513b913ee4c68a5b13c10a262e180c107ce0f4c44b8289135e1bdc3a5869513750a2606083e707a617fc2f8828909f615c44f088b3134207e447a87f70d0915c63fe88970b861bdc3a58cd30d2a230227dc0c107ce13ec3fe87531d12525486e854512c513ee2f8860313c20504377854705e71d4c86e428985121d5417944738d9e1bbca8a42f3a92a2592144c7fd051254a43aa88c88513277410088b2839f1d544c341c9839203043698141071e073c3a185a70eaa272c36c8a44839f1b4c4e186d9286e28fa0e4c6d301820fa41f383eb07a63b5c0e781c92a820bcc53889c9128a27844d3873105c206eca7d87fd0eaa3a24780828914990bce36b8f16851316941cf839d0972262c2e284728393180c1f385f90e022994144866b03910a263a98a7083934a4436b89cb0dee26ba060c90f001a086400a821b003603041e28ee90756009401786670e8a02da060c5f10c060724144840b11460bcc1df83c30ae21bac44583f50bf217c410a84fb0d06034c06082171196160c77080f91dee242a2c1cf19215113ee4458ed5039e1cec10a89c912221a2407c859d09f607e44a28a090b8e035c2ee45718816228c0e4837b12d219ac4b342f39146102c14481c90cce17c40068219002a180c10d801b075615fc2b881bd0b0600bc05b80d90902230c44586eb05e606b4441843285e7085446885f10c061bac0de888b002a06fc00e82f311c2057c4638ed491c30dbc4d948d19d8a0a4476548c7918e0a4474e816d1d61231e74f816d1d69230e006801506ea0ddc04248a3931a1d344c8488b801a00740d381268d1308544e4891114ba03e410384fa8d071a0c14a829323591a0e7fd8291200d0a260e4840908160f0c1df82890be2003400e860301860dbc9c786eb07ea085434186891d92222c8ae8291228d222e10a88a311163e6a451c2911f52222e0c088d10e9a235a344d09d21523db430986bf052200a4abe4683802a007410a8ed71daa1cec4e489110db203e452184fb12c207e452e894529260594ab844fba1060a4483f42f3803a06f40068127042a3c347558ee705223b220e7cebb0dae3a9a0e4c02525ea07240e780c3051325a43a6896a839f073c20583c3077e17fc2f8800d003a180c09384fb0dd60a2447888a31e0a23841b782f31cfa1a2486d81811fb50bce47a88a3002a00740af88dd026e3dfc0c0907c85130efc27d801d0786003409381cf08160d4c1d68015129a0dbc47388fd05120bcc4688ed51166166c39e82e1110a222c3fd87f32756230ca498165118e55c474488a485e717fc2f8868301f217c430186eb001a006c86d90a505e60a3c76c48fd8be2180c375801d001a049c2ff8015003627244b888b103f22494ab88e7d02ca1a2405b89b9258e025447e89bc91cf007400681270bfe17c410a801b11ce07e44ae892512e239f434480b7137202547fc48e7842a17c430186eb0bfe3b54473495d8be2180c375821501f2427484d82f32a8125361df895312d225344ae88a689f713ec0e74909819e0b1227dc40b06a60f0c1df83ad12e60dbc27d89c311923c044848a5d13ba03e42cd82e11ead25ce1e1896511c2081c45349619daa081c78241c98bf217c420580c1039113ee27d82070ec2244227dc76111a1072601292f5077e0f0c1d6840b039225cc1a985ff0bf217c430186eb1366069c0d081ad29fa23844b489550b360b8436b873d110a222c3fd87f32756258427d8a87110615cc25c81f312c63a2448c49b3801a0054042495d83f203e42cd86d71232262473e895c92e70efc78b89c88393009497a83bf0786073c205835307ea17fc2fc85f1001a0074041836f271e07244788971116226cc0fc8207124a270c5048e7d1376034c06b86891372126c04a89c52ad6407a0e4c5f10c061bac01292f5075a17fc10a8289039225cc76a8f0505e603e4344909a92e717fc2f8821511cf1a0c8e5428991ce263476489730b360b8436b8f56839317fc2f8800d0036072476a82f905120a3c78282f30d123b6605b8fe685e707e41038f011cfa1b5c4a242898e3e428a0e4c5f10c061bac01292f5075a481c2f886030dd6085c10c8289051e3c3c06982c51e320bcc78988a311a222cc45681b903921cbc1ed880d1db13c6686b909f20621b148d74f1381f223b4168890a9e1f17fc2f88683205108d68d891ef051e402a0e7c3c3077e17c43018215039e3c3c470895312d2) (ReplayFast.packedGroup 6 0x245a42dc5930a52216a4b4c5c712cf16842ee4965909a21024b1ca39147a1d3c51b49618826170499e81e8892f078424b4511882a1bd4288495d8ea628da4acd42108cd25362de81bb082a104c2958e871299255e20a86fb0a2125560dd84150826159c3de81e692a7244424749518376105420985bd0a66201c4a6c84f123125262c385da928b17042e18a3c927f166c2cb88fe926723e42ca80fb09ad24a64f6950911f1249620881410da6136c07b82fb1219248636a859309a924763a98a4a90b7104420a84130e5e1b54a5b885a9233105409c8508922b1b4c0a049118932177a26ec3bf2711136e26d855709b9243e6f2876d121737943b087551bd90cb65968ea5065923f62098415100d23d62ab85550dea141a478c35d06be0d6456048ed8b421d1a3c9c8b10f26024200fd01d003d239e08388b091cb171c470c15903e511de23b953e91bb06f44c7858491af0a0404848d19b2254242f394e68d371a6c4688a7d01fe2b9a468c0f901fa2dca34dcb51158603ec6a4424d84b61a6a006c00d04991a2600686889197003463a48c9801a39b2463c00d1569230e0068b38918300346ab48bf801a399a459c00d1c4122c600688e4915b00344ab400f801a003a21ac00d086922a60068a6e914f00345344159801a0562155c00d05552296006897882b700340ad48a3801a2952371c00d0dc504860068120913f0034515446d801a11b2098c00d026118160068604804300340104893a7be1d0a448c1d503ae0e3c2b481f28e5b1a54396488d8a8e437202bc5c72a1900768ac86c9231d006e37c918a801b003400d801d0782015a445c59d0a9d220e1e586ee90fb0f243ce48498dee462a406d3810b090d061178a78867f0d0419f83aa8fff05ac2a747fd8bf61a123fdc03f035a4fea3f7c231052222fa3e9c08d08e24d523cfc3d12aa51dfe30e861b0e7d1d461b887028e8b07c40f78569180d1c26184878e8d43002c00381648d3700f49fd4689838228ac83244cd899a31a43b18c9e899b1d343ab8c6685db1f4c1768b15099a2eaa176c1f903fe2cd2126c3ed04f60b141268733079e0bb451581c127990bb61e7873307da09ec83282ed0e11007e00f90008d0716ecaae465790fa2232144c3dd051118de2cc8988800300044fd462d81fe1e7a306c0350c19180e21c862c8bff0b447a045f98a822b6a2f8cee917b116961028efc8aef16744c5457184be15da111c2f9044507ae2e181ea8abf39ac5b0447588ea2a3200bc397002d13ee1e2889e891716ec32b42ff83760bfa21ac3c915050e8e1d18ebc87770f74a96438d86be39e2195c3e70ffd0c961ee8cd285631da43aa8c9c843312ec27b42158a8a437206fc73328fd015e2ff85f10432085415180df2a95006e00d87510ebe27f200dc75113ed005602b8ed1207a0ac481b400d8776122c1928015001a0cac1c68753129100563a98a5e801b13ec2d083250bf217c400680150c06514400d85c529262b142ed84350a8a193419581410dde4c5c04289590d661b1494444fb8b420e54a0d931c8037180c2fc86ff28a20c940ef8733002a006c3a98a01147629441e2850525ea03444d583e70d2602fc4f186f920dd122e19285ff0bf217c400a8603003627dc52b8505071a168415b869b1346034449f8a350bba02fc53585c50d2a292437f868888e7199ca7343bb8ed21d5453543b786160e021c6c1bf0e663bfa195c75314010c963ab876b14d50c7e1d8859903990a562e381f2851b3b047f88ebf1fd20a447f54289827a212210dc1330a11085e2998d1a839314ecaba40c3a12e3f9414a90a4818316bc31b401d8512072406083e907ce0fac1e9838f0bf2005400e86030e020edc4c889ab0186085c5f0815e842f085c18f837512d5030e4a481bb04f2085c10d821512d60dd43bf80c3061e01ac19588d7143203dc09b835f0a7e43f487991171d72065c192828d0f4a0e321dbc60301820f9c2fc8701051207241f483eb07a6085c00a801d08160dd41bb815f076e24642e18951114e1bdc09b9101055e0ac424543b79232229c37b813722150c7e1db83bb063e440a1ddc327194e47321dbd1f3194e442a195c015003a06740af4289839203041f3931712a9073e0fc8878839307240e7896a839303041f381c9039e278a0e4c1c9039f1d340e741c9851206ec0e7872f039203041f483d3139626444d583b705c209e41ac880d071a22443f980c314ee0bf446b8a2d01f21fdc48a4289839e1ce40e480c107d20f9c1f583d3123a24944a4892912420a2449489490bf217c430187010dd61bdc913428985c209e41dd80c3114a0d5c14486f706550a261dd87ef110a0bf453b80f912661fdc46e41cf839203041f483e707d60f4c00a801d039e24744a28925129224a4490827905c20ecc48c80c302be22941ab82890dee0cac3f782fd01ee03e4a8388dc86571cc444987fb100a0cac2af8eec85130fac1f3892906ae252439882e107a617e430187010dee3c448af910b100a05b4a2741cf839e29c414480c312d50a2606083e91356264413c89cb0766072414482d114d50a261f389e311ae0d5c09b801d002a0fac0af82e103760f4c75b88050fde438417e81f901ee541c48a41cf839203041f481cf12da269c14480c312a10a261f383e9132e265417083d3115a04dc1ab82890ffa))) (q (q (ReplayFast.packedGroup 6 0x27c44c68a03039a27d422588b50c6e24b43bc89cf05e627a429384150b761bec283877511324da442987770826124434a80b91cea266231bc98d037607344fa8a030b760bcc31b885b0b221654411444b931a07344fa844b11f206e4179859501f610444f48527082a135c4208a031007105420987310b76202a225c2f3039a26344fa89e90a4e104420a81c50896200c427884309ae16442c98823925227fa401c1cd131a27d450185bb05e627a429384151232142449681330276171c412444b8b460bcc4c680f701fa31b44d842f3931a112c1798a0288970bcc401884b122e104422585df0a8e23644118a7302823a5440984ef09d6252c4e681f901f2421a411c59d0896177c2a388d9039a294c397859b12a22652225ca1b039a294c41188d90a8e112c53994f50e062794410c6f92959112e41188d9093206e4397859b089626044a5444b839a294c50d852f0822105420985bd10ae202c41087130895208e4628821104620cc4158499039a294c2088413095e0adc5178a3d0b3211942dc86a5091d231650d81cd14a614c424c8985056d215e20a899090970bcc523480385e6200c52386cf0786168c0e284131096176c2ef896b11b2286c2d884990a62246451e88530eee124405f94af1359212e50685a32132104427788d509da273453986d724b1200e1798511839a294a179c7b11096200c4668511118a0bcc3a98a4085e71d3436781cd05e6251c46989970dea0f9448c87750ade226451c89a90d2a1d2a179c8d505e5200e4668511109623140e68415120a23ec48388df0a5e1bd428388570e9a200c48983c5102623cc74488f7283e238a466c511109622cc3a68970918b07342dd85c3120e22cc49e48259262273a288c98d0a222092425c98d104b1d4c4fc45118e9a209428887b10dea16ec0e68415109653d4381918b051614bc283885710061d4c520894113be204c74489c69097212c29785331171212e37a85bb082a141c42b87bd0ea6250446683e5102d20963a98a66902f07e441e45118f6207140dc95710266144474a8e7d127d1ec60e6891c8c6f07344c689e913ea14bc22645118e62105420985bb10a21442226c731082a104c2dd86f528190fc639885bb12e50e263a68a4e839b104440b854107e21134412845b039a55c40ae851923a20e244eb8983148e1bdc04a925b2882406a1c4c3f1102e07348e8844d104a16642a2852508221054499894501f6135c420838914e6264c36a8636871306e420a84130e62202c2df874d1471073622688170a8a07341c4893301f625121c4c1cd07e211344128599102e15142a088c5127603e40fc89bf148e1cc42e183e512aa04dca3989d6839b0fc422688250b3206e440b85450a8210542098389118a24ec0fc8a470e62170c1f2880b12aa1e9c09b9563039a275c4df83ad06d10e2622688250b32205c2a285250822105426b884110961ec449989450712251c3a6894a928b25144694933904a17142d08933129125163a688d8871311344128599037210541c44825889a06e440b85450a8214942e28411082a104c5628a21117a165407d84d71082287c5178731135d0e2620981f91df20e244a2444d8b8a2094226898a920724342518902889b113424c89218b8a5432412c44d09321714a86844d11f6126c481444d87e2205c2a085250822104c4b18825120a23ec4a485911242211c413882f130a113423382b700d64f3a2fbc59108ce17dc26b4825a6da0fc4a328093078622cc2d188170a8214942e294af0bba0adc99483d3133a20b44128985051625824c2c41113092676208841308ce11a42c8866d1305258e1f888170a4a17142088963108e209c4ce85a31366281c2258649056e17724d9c7f707e126762e2898a92c717144b1898b958a23fa4b1c3f1102e15044b187f71441258e1f885a3213203dc40b85250822105426b84db0b261b4c0a087f7145124864908912929316441f888170a4a104420a84131342050433386d3130d24862088415124124ce24c85dc87e326341f889ff0e9a280a1f8c3f1093220e62e2896687e326344f88817131a17144a4892d107224cc0ae89cf14060fc437b81f30a32462a499c98d126520e64c68949125a205c2a288b50a8227cc292815d139e20e4499c5bf140520e64c68411082a104c1f893b50172124441a88371072210c4994839931a168c2f889ff0b26262a1f8c41307a60fc450189990dee20e24a4c98d102e14944f489f90b82104c4ce88211066123c3478a028cef0f1433b8130902f171440b85c51292258c3af8d5514e5258e86e898d13f125262e2898d129235543a689fe929343742e289490b8a35544b149538372240a4a4c94912a606e43a785db0b42244a4a9c68f0b7e1cc420988fd106a254a49fc93f1226166451449af8b7e202a4b9c41512e526ae2f280ad2a35269e25793b09347031c09085e4933b104432484a30895265e5278531142d25864b0892e928b25144054995a7e6252a4c8c8fd2885263e0fd8288931b1d5c3b58a6c9317104420a8825108a135c07b80fd030231b422689b492f30c6c4bc4989885a54fc314873e930f11942fb84d492c326744b08a0a930b19242254961817e25824bfc1b9100d1e5636c879492f31c0c37d918a92e723f4427850892e33a54489496d908213524b5c94b1166) (ReplayFast.packedGroup 6 0x4a62499c1c1268524c6a3e82a6925f4e6c28f42a98552189c151492d8eaa1da46f54321864224ae6bf8d7d083e35ea494c53d15f1249e3aa8e52924b388c07d8af8923b50cc1534919879e15ac25e874311e64c7248bc14d0b92147248ad173230611047c4491383824bf2486c03f009206c2483c2a9054e011c5134905a8721e7a481c66111ff023c22c48f1920623c447f490391e20d9c1b18abe91ff2b3c1b28d3291fb376c6a186d51a7d23ee1af8c4e91f31b5426c48f7944e024247ac6911c2d0b362b6809082a3006425f948480f70de4112807b0599051e0a8814691e719f437748e38a7a2bfa29ac5350a7a2c0a2c4c58911c523a617580de91c7162c7114147828e008246fc7550ec230823fec75515090c1618282ef0f3e17b43fe412d8026001c09648d98ed21d5472d48d3aa2611f43cf4559aa2a1564a7348cd9bbe1d4c6f046058cfa19e430248c595460b1a45fcde10dee360245ece5b0dee36a23edc2e106b21f6a45ac8b519c122e662986f7192507de2a381f681630f3405848b58dee32ca448d547172d216e69386f705ed200e4018c1690af19a43358cd08ceb19d472e477381ea008202bc0570ee5212e37b8d9a908f362c703482f81f203ec6b048258e9a396a411d44126ae4d4240bc74d1bc1202e2cd8b2c8ceb19d46d548038dee2f5a3d8c5a328ba4afc020878187de239404493b48e8b541c465930e8e3b170434980bf26be4b3475146318c624d8233ac70310910e2638e918a862718a421640578712015c1898a608c6f104496445f783f64d7a2d6c0f906ca4b920eec3cd01560772288c61d0c361e7a209c045272907660ec951107220e3c052809d082505262f280ad0b5a02cc0838148889b1134a928113020e1042284c5c9097216a40de81f12592316c0ad839f281111360a695212a4a22441cc838f01964afca4188b08633172420881f10632316a1c4c7550711048e25c85a90dca4dec091930b0ce9112e23a879e8627015c189438980ae0e2453041018b9204041f5930f2a0e232c0f94319813a056a0abc4bf02ae043418c4415828a053c45844138286104415581ee85e710443a2414983b60e3c20881ef18b6052417982aa8823032c0638020881f0fc41f785a903de4b240aa857511621e4c1a543f18196547a1c4c76914d90d2e09093f086271d4c52c42f38aea1e4a10dc0cb134507361e183eb117d015e1a583130436073402b82f3122e168ca3290990786024c07b83890f3a28ba1c4c411082a104c2fb434b84360bcc1a5852714350c4e189834b84361442189c21b062616f41c483f1069604e446c434b80ae086c18983890b7a0fc409e89e507ce04cc179859503720dc463994f5072229cc31b834a87e30bcc2ca81b900ae104420a850912e6213c397884314e6245426a43898a520bca189c2f3071224bc294831287130bcc10d852712960c4e10d81cd00ae0bcc2098a092ae202e409987811479086e02b82f30822105439887b10b76086c0dc8595100621041c4840f0a4e0fc442b84d709aa04cc37d80f701fe1b4cab8892b0626249a207c5bb0e6223f4427805705e624bcab8813307e2255c29589d10ef222e21c4c7b10b761cc4179821b0b2a06e447e87b510061e9c02b81df07ca205c1c4828b117233349d489d129de26d21c4c21b0f620bcc2ca81b90a4e113210dc7b105e60e2410d840f11f6149c4118e7d11bd103e10d87f700ad086e1c487b10b76073402b82f3081e112c10d8a0711fe149c2d188b3101624d44a688bc84370e243d885bb00ae0bcc2088415104a06ec4178829105a2134422821b0b4622cc84c892f01ee149c26b421b80ae0bcc20a88fb11be149c10d9570905f073402b841108261194233866f0126519447491d111bd20961c487b1039a015c2088413100620a423284670cce19bc049946511d20f0482194d48897015c20884131452244ca3288b30126251c23381bb100620a2207c7b10b761cc40e6805705e613142088415082616844d086672a7e112c2928527081e281c767949e8897015c0a086d31342199c2dd82f30822105420984d51082211c4268803105e14240dd8465026655c449a438992ba0bcc2c887b10b76073402b841307122104419848f0d1e24343fb8a2487131ec422582f30b2616ec0e6805708260e244298777091e1a3c4928a6688970bcc2c985910a4a149c2ef8a1711f6540c503438991ea1ec20e6c2f30712164c2ca859100ae07344898a29015a51920e6c38905e616540e6890311f5073602b81410da612641c485870bbe149422582f30b220734208909901ee136c420884d2a1223d4511444b87120bcc2c985950b2229cc5179509122d0e2624c81cd0bbe14941c48a111436112c2ee85c7104624ba225c5a10e9a285a1c4c389147a128c536438989320e242ee85c70b62177c29282f3098a0734225854f101620940dc844c904b237c411c1bb0899202e02b82f30822105484c83c301ee31cc26b8841109a200c28381bb0df624aa225c1cd1462128c5254389839a168440583890b3e12642ef85251016168c225844c9017167c51e849b145d18de39786f310ad112e0dc88ff0936254a02bc2f3039a263420a841313d227d4293844b116a280c39885bb0c6e24b42e38779139e1bec283884f1016126402b85dd11f2161c4bf480b931a)) (q (ReplayFast.packedGroup 6 0x162c46c89290b1a16cc54d87a910d212742e945898eaa25ca253d1d1080b10143b08589125a24cc0e6898d11b2545436985af13e216d42c585d1094e307c84c81390a0a03dc69783e1195a33fc7298a0d06ca25ca2e8c1cd131a2364a7395150c461a144f885b50b16174c43392c5124a20f43b383d307c202e430483ac8b1310143b0892d039a263446c94e72a2a188c342865b0bf6179c2d789f10b161ecc2e881cd0b961bfc84c918b269e16223b0c98d1b2210160e6898d13e216d43b088d9114a129c2e88755183e37ac5cf83c5080922962c588a51396174c43487a911c62a6c49448a58b161ece492820102720f943d947618ec22492285c84f0a151d860e6898d13e2229449681cd131a129c2e888d9079e27c43aa8b9f080b04e420289b30ec20a244098e52880b0f9ca39840512e60d4c59789f381f24b724f8c52d11b122962da88d9124a162c10081390ba61ecc43383e107ca0f749628767017226cc00683ac881f04ec09c8bd282b30fc420780c7114a0d2c0908391014a22c40ac949a93931d544e449ed85a62d1a417c82f16aa03f45c549e9819e075a4f2c1f10942036a0ebc3ef259207bc2b483f1081e0554458886b01b600ec0eb49e3aa564e7ca8349e1827604e437a8bde93bf19b46f449dd86be0ecc17080fd1d01234e48188d308b127663b4876d15c1275e5578a9b15011596489948084ef09dc2b249298eaa24a24eacbbb0cde30724e8c3ed2711234e14182c69157032406680208d2f107ca5a41cd839a24b2091d30f07d222ac091838311a60fa445589d11a9601e406682c9058a55dc141869693a30f0c6089393116107364c6850503991d86100858b13660f743b049cb840e080459549838dae512a47ac913004107360e68984857b0b4413c83e108aa1a4c15e41cd925a23d40e68101131907360e68933840224963aa898289bb541c39983c3037a0f9c26e8933290123d60e689850b9b081c2c6c75511c516263a49198839b07341d6c76912d507362c683ad0b12204c2c3892d078a4c743a186230b1617342c789d1130a249434281cd2132196c07b84ef233223d45fe89cb1ab116263aa858893a3162c2c78d91124916362c683ac939f19b458049298ed233a2492c769170114d63b48e30875b1d5429a8af9075a24b474a8bfd0b6e0f844948925170a4ca41f395070816366407b8353026e33fa492c755075a14d4494892d1d2a2ff42db83e115f2273c49289d128e636644e9c13706be33fa4e8caf91ab22cb43d392c526be386a4e7c3c51026356407c956f1b32507c63f48718e3a2bfa3b0c5b70ec2129c6bb8db501f255ba3b0c5b70f6621c409b8d3a8a6b24b41d683c50eaa14d49ce8982893b127425389748a6b26141d687330eaa24b42db83e10ec2238c0de94e72a2a2344a83930f01ee0a7c4e7881309ba14d44d9943b026e462c38b8cfe939f541c07b89730a7a272e2db956f136627161f3932891c71da45cf476187c216dc4c288e3102651cc29a89b3026e1ecc25387611ca526ce3b48db491c716dc0ef898512e62cb43d392c526be26cc47188709367129c4d949738ed235da3b0c35f01f633fa1d6c3ad0eaa25ca1d6c971125a1d844e28755075a272a4e3c07f04dd0eb646f89cd07d61724a7c83db03e6102420589c702660eb41df8353153627243d5832d05c203e43d287f305fa1c3c0ca49cb8ec224b43aa88df23a2272a4e2c15d11bd1d864b8892d0eaa27141f089cd026e1d8429e87b3093a39224e6c7611b6d27161f39473265225c44e389c51391272e3b08cea93931d846bc49c78ec22e824e2cb2d0f4e4b149af89c4839b172408081cd29a123d634a88f4825b04b445849c58ec239224e1c6690cda2ac24e0c6690cda2ef24dfcaef083e2c0a4dec36510b926ee5c38b4d0d2a2e7a4dccea30d1e1a4c55e49b597821a3c5e249b3983e4d7c72349458092251248cc4b9123126c60e0952e8cef16ac33b4935806a4fd20c5c6c11269059e0b3818a8b5b0ed42d648d38086234a4d7c3c7299913761f384dc91cb0fbc47249ad8c364c1a4bcc50112f11f3613d87cc8ff7097c3fd460d8c2a18324d4c3750d1516060ce89d287b305ac2c043d78d7655fa1eac3d507b20f5c5e249a3814e0392371c3cb0dc61d0a13fc27d04fe1162496c76d1259267607d8d3e9333056c0f942f3913e4baa166c5a90b9214240528c5a82af17240ab82cd014a0274208815b03e10b362e4815713320bcc0ad8411059926661e4811f03a9265e3aa8ae48633237418c499588ea24124c9c6911ba10b36964839b059a316a060c239008e010c060497ba68e25ec15245118a2219324c8d0c9218a1c9485549858eaa26124c6c7690eaa1d84732498b8eaa1d8464f49858ed22c424a6c94d0a3d260e3b48c1e92ff289c15143178c460c5a4b9c7611c6525c63b08755162525ae3aa8d2e92c7099c205458d8b1a162c3aa8e328bc30f042f082a492c34c743a085a72a4d257636c8c0c92af186c9df45178ad2145a4aac3a101ea289a4a9c5ed260525463579190929b12f4380494b844a25264be92ea928f09f40484945958e509c3a34941807e00ec27b46658b4e18143a3866508d924fe01f955e927b05ec7af418ba75e3d7c7c2818b1f1912262b4857509110a162f482849277483c49a92970d5e4a7249ac6a90d76) (q (ReplayFast.packedGroup 6 0x48c3c38ef10916022ca4a8ee28ef717a497f8e708edf169c482472d81064f1a245c48b01163bc4a4a8c988caf54943c4841089171e1c09143df87ca1bd465743cd876609e41e6432585d6042ca4d4301859e30e20e5c72d20724d7c38587b50f521fc418081ca839303e40ca81c90aad048e0918c95064a048c74693171bc50c960918c951d1a048c6f19495024632540918d6f1616338c1d98e610e623a346f183c5283e36bc37b83df0a0a34a413c953105c206eca7983248247122c09194951de118c6318818d02ee3df2318cfb102ea4452091cef1078a4e74091453586ae26fa091c1231de214d43fb8753056914d677885051de23a548a48ce50ea634ac72188b31c590c464438ea91a55048e7788e950245072629a87a0824733948a481c902460c446658ef086230c44245c75319310c4609194950ef50c162ca82e517de0c4407b86d30edd07268a481c90577141477841c983920c149eb82bb19310c160e481230ef60dec245869d0cae0d648a7916d05a2221c69541c9824653d43bd412399ca45243a98809101e048c4dc8b0d1b6204dc1af83050fee2e6c1dc81c91026393a182ce2d0ade2522091c9b91012203c3a98b0d1b6235cc09187f7173603e47618277a6c218c4ab787b50e1e1f7a091ce2d0cda00947168d7307662c346d881372a46106c72b812317362a6c2cc89c2824738b46b98db105c22c341ab83e9078a1ccca83952b024603dc182939f1c9e0eac757853b0b221b6413b49c38f560cb42c587f30e1e16b24dfc3651a6d25264a48b9a937320243a9840b06de32624a4c9cb1c85221e3488d1c901f1d4c69585ff1c851dee746877a90133a346f3477b8ef6341a3fac13706be07223efc7f10b591dee2ff8dce8917122c5e5462d8c5a1dec4044761817e1a4c8f287df2759085e1b382168caf33dc2ff8d9c891733b42ff8d5a81830f442d7880f018111ce799935b23c90ba61cc83a105d2298a1e6c69509150a6613c82cf0fea1f642398298816309ec0588656821310c427a407b86f201ea058c3cd016202ac0ea8761020e22aa03dc07b021226ba0a3c09f113e051c03b81b490130ed4a084795a93a518c316477d80ee008203dc27b00f51d8604180da8ab3042408c802084e30d3449c827085e716bc96d94e50ab101ee03d82f28abb15740f34511844a0de44a444c7896a14a43ca4493a2f61a1a15ec4550d2a0af2232c83d16210af62c887310dea12d4404874a81171d844eb808b0b8a0af423282b712ce20f2232c753057b022c3b089d7057a2c4474a89f723a23a5424a868713862acc55e869d0efa0b4491142bd857a4db45428af916222a5c57f859908aa127c2e084931626119441a917b0b822af405f89b888cb0ef4334872f0b3206e44158887100e119482084c729262c0a249caff0b82127c22a850513422af433394930efa02fc4df8493274252d215ecb1115f227e42828a97156627a455e408b8ec20af404591d10a22141499383e70ea62c1c54a8afd157616d62c18ad481170af43b0808b08273a54288408b857a1d844eb808b082616d4288483d8e9a2c3a2dac505134205042f386230d0a17ec37f869d0ea62c1c54a956915fa2aec37a8695017e40ac837956101120342209c4130a231d342da4413878651940a088d1082627f446a90dd0bbe03641458511107927f673984fa857b1d8415e91d1162227e454b8b09162214149938abd0d3a0f9c3be816315ae1c0c09e86f922750af63b082bd13f73a5458889f98ebe2c4a15ec761057a2be24fbc75f15ed0af615e875f16210af65888a9716122acc5898aff0b7a141424f82bd157923e625a88f893eb16e4a8749f38b2211aa4f8c76b15c927a64598afe933317244cc49d793ae2c2a459c49f0b820af21aac355153d17462ce84f88a173a1c28541018ec6040216fc3c918da04340edc8b103b504063ab8b12811717342e882df15e62c2c4598afb011629fc4e591d11559022e080808b161a2c144bc8ad293af1d4c58649cb8b3219b404a8a9b291a11aa459c2df152617342e883c515e62c2c57d871d295e2ae22e8cadf05bf17343b082df22f6174455d8b1123a24c9c54a8afd07ce272c81c45d185be45ec8e885d0915f22bc3599458915f456c362919e8ba317444f442df828226843118667078a1ccc34285fb0cbe22bc57a8aaf16221cc42828abb04f20f8c4598a8113ae06e41dc87a7258a201416f802507560fac57e935f152922ce17d90dd27ce102a457c9e90a0a0f144598753157a2a144578ab293d31d4c57c48b3916652bc2e88ab7151e2bc42ff8aaa8ba317443a98a968ba31d4c2e849d18eae2c424e5c6f715a91d863b08b1112e71d5c5704931a3164bb48cd8719234124161e7874726f64e1a474c6b5233d238e1e7867d0c3a1d1a452c38713a20e12438c27b07da23a2433c71b1f65217653d8add01fe2b0241ec4cf0e361ece3628fbe8efb1a4c3488afe8ec31dac3a98ae48b9b17343af8f548ba321c455e45cd962616d63a98b0e862f24c41d08316882f105c87445b38272155a2c5c3570aaf27cc59645358aae1df226ec4dd16a603f45bf44dd81f203ec6a94435880a1d5429a408b8b5e4c3c6c8815907e227a404e84dd053e022c21a8904894f0fbc6da44058eda101224ec36110b91016496840529f217340e689f1094e) (ReplayFast.packedGroup 6 0x24ce3368be2902b19b440a492d925a322c36b8c46925b1b5436c8c4a925344dc83481e1233d249e3248c64924b1d345e849238dea35e2482c71f255523e63af8db68b271d8c2c947698ed222463a987571bd11da66f6876b1cc91d863ab8c1e8eb333643358669199d174e3a68bec8b971d346ea45ab8036369a2c9c75f0b1f1d346f5458d8cd619a465c45898a52164a2b2c75317d50bbe177851a859b264c166452d871e07ca21ac7330ac90b36684868f1a05037616680dc880b03f407c8b90879b0e0c20542b18c7a0d32087c5d31121015e02f81608037006c49680570b1224b41589495131a275c4c283c50fee16aca0f858d0e86043c1da8b2f01f21b4c17083572745081e1f5945280af331402b410f93661d6472640bbaa4e4eda00dc5cb00361ff4282898c80371da4202858d0036261405d8589131a24b41e2810f154a39320fec3dd0ec1043e103858f0869006e3b4892d003631cc1e2898c80371014280858d0e0639341e6810f124a07f400d43cd9c9a10142c683cd124a07f420d43cd92d6393449684050b1a06e4a4a91d112ea24a41e68c9c886b14b421a41c986ca072246fc85d0b162672449c6f50df236122c5c0f901fa2daa21ac13b0b15101620287f71126275a202c4352a121014449c43510533644414476185a21d8221ac5cb121e1fdc21a840b12e20dec4c54601817e224a202c601080a2762414d50905e51e362b0848e8d2f11544fa88290d2d19fe33f878c81bb1e741c785e5015a03723c3c9c90f0e2f0a46cc99313d121c600c8870914f05340d845a786fe06da27cc5a709f2251427a48939b9a370c6bf8dd708aa31aa438c3790ab226ba2a5c54b099e0fe448a48699d2e036a2aecedd0ab9164e2c988f8893b081424e48678b8233d23c9c0110f250916066824483df0de40f7481f8b2a3baa402c5bb29c51ff64968ef0826b029c09a41c1838221c205dc2f10175015e1788056880b116c202443582d610d2332c3cf0cc905460e081508f2700643c947358e6a224a3ecc0d71d2d1eb60f091068f0f27244da47378e6e400c1498ff68e6f471439b92168ee354dc31186ea8eab19bc4ef471b91ce541a351c43b1f8919c60da80eb025d0c960a283248c5b04bc0e0940e8a87150c31641438722050a316c4b9122d17fe2b989048ba71bd437c8b628b6f0b841ac862c82b3270c0ac42e5910e558499980b684870a0405e80cd115a535c010408186f20b9412189231dde020401080c9198d0d76599835d1669158e30693251269115e38284aa85c70b8c3818ad110922c22140c2810192115c05080908a9b3a4c164453d8dea3162122c079048a01a225bd55b10ce1c6c33844a988b251aa20bc56b29750eb635d8c2a86d305c449e42e38a021c0c9cb918a85070a0c165429b8dea272a109c6852b061612101c6a304061aa435792a484074ab435d92a68403315c37b8c9c83ab253428e413584f60f1c79340bb821e04d405d41cd914e075209ac93312e224cc0e6813503fa39cc3fe41e7827a44ca0e6c1350406265a05dc057021e24b405d8971102604d4a39875516060a2456b41358eaa2a5a05dc92d077e0da402b810f125a04d409c852d0a02058c0e68703017614042e585512265073608780570a02058c4968135027214b42e58416826b51cc46f88130a02172c2a681630a5a43a409d876917b5015e46c892d00ae116c5f081cc80af015c5f0892c817b038c07080771159015e4fe80570402261202bc92d00ae27f205dc7551399015e1d681cd0fee261402b853d1309015e02b88131319015e1f085b703760efc4c6858d0b561e1ca6d87430b1e09e41dc86670da60a6c07d822d04261e9c3d587a9258a2114434935f03d2079c9b084db09b2174c05d80bd026a108c2b184b7095220141718a3300ad0a6e14d85ff124d0a6e71b87591c75084e1dc827907c206ec07d822d0f4e1eb43d592c50fb221140f481e726c2136c26c80bb017a04d42b184b7100a1dc41718213103e015c54c803105351df603e877c9393272434a8693183d27264e48c0493fb043c49249c98d22300246dc08900411db60708db901c9086e05782a683df020ca61404b80963b6a0accb4305aa2d32087c8db021e3a544e4410f91b61db44fe40dd82b2086c08781ef1d3203724fec7551a89264e34a8992917f1bd445f49f7996a213a4f6c6f91b4127a63498dd491b7236c49683cb2739236e2e588db121d1e1e3c3892893af10d44c242f78e06462c17b86f910b5272e45a86f9196d270e16789ec8caf39243498e648233195c08c8657029a01f40d849bf8dda26e6020803b01b525261f094308ee701f40d38772859b086c16648e187de2382482c39101e9221e005800702d121467d7916b030242c2407d1971f220624848471980c64d340e1455da11a41c40be8f5e8a6b012421844619f32063c8e241e380121182091c1230f0e078a245d48726d10aee0538e0083c7078c77893171dc90ad6399800d25be033434441e38576500440781231de2364424581e323a20ad21ddd18b211a1c6484742b59e6e1d4c6d78c1903f20eea0f1c48b101e14d40918ef11b2234ac5cd8e2d1b623d142cc91d105c22e6c1da816b056a306c59681370f4e4b142ae81e2901f048c77883e7079e1022404c007024d1f7e13f85848f4312d44288f328917)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c2d1936d261e33a404983af059e0a644ee897105be032ca1780671a5e1be434e83a88b57048c51b45498b42519a244c5c50a8a3552215c5a119f5100e3a981230ebe27f20a1ca3f2785006e2d588bf0246006c03e81a3035206b448783eb17fe100c0f985ff0821006e3fe88bf029a050c258892f01c6033c00d869d24ed050e45f85ab085602a405082ab02862ffa215c8bf0b56036c21581438822266c1f5854902861022215c14d117e036c067869d0036266c2d5848908561522244c3eb024628d40f98489145a4f0c8e88a3e945b28b47e14a35834a102a516d2890882495a4e6d28f0d764a222d5c8bf024616ac4cd890e8b57053445f81230ffa53f420587510ebe16aca568a2c8ffb22fc3fe492f8946129451a48bf8ed622fa48bc6910d26368247ccfa123fe10fc8fa48c99f4247fc2249200917f01cc08c877900e6265424a88d90d3a1c0c453d2930fdb22fc4498de08233151408c4657894612946e0414d9a1a01cc1ed411982ba12544649525029a046448b80c7125e12fc010877d114e06d4023837f138e273428f41139192171c2d188e70226104462d43db8ed651d2039c75307d601cc9608e9507b61d7c6bc43db8ea6290474a88f914a20ecc4ca827905a2125434e8753141202e474a94f907b60b843af8ba10cae06e478487ec94a3474474a8a42949f489436092a294933f540c090d494834f4c039ce9500e5258e3248c7090971bd442543cd90e60f3248ec75f1c6508cea9f891c809b035406b804d12c608ca4cac9951d2a12543af8a40932b1dac24a8a48886b055c2d185c70e665424a408435261e26540a84a4d840a0ec46b84a4b8ebe2242524c7531a15291e5a3875316911e3637a878c948b523c521c7530ebe33aa520c7531a6128fe2f4936294032804651866f1a2d280633586691941061e46781871df63dba0c3c18720e641c24fbcb450cd62e0a4e0c9c1177219ac5fd49d593aa2fe24eccb47139e2e024c3d15b209e07848844851a14a45640c08fa4909b18c48b648419f9205d4895477390a21dcc7c881831ed11dce0c3818d21210eae3a68a0086830f1c1d58a750682029c3b94805a6d64eda0c5c18b12761ad436392b48ee70e44763448583421dca10dc0af090a50cc10d425380ee020c12942898a4a0f2c3a186d3263a199c51482891ba237646e38ddf096a0af46dd46978b222104a8b881f13b1101e42688051bd50f4e2c88986857b11542c8841f0936261a144c52507963a543ff808b06ee542ca7a88bb080e47541e983e90512302c71b8e4b1ca6368c2c18d20851327dc15e828917f22fc45938697183d0af634e8e25117a380c4db841f24dd0a262e081bb051236d46cb82bd19f10a261448473051602fc6978b4d1a2e1a5e24d869693ef300470b8df71c7a367c2c8841f096a27dc7994a3d9a42160c2af4a298a4a0f2c3a186d3263a199c2e28545011617744efc499056e37446ec8dc71b76164420f94b5105a21147a484db13b32dbc07b898a92e327645e694ab1aea25c474a8d4093b328f45148d6913b22d5c51f81fb1a8207e4564850529ea35dc4ef8d5c945327645ab8a3f03f635040fc8ac9042a28a251fc31112e23502188c311147b52ac6ba4311945235dc15b850512ce357467785c520721bd46b4401b80360c42180c01b0601048e00d81228117006c045442580361092115c01b045528ee00d8d629473006c9ac4a378036397a51ac01b1c2928ce00d8d8c9463006c6044a2f8036393a516c01b1ca9083600d820c9457006c6f14a29803635ba512c01b1619288e00d8c489443006c6144a1f8036318a50dc01b192d286600d8b74942f006c64c4a1180363252505c01b1c55281e00d8b989407006c7054a018036306a4ffc01b1cc127f600d8e6293d3006c70649d9803635bc4b88d41056e168c6bb856f13b21772192d511022e0c942a3809d082a1df40d849df99de160c69c49d99aba17146778d690b06271469c49d7a54e418c3c349cd92a64c1a3c6c68f0a5e128c3c649b38a661c7c94149af8d3626cc845908f0d8e420a00bd309002e26bc34049cb894a128c5be49c38036022c10281f911122f8c24f8bea936b2dbc0ff8b2693673f8c841907f1202423a2e9c5d30f9b1d8c3e645d3840a174a00bc017135f0f044cb499d8ec61dac5ce49978b261da2375d3010dd5174e0fc85d28f9b1d345b842eb912207fc1028b28802f4c243e6827b07da0334344889f05d60eac97f9417002d1a0613d868125e504d60048007026a03424c9c4a324ed26363db87750d0522464488dec8f1b16e43a5889911361dd43bb878d0a0d169651392ea88030ec420085a4846b08d414882931fe5262e2d18c6c8a97152c14549859a2637d438e8df892bb020c06c93d08d2f06e42cc873108aa1a5c17f895c8d2f343c34b8d2092bb2fc434b8c0a929b25344ae496b8eae305a4aec75712b9253600d8ef10837106c4b5876b0ef226043ab894c92d7106c3bc8703092a25c434e87571a7625ac678441b8ed61d844b8897506c607ec3ab841b1b6a32741b9916292eb1d5c5cf49718eae35da2fec59f0bf925ae6af86f90d264a4a4aec76b1cb5208672d8e11104236d24a6ce5b1b6a394c2db8b9e927b302c0fd8b8c926b24d45e486d5179d24d636b895c80e33e548d0919b00e245321c4c3891cfd) (ReplayFast.packedGroup 6 0x3f62479d0b5218a10f48614735885a54fc54e430f86ea0c3a315cb5d0dee2e420c8cf6b0d563d9a0c2c191030606149194191a18606448554401a4f6496c21c928c8327175c28a417fa82a176a0bec17d224248cc0bd8fbc82fb05fc886817d1f5505fe0bf81931eed0c5e102840085771d0c98e873511e508be1e382bb045e0c5c151436b86d618aa4bcd0a303023e8a4bbc97719051a463c38979186a1a446434979817e1a3c61f4977a8c22eba221c85512da110c7df496d888e111493e48559f7649c422492728d2b30ec641869519391f7e3ef82148d2721544da86970d262c5c0ff8b4a90ab21540fc820511121a4c5df488f97ce0814591455d8aba25b458f45fd895e17f23f0c1ff03f2223c5b68b4b16d204e43f0496d840a2f8a24fc9c3136a1a5c24f8b1f03fe2d9a34bcb2103fe2da2166c697059a37aa4a4c94912cb1e1c0ff8697111d25264a4819102ee44c24a4d24502f24452497c56b2381248617688d891f744440b690ae91430d9c47d4769a7764bba301c7691142180c4bb4911a1da3e440b790908c3343bc0b790928c2f04e46f046158c2e451c30a91408c2f186430b917c91ef195448a48d98e06462c29ec8b90df214f245fc2051339223e42a8b6e911b26d442ac20503f22faa418c8310fd915760ff855c906308140874801870a0c3a2aec1f916cd062670e8d950df6388a0b9cedd0aba05cc0b7818921d105ce7c681731edd1ffe0408e4a8ffb18a447647df8fbe34643498e1a8fbf1a443478d148faf1d4c5f647a18ea62dc2199c4af06651da6450925308763efa397c76b0ff91a5e16688d91a150bfe5f58dd1042a11545b785991bbe34246f5891105fd17fe208942e8bef02fc56c89488b2f1a742cb45af874e1f7a2d5c1ad0bbd165e3c3899317c9163e2b693da8a23167c56284870aea5302263cbe31b9634046e28dc10b0635f223cc33f29ed0e961d28ba908f2490a1dfc54507510cce19982b7016a022c199950b03be085414583bf098e2dbca85899c898f085405a808b0666077c14583bf03f6163c44844a780ee01f406c80d711ee1df2203c9f512d90efea8585a110260f2c215931d0da6199c89783a903f637446ec8ddf0a6e12d415e43a996de21f45c94333816a022c0918be1147228aa05ac9ff066602d40ff81f9042a0adc5b78ddf1b7628342d1936d0b8a37642ed8cbd051214e43aa88910daa277a199c0b503f20ccc5038b930b8a259c182433383f207fc05a8333262e323c0fc81ff016a0ccc98b83a90b5e168c4fe43a9a9be2842199cb6f145624846ef4305a9522e7205ac13903fe07e410a8333060a02d42d583a91bd22dbca8a86d3080e1a5a1d4c5ab06660efca399317295e157c86e8b3d0b460a247328e450b0634b2199ca0d16de0efca3994af170e157c5a68583173d0c166ec83bf28e652bc7298a3d1c6d02d610a85970e5e16f40ff81f903760c145b78a2b131603dc6e884550daa02d2182c1f9042a51cc2af85970e5e16f40dd874d0f4211547234215894e38941d48e31060a371c10a897928e6365a10ac33317f2129c1d483051b8e08540458a0b03f22e0450687ff21b9129e718924d094e152450544a79c62493418283a9141615042d08a2887530c146e382150116282c1d481332ae22fe409c8e250b8a20c471785a10282536c31184a70a8213ec37789190d96148a253ca0b060a371c1d48133042a022cab88bf90272389441885491c5d0ea64b88e31042a022c505833317f20f944188e2f07522e0407c83b503f24df43da87a91df2387ca498e2508370d9419443a9860a371c50582fb028243746c884ef09f50cce1828dc71d2a223a14cc9651d210a5e2989120842b0ccc10a8971077e0a5c6398d96852f0a5c5058e3112f23894244924c852f282c10a89712a160a5c14c421585e20ea45058dc7042a371c20d8d9729ea223a20dce25094e2fe4a7c8b810b6e106c70f44a794163a2440088551e66223470f441b9302282a1d4ca0b07522e042d1887d225e38921d4c3f5038a253450585450b8a1d8c6aa8e2e8667371c182c7571c610a665058e3107ea0a643a68e2f0b420a2486e42999b2e282c71882b70dee151c9d88df11c4a1c0ca56429794161de4a778332810317fc4ba88bf053202044e8821d81f6085a040c29903f6131c4b88529096a263c1d4892f01020f2c2d08595076207ec3ab842b263a36d4723866706da0c142fb821d061a1ed43d487d72a9a024c64e851119d20b3c13c829681030a640fd84c712e2263c3ab8db51a5e020464e4299917e0a643ab8e10853314a425a876107520a642ff83f50a02106c3b187570ed239f421585a1079638c472386d3263a199c15e429987521d8445f89d1053229343ab81330276129c14a487d93ba21f22ffc1c513ba17fa4ffc12313fb28dc3a689fe90fb0ea44fe897110fa25d24fec50107ea0bc42ff894d150117fe2ff95091052022a43ed50b10fa022a4eec29912ea24bca8380f7042e1d82497c3f5132d1ff63b18c1c8be325c407e8b8c85330ea42ff829907de17c44ba42998bfe0a642af897506b605ac29987fd117f1d5c72947fd8df2140438183f5141a0e0446a92468bff1d8c3ab8e648753048c51c42998532048c3b18a3685331d5c1fa829907de2e7c2f88996853312543ab85010abe1d8c5cf8d2f1cca)) (q (ReplayFast.packedGroup 6 0x450c01386bd0d7e47f2013c2ad080a08843e387cb0fce1e1416d90e1004e3e0a1ebc28b0d36422c84186c908490cde0728281019202dc02184952766022c30186870516244419b883f29261a2c34d8e84866f439487090df07ae43aa00fc3e9081610241c980cf079a0a040c8801d072245ec994849504ca09ac03f80d31156007ca4981632935007e1f4808b10e64c9c156801f066d030e52380f903f22ed200fc95b0d0e119400f8a4501860a3c1488fe6803f17c43438a450676007c0fc89ca88cb42241468a430be10cde14589ae85030b1412f80e283230fa420480cf079a524400e8391092a064419b82810b3e12bc562802129be15cc83643378322033c1f4801d08120e4c1c88495086210bca498163293622ac97f82ca8323033c1f483cd003a10241cb8395081645ec9938495001201fc9d9804501ca036c25782b701161a1c0b985d70baa0cdc26f85851206234c1308190866f033c1f483cd00fe0114072801d092a4ecc257808b22f64c9c34382b701b621cc4cf9353138e51540c8c465056e28a419b816d02ea0642232c98f07570eac0ba816f21110eae873818120e90cde15b8a2912f2080e35991368287133c0a182b70c05050e36281098d7e4a1a00ec3e9265221cc09594930b3a10241c9840b22f64c9c24a80cf079a080c08481430bbe177427684650e0625c497f930d0a2e0cdc04583ab124600740fc8bd10dee2f1a232c2c704be09844b886030ea635420a1c0cf07d20f34101932910e604aca49849508120e5c1ca8393081645ec99384af056e022c3438337028603242498465058d124e095859d25fe4d5448485730baa14d427a41438256167416282cb0286097c97f890901b615cc2ea886109e9080e06783e9079a102424a932910e604aca49839322f64c9c81a84ef21ba177c2579305265e022c19b820305964bfc375420381ae09bc1019455115d042606783e9079a4ca4439812b292616742048397072a0e4c205917b264e12540848ac51212177404582b709260cdc0a180c91206234c232c261115e080e0fc833a82870b14165825f0fa6036a084c0cf07d20f349948873025616742048393081615cc0a182c50596097c07180db095e175402092ff0211050e2b980cf07d24ca4439812b29261c0c24a859d22f64c9c0a190dd0bbe13d425794790092022c21892ff0c3e080c19b83ab115e0a2c0fc853110050eae8c5929103f2270219bc703021e291c94882e3939e27da0a1c3e9265221cc0959493019202e42d880cf0e060f34205835322f64c9c24a85250baa13b41718337021e462c145840104d6050c072851711d50cde1f4932910e604aca4980cf092a4c9c19d83ab03f20cda1d5c75313f10cee3a9875f18410cde381918b066e1c2c8c943378d621b2435e86c322b645643f4915685c704aca4980f707561c0c19b833b23160b8c45e956f02723a846d943ab964e2e4ca58855e86770cdc0fc8464866f307439c8a94819f0fa43d780cf07564c9c2b794fd265245ec9e9840b08120cec19e8393072a0e5c16383370b8a2a8a19bc2c5058e12541568ac50116240c4848337207e034c06b85dd0b3a1a2c20284ad219224d40fc86d70f831b645c744ad9fc6420c84a908b20fe1b242564337858e0b1456289031212022c19b8172884b1094488440581f203f4202874d171d109677a908b084a421a19bc2c7058a2b144818909092a23143e092ff2926144c19b842d0b0a175c301892d8d360a2c742492582ea3da2484c12b09d2525a44ec5ed1e9d1eee09581668cf71b5c36c8e508adf15bc1f493270f5e4ca44fa8b588adf0eac1f49327092a1ebc2b78925179d15be067840b06e20cec1f493270de61ebc2048393058e0b1434680b90ade170c1f2874b113a1eec33d81f90e9a2b2a2b7c3e90756102c1b881c5264e12543d78d79159a24240958d670daa282a067c0cf0757102c1d5836f0246286a067c7af08160d4c1b78371092a0fa499380cf13a20adc2b74923924635aa2b7caa7193e2ec4625856f07ca2cfc0fc80f9065232449d8868b025624b484a49d18816033c1f4932706e227f44e883e90ea64ca45d049fd87d24c9c3a98b1293a30fa499380cf092a27440fc875318412746205836f07d24c9c06789d113f928a68ab84930d7e46724fec40b06de19548c149d18c9231da067c7af08160dbc1b889d1019e24244fe4a11a4361a9c90e449387d24c9c257849293fb1d3455449db8b42048a484d493092a0d4c39cc75f0e9a4374a558e5b183e149407c813903f23a821d5c40b06de1d3450b40cf93a2102c4fe89db019e1d3451740cf8f5e1ce451d868b038a0dc409580fb212a0fb40fc840907260eac1f680cf17fe0ce448449db93fa1ebc39c840b0d1627440e2837102560dbc24a89db141603e484a81f90e9a2eca505c7390d16282c07d874d1acd282e84a81f91249276e24a89fd13a21ebc39c893503f21c2c8c5401d8e721a1ca5589db003927f62058371011627f4257859f140f53842ef49fd8e9a28924fac74d16b527462b7840b06de27424efc64b010927463a68b40846b08d47fe49c3938627446168c7c93a319ac3348c2693870854a388c2a936b1ccc4cb499d8a7637fa46fcdc90e9a372a2c5c8df0b162d3a4c9d1eb22aa060c85047598eb237f22f8c97101f217c24c7c6b70d56) (ReplayFast.packedGroup 6 0x110c17083590fb615bc2b585ad05fa2bac57380f70ebe15049d884b9265611bc576456b863e142423087db0ad515be22183630a12118404585ad0ad71b4c36b8141292637f21e2c31f0b8a0bc41b1850909ea085c0958ac501160d948429469211e1c4c38f918b212a1bf4a1c868b078a168409844f5a9260c7a1b1cbe106c6266c145831f0a8a1224a49868b134a466c395872722de46841bd865486c753f41b18443063e142423083d705163a544c0856b0b6e13d46fd43638b920a2c1b18d4d0c2a53d42b746158b920a2c1eb45c987d63a5497b85c39a9a15be3af8d4e8ad7053470145678ea62baa2afd493018114262af87f70a11157ea828dbf2a0a1424a8494a08a1354142af828b29f214222afd5050abe14262848dba8abf142418f82b70b464ca4a6f83e707ad0c7e18f89e88a871afc35b91568a1354140a6828b09ea1d4c6df8bf50a0a261227ac75325851276339844283b30fd42a181d91299105620a87210e16241220ac41525761c5495444158e261c9c95943db8e161c7c86c438da92625bc1eb431183be0a2c18843458ea631ea18fc12322790926688801d1b7908766a393a91bdd085e07b82fb0d3503061a28dbf2a02381c1248aef018211841a28dbf04e2087410b8bf513d20e3418f8e7d1be90e361ed8d51043a27a410b8bf50a661eac3d2849d071a04cc4a1844287b708744f485a107620f2c40987431bfe1b4c2ca8eb31df1087607c80fb07b5085e3b18217043a384c07c83db9bfe204c6a8434581821184703824915de14cc13889e907b6354407c83b506ca0d145fa8139065226f4750838b0f46384c3f8876502810d161248aef07b635441b280c108c203e4703853304e227a474a9571068a384a1edc27106c751cc1eb427184922bbc4f4828b018211841028dbf029a0adc9f9888b0bbd09261248363051609c21b1ce9525863842138d4fd07ad09261ed8e108183071470380c1051653e46df814d10f903061eb80c11b7e0f0ca0f8c788183540470389e907a21ec45fa80c109ea2bba060c9e907a21ec41458c790b464db496d832506e6020c9879507018235446ff841511ce0d8c36c824904e245ba27ad059042d0da60b9808a830f233c0c3817706d112b625690c089a315d42ed44c9943e0d8451144ada18a10e485a4493830a1bc2232c7d123fd1186a5e8b6508c22de44b78465163a11845bc8a19297a2d945bd83e50b861cc42d094db03760a2c399844307ae1bdc2e2848929be524c8c585db14fa11dc5b985190a2614949b0813713a6439475685850f7a132426884530acd11960a68b7688c31d345bd444388c235ec2218d9288c3363c0a6828b1466007467984611b0e053423244619466167c257849305161182249ca3300e6363a232cbd50e3a3622230d4df07ad110e3ad8d8e884b394c3ab8dd8850711643308282880b10c4abc842e87d31b0c90d43d78e06462c42386f50df2364a1e6ca170ea627fa1a2c1331d410d0633d8970866f3a2c89742db8d120d02162d52b0b9214244f181f08503056c2914273a62216b2110c36512e106463dd808a82bf27849cb41438e0622f437a882080e301dc242405b90aa110c4b68fbc804f4a4452786a90d4e484a00fc275298e09b200ec0cf07d24ca48bd840b08120e441c9801d06f6007c013805b0216046c45593492ac221a202dd17b07d24c9c20584090722007400f80270d0e0dec32a887328de069c9948495019e4d5c0e9814305160a345238ca519861f6c658402788160fa42048391003a007c1c9837b10e645ec9938495019e0ab40af935d034a068432a86870322050c14582210d163a1413985db0ad6009c1a2805b00e1009e05c802684e70dec32a85c50ea224c2110c59d110252620c8c4950442524c443877b0861057e20583e908120e4400e801f07260dec8bd9327019e057c3ec86550d0e06c42a38191028608863bd842c832300742a3840b06f60fa40678873265212541458c6f188a2cdc3ed8c5082bf102c1f484090722007400f85df0a8e06b4072944101c602e42a2837b264e4ca424a80cf07d221cc20580271dea057c11081912ada312a110cba701fe2c520c8c3530e9a316462694b11925057e646874d19150136301802798de2eb4628847318e1007e2578ac50486177c2b981a5035603d200ec3e908120e4424a80cf003a0f34a488191003e167c2578ac529be163c2b98163090603d4456401f819e0fa41e684090726102c00f802704be035c162402787d2102406783cd2922007c8bd93270d0e0adc0c8801d072e0e54439840b265212541fa802702c64ecc0af949300321a2c05b80db009a050c496404da9261a1c04582ad04ce09844698193009a27bc47c86bf203211841478237018642ea026c68701160a2c34d880f04e61d62013d17b07d24c9c00f86870116033c1e6801d08120e4c1c8840b02e6175c2ea804d04c2009c16382c51156240ca4d89b10a9d01360c8801d092a01340a1828a809b0adc48886b71451009e0c880cf07d20f3400e8409072621cc205917b04c20134162401f811606441f48409019e0f3400e839310e6102c8bd9329264e12541fa82810192007c07280b700464ecc021833704c20b1c9fb80270b3a17742b9930509f9009e1eb8ef5004e05b40c080c31ef63dcc1488f70804f3bd434589110c2a))) (q (q (ReplayFast.packedGroup 6 0xa1c399816f055a007406480cd0d1207bc026800f1346008409a81c12632039438180c1081e0a2c471864d0caa18bc2fa85f30c7a21c43778459129a1d1c18f85850fda0a84079920921fe0b5c3f287e3268a1a7c111823f234904d60b780cd0192048c00e855b0042070409a838111e209b617e80c0826b05bc06680c9004201340f7855b0cfe276c399813502a2153a09ac16f04f6156c1e785eb0be619e415282250c9e0a2a007c04d03de05bc0668689019209ec170855b0cfe048c9b689db079e1ccc136812b026a29e4010800f2aaa161422c865d11da15ac152426d809a07bc0b780cd0192156c33f812326da276c399855901ca029c145862d11c6283c326404d83de05bc066868902460f3c064801d04f60b8405c855b26da276c2b985c5263a1d0c072867d113e0a840e082bb01be0b0417380f5076e06ac2b7826d00990ede1db826d124115be2ac85b285cf058c0d2826d0b910aee1e7839905ce0aea0f7c16f02460074170855b0cfe276c1e785470a820a2c471864d0caa18e498481630e86204c27781ee82df156c33f812313b61ccc0b785470a820a2c471864d0be615bc03187190b8e031c0f680e508b24ba444f456f824605bc060855b0cfe151c04585410b163a540a0856f09de3bd40b681811eed162e4ed855b0516238c091816f0c9a17cc33f936d0e6616b4344858b0b8e031c0f980e508b20e6444f84e92935162e2a3808b0a82162a2d6c55b024605bc33f8547011615049b680cb0b1716b42b7c69d230e439c20cc787027226da0b7c9db079e1d0c4ed855b0b1616dc30180d10516238c11481c3024619fc993816f0b6507be1c0856e82df4db414580c10caa530c0f793c5011616b477a90e7083205bc7c546158a4a085430a80fb0849185631582bd170d16de2db8603813e03922e4c655051516de2c5859b03c6156c09189db04520a2c2db94e1292a19522dbc3f30abe156c14585b70b9246ac32a45c982464db4094836b0ca9170e21280fb075116de4ed855b0516238c2d9d5270c9916b6045869d093e259442045a186e619522cdc019002603422c5c969024515be0d7808b11e2233a2b5c57b08b203d418694388acf029c74d81e28ab7156c2afc9db079e1d0a2adc62901ca02bc05384308a531a444bb450f8ed61d4c30b8bec8a1b1294060450b8a161b1436191ea8a1748f436491ec8a1348f4358924889eb1dac3d044d997d604e46ef44bf8fda020445e449d8ffe376224ac6c712a111be1b38c6488c3456c7d38181214d110e4b885f101f24ec41d4441ba2ae23a48c64419883245ca207cef501810fae56387fd08610f5e2bd84bf128e00821e2c2690ca90536a73814c84070f143628202878b442435591068777133c06043b58c4a4dca1c6d13523390d8e29989bc86b305ac2c5434581f203ec6544097812e0a4c7fa829120310a4e147829323790c7e93c86a324b1066e59680f903350c46450953a85fb48c4a8e922880b7016c06042e1892a0a5e20189fe8517180c0604271896e0302124c41f018108b6287855b0a19087629f80c0842f03046c08163081e0a5a104c529096a11542dc850a832b4554356915a829b4c7c09540c1a91603040ca814d0246280c3a68270829b030414582e1029a171c0ca83630bba222c86e4195863e030414583eb0a120d8c74a949310e61a2c10b812b134a4322060c31f018216740ca82e127e5030618f81950b8e03041b1850908c20874116894f0412153ca65824884130874060850908c208b44a78195041209266f78a9b23a2330a104c195063e0574221822d1d2a55c42e380c1299614644248208845b0c7c0ca95710b8e0d8c04594cb0a9e057428c8443280a462a10ec1951d2a03041b1850908c22bb46fe822d23a233220cac249043a0c7c0a089a10c4616840ca83630a120d1410b812b2a4e19dc32684af29c20eea10ec2fd032a534c060850908c20d1410e8599165a35443a98310868b09241c6831e865303e420d424985fa03042848461068a202c59685991be64ea46fe836501f2534c18f950504920f844d383291c090d160ca85c285fb0d8c0ca8ac306c6142423080c127522b9c18f8aef15d61d3c1c68aec832b0d8c1a28aef068a534c17e81950182082628484610412384a1a2d4d3068a0bf618f85a10a0a51cc1eb85c529be2b1415b8753130908264a78dfe832b51cc27a83d6818306540608e9529a5030618f819502821b4c3d588450f4e4b141b1850908c2030440982fd15de37fc4ce80fb0b2a13642ad936104110bf606087a7258a0d8c3a99473088619cc57540c1832a03043d392c506c62b0c6a8867312de110a104d4730885065617e81950abe0c7a0cac19504120304284846105fa2fd47098d511bfe0ef4a3987f508850bf60ca820901821e9c962874d1a9e2fcca39849c832b08243d587a5063e171c17e85dd0bbe1674292831f2ae204cc1b1850908c2153c0ae85190886462c1af86f7032a03ec6ff42fd863e0b860a682b684130d8c576875f15d5030617080c106c6159c17087ab0f4a0d6417e80c11d2a533c3d392c504121d4c701435985c21eac3d2831f06c61424230859b0ebe2bac70183650a6626f42d981332ae22fc217ec31f06c614242308aed1c0a14cc4de8133027255c45f942e1863e17142848461076a1eac3f98363078a) (ReplayFast.packedGroup 6 0x19340f7801f0c7a18e4113819104b2022c376817c84b3042c4a682cd11560b220c8d28124ae10fc7e14047830e0134091800f018212bc9b689db079e1cd412c85c7263a1d0c33e8167008e12dc14f867103210a7e186801f0ca9059e0db8167011509664ed81230bb6061e094804d0246003c25789db079e1ccc2ea931d0e86199c33c802501a2161427393672702130c07781af030e022a094c04d0246003c257936d13b60f3c39985c502f215142a0931d0e86022c3338679004a05440688193030e4cfc09480a7008e0a8c1cd829482f31524091404d93b60f3c0268742824f03bc07982b4809b0654091800f018212bc9b689db079e1ccc02682a105b60b5c36e86e504b217142e3931d0c0a05e413d829f053a1a7406d85670b360fac27b84b713de23e40938655260e0ffc1b982bc82f3171c06084af26da25ec27b804705ce042c075808b096e27bc47c888d0c7205e2023c0470ace26e2173c4af12f60b9c2e3857926da049c010819f018212dc32a8373048a0bba173c0c1013e0a8c18384b685b7276c1e7867d26390b5e4ed8123001e0f3c2578735009a09642e285c70582549c18580c1096e27bc32a837906d6022c0b18edc8583030432684b6857b0b3445342b583620da2150c57304b301340e0cd550245013e34e82cd0fda4ac2026c1950246003c06084af13b60f3c39985d50c8e4c7433386790cfa009406884e726ce013c37793e70c0a09ec15a830905460354026854506f21c0c32a88f7099e0ffc49381258fda4a32068c475011f116404780da809f276c1e7800f02464c7433380250cfa12bc2ea85250da60654060936d050e1ccc34e81c107420e6c13e827f0b5e0a7c273936709664e0406d93e703e60344114859b009e130c2a2851301160d44092824b0aba223427a888903f20af4447424b8c323e4a092c08b0d26462c8a986b3024a185484041c193b60f3c0078123263a199c012867d0cf212bc32385d5032a1ccc0e0854502a2096405380d508ea0a8444f885f0b0a4d9c0c9806912321814197824b0606200212cc9db079e003c091931d0cce009433c85d5095e1ccc15180db0612246447f858483831a7406081c105464e6448a84cf145a0ffc16641c18cce009406a8475038207c42c2821189ce4d9c9c041c18cce009404f84750b0a139c9b3854f09861bbc009836d07e60b6a0cac123001e12bc9b689db079e0adc00e89a10282102c993869d0cfa0e6c1ce897b026a06540538475054207041bd8377042217542a394b28423195413841c1a64e0f9c1ce83991d2a030404581c10bb617140b189ef11f205e63598211031e05e47be4211a26205d47e841c18282030439985d50b0a139c9b395550dde0c3c32a84cf0d6628b20cac3cf001e048c0a0840b264e0e6c09a83e7134219e400e869d1d2a12bc9b682a301b60c242cd81e30f1e0dec13382590116049c7a881730baa06542a089192806148a0cac7030a9e1914236413581b21034151400f8246003c0ca81350b56102a09ac1c1001e065404181230caa276c98c82d7018204d400d864904220b0416983d5186e30d43c68c3e85831a74166865724ed084634e91fd243a12943ef41c1801e065404181230caa276c98c82e7079e0b5c39a80c100ee01f409a801b26da0074207801903821c0c20087ed021e253453c8211034654d42b985dc8423020c32a80c100ee24bc108848503f60e920cac53b032a0cc413d8733079e12b43b78667004a2294091936d102622dc16091628663065429d84ad026a1a7440988b7070e030432a86490a1106561e7812305ae003c03f83eb095a4ec403c853b011604d49b689db032a0cc4170840f088607040b1811111e24c7499d86390a150cc609189db27e6048c34e819505ae12b49d880c10a7604d49b68331084a1dac32b4425a3221acc8aa43318116157424f87e111de165a0cac3cf02460b5c007807f07d612b49d880c10a76022c09a936d043e0cc413d827d0d3a10940ca88e5093e1252198c00f04be01e466b821f095a1a2429d83cf0e660a94151867901a6204c4548381001a0cc4a53453b824612b49d8800f003a050420593270d3a163c40986dd043e0e6c1f3866507061c0c12f8644895b276c50381228447106411144958d2649da221c0c1261210941e282631d36034c16444258e06065441884008837002c0098084881f227c45580e085fb192406042c185c20bb20cac41b092a065209ac2fd026a0b042a7883902450bf609189db0bba048c160800f026a06b420582d70abe24fc04186550182276c98c82fd034601dc0d4807d079e15cc4aa92d9263a227c151872d05120ede0408c8e863f109444685c30a76423217ec703097e1002160c9db079e0b043a142e9913e25fa160c00f05ae0b9c160808b02464db4372813509de087c2058443044242aa173d44d02450b5e007812318621da433f42c181160854091800f26da276c1e787430bbe204c9dd84ef12e20304256844301f200744dd8b870d3a126c93b42bba0ca19541e2807f00f20a8c513827f02a2139c2a7423f825655542d792ea844b1b2435891f084470b344db878724321edc3d281998a660d9c0cc41ef844a007a0b7c6c10d6a492a007c00f026b177c091400f801e038a026c67d079e003417488012aee4dda007c55b0cfe048c9b689db079e)) (q (ReplayFast.packedGroup 6 0xc6c38194f902d6058c09b87530e9a1bdc1af82b721ba445c06f80ed0e0653e40b1912d28ca02741e182fb0706153c9c984ed02f24474060843b1f0103b698b8f031921037e09b86f729f205ac18d81630e060d7c88b875321ba0adc3a680ed262e3c0c06f8583190903b618d870329f205ac0b1912d28ca02741e182fb0706153c9c984ed02f24474060843b1dbd037e09b9117003a4c5c7818c3c80a327044ea404da68e475474784e50dce10c44a092d4808f062c49d8a1112761ab435c9222801f17ec32e880c801b0f3c091800f095e011c0ca80c113b61ccc02685d5263a1d0c33e80df010615142a38051001a249c32483b680a301dc03e895d0dde16bc2608a26801b048c9b6800f032a011c06c80d7009a014406f81ad0352068c0418655001a47a48b1911120a639dc0f083ff1635003602683cf13b6003c091804701be020c32a81a30352151c0d6854500a24c7433e8679095e05f406b80d9032a4db407683fd022200343f6870301e244e2088c00f024601341e789db008e037c0418655095e06540be931d0cf219f40d68547034603b41fe805101ae1a741668929175503c65d481e1205e3f840e3835c81db1d0c36f915722f243ac1fd8289115e230c50e834d0642462a06fc3cf13b6003c091804d0e86175402380d9095e4db439980ed09de4dfc06f40ed8e660f3c4ed8123001e12bc02380d9009a17543a1931d0cf20aec045906501ae03b427084e70a8216bc22c8135003204a4078811d022103c61e7800f13b6048c0268743008e12bc2ea873301da13842d78135011601440ca80c126da03c48b18649111903c6091800f01da12bc409808b0182192411040ed8e660f3c4ed8123001e12bc02380d9009a17543a1931d0cf20aec0458051032a03049b680ed0dc61b7c2a78125032205c407883531296192423741718116061408ec11d211e05c487541918246003c25789db079e013498e86790baa1ccc0a8804701b21d0c15d805120ca4e0476685190b5e0cfca53418582a2022c088813504fa05e4176918281e312bc2ea854f02a203649b680f1026a09f40bc85af05da144c389918a82f301fc03c802081e3252c07841258246003c4ed83cf01da011c06c874300a2035c0ca936d04f6003409a92eb062203c6176916281db1ccc1e789db0246003c257804701b201342ea8743263a19e415d867d01ae03b413d82a3049a1c1c16440ed809a03c4091800f095e022c028819526da03b208ec18302ee41e2088c8fb22c503c61e789db001e048c3a185d5008e06542578733026a0e1c13e827f0a9e01fc03c88f481db1a74076811101e247a2088c69d0222467c0c190d482231a7408e40ed8d3a0444076811d859a1a4c1b088af12e103b608e818301da429a08ed093115e17c2088d1e922c603b6362888c80a3276c1e7800f0246013498e86790e861754257804701b2419406b819526da1ccc17093b503e21a741cd83ef03460a8c09a808b26e2014497589bf01da150447891e922c603c491c86af059a08144dd40f1a15e492435985f081db04a473784a8809b003c02380d701b2048c026817901da171c9da83ef13c903b6023804d0246003c1e784af032a4db407680f10116044403c80c105da0472088c3cf001e011c02680ed01e205e4548803b01b2021409281110b490496091800f095e0f3c023804d01da03c4045817915220654060936d030a09ec34e8125043e0474446850f04050496092811c830f005417b41858246003c076936d008e0f3c02680f1274e12ec06c84af02fa13e404581791522035c0ca80c1054604d412683c508ca0474092800d0e0623c41ff853f221e085a092c69d1291047629f918081e300ec06c8077023a042c4838a2712b903b6026804702f22a44091800f079e12bc0be80d701b20654060849926da276c0e08575128e4c74078808300ee069c253855901da25744a6839b04f60b34127869d068e131c0c3841f24ad03c61e789db0246003c3a1804d008e05e454884af01b201ac0ca936d011604ac185830d1d361a744a48223230d037e01d823f0109013609189db28ce0134091800f008e0f3c257817d032a03049b689db263a1d0c2ed857301be020c07881a1024a0a744be894d0caa06120c3cd0517ce18046e6418591e6050e6308b3501fe310a092c0df008e003c09189db0bb615d425383cf0e8615cc07881450342020c257817d01b20654060936d05460f1423288f30286192446c8703246a0fe409240f180ee01f40d989550269037e07880df0246003c257808b008e276c2ed8573079e1d0c0ca8493026a0e1403f807912a903c606f8123001e12bc045804713b6176c2e3804d01ae0654060936d001a1a740c3821f03220c7a06fc123001e12bc045804713b6176c2e383cf0e8601340be80d7032a03049b6812902c607bc078836b01be0e6c0c2826b04c624e41a4418588ca23cc41783590a620ffc8c040df801e011c4ed83cf0e86036483282a3026a037c134818506860e248c041ef80be277a0a1c70301820ea40a1918b038e4054808843d204d064629f864913ad061e34e8186809b048c0078047079e276c026418792921bc20bec03f07d504a602f8e99277a0582026d31d0bb624dc440404793b60f3c091800f095e01340c38167128a011c094819501824db425b88e30caa) (q (ReplayFast.packedGroup 6 0x37a254c76b01bd0bce60b874d18290b3e6d6874d1b55037e2d18a1319ba037c60994f905c2377c69282cf09524c3ca958781079a1c0c34e89b72449037e72d82f30eae377c06f89c51cd50bce17984a9904a3962179cb072a12168c50982f2894f092493644518aba19b4523820503f21142252d0c105f249e2251d30f0d0d0e2e181927686c7168c16f432983f204e42de8533065203e41b2836303920e2c3d1870b29d1127e6ea830b22fd126e5258bea892b1dac3eb40b3895e02cc056851089271d4c6ea448d84e22b1c2364485913a1052106cc2518ca19b462e400383c2000c3df820c888b111493c44718aca2fb209ec13d0df244e488e83211f0111be3e08b5888db4a1c7e082d724fd0af638182bc88cb11947e78fb7063e3f4a232c46524ca0b5c934446586420cb49524451976e24cc5f5444f9f824954226c32d24fd041e08393508893279c4518240842717d42f485e702f9003e0078013002211641094447a36e412c01b8fb4888b49641818fc488870204220c69d059a4a4a1e6c3cd117910fe185850d1b810b8e4ec82e3148d0ec6448858d076232f221ec911087a06040b68f7a887b249483d43b18cd61d5410a43af87620ebc523443b971e03e421ccd6501f62d621a2c345148d0f767c783dd1f1909ce13988de886f086c0fc81ff16d510d679787cc8857222434b4425a8e6108e4ed8996884351044f380e4883f45fc8c1830122e501ee03d81d688270b9c116440f863e4a1a206c1fd03bd0ba6039816283fb1d4c05741df815e25cc04589ff03be171456241df93fe2bf45838413152a007455d85b507ce4c9c41e40af962227c45888aff13f62a5c05781fd156502be4fd8a97011610341e08a2503be12bc05780e50eda038402e8019081e0024174440f8116289425780af01c2039402e8cd70815103600e8a2483fb2894045859f095e007420594df157a2c240fe8ad706de2aa2201d20123ea0c7c8ff4401871e4fb21f9c4c9166104060808ae287d7172c6e9435796d609245b3425984b2313c1ab8c4287bb0c7c7c343d7a0b6415418f905c87ab4b1caa885d0824b023409243a187423e221e7c705260d07060e0827487330e646e643cd8df21bd46da43a598ca317c3478c688743460c1909172873309246e0412588e21162014c65504d609841cc812500523e82036c1e3086100a64d6821d235200a419691cf240647d402a86132852025c036936e824b47f40928fa087331c5490443898ea61dac6e5436b8eae33521a3c70302d60d1c0ba867502be462a1a3c7031fba1c2c7ef417b8c6221347c9817b21dd0ca60fc832883d712344c681ea866f32f43ab8ce88437303c3a98c0a83cf00346068c0b1462199c3348bf7095e086a0d3c74d112106863d08b6e822315140eb4071835a06841e681d500e103d64b18c8e80e306b41e692af00e102464258e4080e306b41e680710ea20684ab8837101ea0bf40488c8e81eb0f340388655034e0bec0d0957106e206b408880f51172462c89c90d903ce036406b902720d6071c0f08b2483cf24bc94d8241044649aa07ad195255643440878803038e418c069902081230b6c1a182fd03ce315a038c1ad079a177c1b5803f01ae24dc19b80f500e20f340d681a7068e03644f38431268e0a9c14681710c5215ec25d877d012254e40eb8c2486d7195407a81ad06c30d848c14369807e10121b0d181063e45ca1aed0b9038e403a1a8d0b72019090601f842f02e3167412040f580e203d419b81d702e231920fdc2fd07520d6c0fd834281eb0db403881a1035a03d419b870306ba035c10f836103f60d421b0c7030fda0d6c83581e122710d760d685df07990d6e17e8c6486a32cec59982db03cd0cde0d681a1079a07562e2833681eb0db403b807d01ea0f340d081ad06b617143c4877d06ba036406b851f0a3a07542bd83d70c7e0d443c38ba524090d762e2892f0a390d6e1b6870301ea06b41ad8be911260b6c942435b86da1c0c07a81a1035a087c1a1811112d50d562b684d086a322ac46b4347879a06b4957434385fa2eba038c3cd034e168c95f839126a206b406c809d125e01c207ac3cd034206b40d385c703e60e64a17807d01ae104449780f4867f048c4854331943e048c3ae40c188a20302197c44f01810cb621f80c086431104060431f887a0302187c42301810c2e25180c08613126c06043078a6e0302181c43b01810c0621c80c085df108406042e78a62030216dc52f01810b6629380c085af112406042d3888e0302162d52505890aee2268434854317042fb429f86b22172119d441046507361e481cc8227041c08941d787ea253206ec86501b9052e0a581d6853b276c37142898c3e4dca039c073080509fe215812284fb2654201427793b655620a3c0a7028d09ce3ab87631c6509a63ab87631c91098e1b0835b188109661aa8aa0849f168c9a8803b10d508fe0098808844f030447c93531191088e21b80c0842f0c0451041c1a8660a2a0cad1eb23de1ae48f6419185aa0b4c611418b98ca19a462e41858a7203020bfc1f901f20f7409b817f0aaa09da0bfc36504e6155c387832c82fb4c74441873e82e31d4c3b58c68826b0a4430982af05b21f943f188750d3e178a092c4450181047625782968223448c93e8503251903c67de818d246503b62e2817e81bf) (ReplayFast.packedGroup 6 0xae411b808b29f202ac1f980a529f21e041be8259229d02ae15c94f901560b840a58c25185e0b44632414b85c20ae40558191042e01ac052814b0f0253e41be809d0526168c2e3808b02b650bc2ff88dd12061a540bd415b838a056c4ee80de82970b840a54217857208dc04580ab05c2094c0a5c2170295094e05294f90b461e04129837d1f0a0966131825885734c3c15c4237a9f208dc162d30f132d08de0ed85a3014a1e0411b825381a603640fa942f0b024afa11bc1db014a027414994f90f020df411b82e10b46171c04582b90d3a1764162874504a605ec3548694858b53e404585d906fa0b14381853d2475094e052825308210ae6a7c899684a7237423a82528527168c1cf839711824afa129c7731f5e232c0ba9112847b0cac93a423783b6168c11b87b128ba4afc11e80d901a61604a17423da9f2076c11b87b106fa1e7404585a3257e517411e80e31196094c7cf81752205094e0c681771ee508f60ed85a3046e4afca2e809d014a23041cf839b29f21ec41be82e1037e0354a17847906220b8434e91cd208e47c415c827d0d2908de1e894f90999076e09194f9121d07362d4939303b5052ea7c833e818f0fc40a582df018e15a40e680a511c108aea7c833083cf167ca0941d3835a46fa0c9c1d30ca901be03781930c72074e014864c83271954037c06f01ae04b48c2819320be480c8ef81a300be03640e98cd7250e502c80c86332379074e8ef9287246e1b14213419380de04b40d1918500be036406b8641049a074c0c9824d0c82074c06c9203203246f414992370c1e0fe43e387e705fa0b720c9c2a7243649a48129067052e47241ff819304ae4ed20e9c25f2889064e147840b176e32ec05f823680df036406b806f00c21904431918520be480c89281e1032605ac041807104a63a4c91b82ad06360fe40014193a032480c12682a705262a245d1817704be48da037c0d901ae4a1c82f9203230a40648ef806f224905fe92a9287060249d2096d27f081e4952047c6a923f901560478fc8805300a4205861d0c36014e20c899680833e241969172806f15dc14b4029852e00dc01486210c3e186c30e87972366496492a82910d7e1cec67391730bc20ffc6f4403784c2186c01b91df005218848d180530f8e21dc148861d03a6478201bc037008205fc0968029052e175456286bf042900de30d803700aa00a48c283ff032621fc94741938d6618d20bfc037065a00a431091b90c3609ac1a380530f8e21dc148861d03a64a0a01bc02904d6188430d861d0c0e3e5c7e28fc1006e014c3e5881d03263ef4265817e832709ac3108f970052186c7e080530f96207414880370c3a3f140c9812d0356079c2eb822b1f11079e30381e684571dfc35f873b07fe339c2f08de883cf154c262817e83a7010435f823c832709ac30e8f631f8a134c014826b0c42186c7cb8fc105f20a4402086da82ff0104214412d8c4212dc8db802904d6187c223861b24ea08c43e1869f04d612dc7dd861b096e1884135861f088e46dc014826123b219640478e7b055a49d435f87ee811f0e2c92f4029896e47f404786210051023e0c9817f04d60a5c2eb877f011e186c73d89970baa175c0e9839d073e16141bd83750b9a0adc09684610d4a2142096c90909d203bc09641d3932e0dec1ba84090b9a0e541cb83c31212118442886a5056d064e14b85d70efe098443f89970f3652ba0bfc2970bae1dfc4ab86210c36025c522408f8bd60494257808e805300a48ff404180820dd430e861b04ee265a020c2970c4212dc0bf91b7045612a4124845b0c3e186c30e85c50aee49d423186690cda404c0c984a50082074c66d80ab025604bc2a2819f1e41074e00681d311d9064e6b2800d195106061cf8397081226d20bfc61b0c3a1064254845b045606043368669049209ac310861f0c36187425885771aca336c71c802d26da255c053809f171e26640f3817f0116151435f822682ff116c0fc817f0e3a369400b8d22830309ac30f861b0c3a12c41a384191e7a15dc2a2808b230a11340ba81811e7e480c89290c70d66064ca6c9355251d11367ed8fa50d660ffc7ec88fd003a39ea115c61b0c3a08ac20cc797024508ae1158996868f11347e0422b8952116c25b807306f60dbc0458163068e154423d822b096244a21a3c37b095201cc1b7816308b6022c135861b0c3a00742f485eb0d320d1c8c2912502ea10647ec43478cd21a941a386bf2211133e1bc81d6895327fc124826b096e187c30d861d0f2e12a42bb899713fe0adc1b78703079a49ea254c9ff1ca212a415b931709930d0422244c78d821a9c902436b86d632e2260c32b0d821a9c8fc83031f4d12de24c861f0c36187414b8797096e1434185875f095a386225bc2970c3618743cb861f096e265c24c840b04d6111439d832a896f0a5c3cb84991c8a0c2410a84ad8a2e2b12254c7631bb10cae92a83031f81037e2d18a1301be12b425484b7065633843a78cde896f168c98a9099142626840a0840b11a2188c27986850bf64f9c2ef80d905810cae26080df095212b42d18a130d0e132434e89b7096e0cac38184c710ae4a4491182d110b5132600e84a8898f389c40a8daa898312a406f8073095a38a47208c171166007469344b78e9e3242254c4a91bc21d4c06f44ad895254243fb88910ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x41e4518170809b01dc04b82cb055215d42b48573010601c403e811d01ae0364205810d04f2041c02688d70efa11041b083d702a62dbc5f58ddf03c20b440ce88a305b30ff488c42d182e237641fe82d906a1054e168894d028a54d2083c0d901ae041c0a9404d84f204340418071012e102c08e82cb055215a417f894d009a0d841ff840285a31c0c1e683ff2411043604186550219090690286a5240504360418071012e102c06b811d059609040dc89372676100c168810d03220034655410d823a06e408683ed0c124cb434242d18c461212120c08300e2025c20580d900fa035c08e807705960aa42ba85690ae60b4420189e70862013412084412a224bfc0eb819d11ae0b344c3847085a3020c03880970816036403e80d7023a01dc16585750ad215cc0fb89e708620134220951125fe075c46b82cd139907de35f812c8323064461282d1185d025e1d6808300e207dc919840b078e279c0fb8097010609e420183f908920d6c9314449812e0f1c4f3827908060fe4041844887fb0ff46ec444998c2092462e43fd849208520fbc1f7012e020c03883ad0816020c1fe830718c10a5e124925683cf079c14b4107820e0a5a223d321052d1106224829681bf037c14b40b381660a5a1b1c363052d10fe9bc829686d30da414b411182220a5a213ce09052d05c60b882968483090414b43d587aa0a5a127c24f052d04a60948296881f1fe414b413f827e0a5a203d4b9052d0d561aa829681db03b414b4405880a0a5a200c909052d007600e829687e7537c14b43f189120a5a1f2c5ff052d0f8e288829687a3163c14b42ff85fe0a5a1dfc3bf052d0f268978296864b0c9414b43c7a9960a5a1e1c5fd052d0ee641182968767259c14b43ada9320a5a1cfc521052d0e4e2fc829687172b1414b437d91760a5a17dc2fb052d05060a08296868f282414b433faa160a5a199c9a1052d0cc6a2e829686574ed414b432389f60a5a18fc779052d0ade15b8296862350bc14b42dfa6a20a5a16ed3b1052d07d60fa82968597171414b42c18baa0a5a15fc541052d0aee2a382968573151414b42b18b3a0a5a154c5c7052d0a562ee82968527176c14b42858bae0a5a13ec5a3052d09ee2cf829684f3020c32a42638bbe0a5a111c43f042a0c246e841f7852e532c041807104c607dc9188421044648a2131d1e901b2098c91489370f224d1c91b9235046a09e2131c31f0caa48d204bc097230106ce0dc8650812f0a5ca658083036603641319153126e1e449a391852306025c13cc2a70759098e32a836083670a5c0fb842122fe088c8b941b1836606c4041807083a33e8419091f48373179c006828481a319740684197895a0a5a0c2c185032e3f2c1808fd6832f0c84181929a830b49ac7dc82d324c104660ad828a809f046412d82970232377c16d804f03be37ac37a85bb05c234241f182cd04c61d2c6c1889907de1dd414a81330825013e14b82e10b8e4b4c2a38703009d046614b85c7030a077c9698d831bd60b8408c8ddf0df61c0c2204119852e061408c81de830b0a5c13d8ddf02ba360c6f58dd10b7e0b841668dd91a120f8c39881850b2637a400682bb197a2dbc1dc82790dee0d7c0dc859501f61d2c44b889911361ea43f587a50fba07440498095042a12bc07280e100d602e415f819684f70b84166869d02d63764280852b0a9e4a02131cdeb0df604ec166848b0825096ea49829682430a5c19983a0807b0a5c0908b6f095e126406b80d904c6199c1428687004a09ec13e82a305521a0401e82c900c2096c3e7427d8d0e199c6f483bd042a16646e882e117d6170422a838f078e4cb44b8868d0dae1cf44428833091d098e14b80d901ae12bc10a8263197a4bcc153840104b63192131c0d9012a1d5480c4121852e12bc10a936d197a048406b80d9261e51743aa8687071e0e4c03782ca82430a5c2d181bd136a37441708beb0b8206ec257821508aa12640909507261e03dc0498deb0e62098c6ec859104920c1c2338959105a12cc25a884501be136c2e286d308961612131c2972a0e0f449b685a3095e5454277931d0dc2179c1604121852e4db465e8dd1095e085422a84991bd2048406d80932896260c36a8971141a3762090c29726da12bc3438cbd042a1d5406680d501920d8c9a881211bb21a2c1a084a684b346747f7846322f100ae015829684a74db414b41cb80be036a058c0b123e901060209180816347fc1968fa080cb0ecc0e5400180ca000203dc0b100f508de9e4815b807e056a116c33b291107561f285bd0e96226444d87750eee141c1168561092d054e3c9877c8247054c091854503a9085e32a83730052085a115c65309560ac210bc1db056219320edc65500524c1a091c12329fa243a0e6c5bd1d21056e02280e482af00a432a41498b7a02fc22a8490823f12d416c8406822716a40de81cd01b60e5c09293e31161043606b854c81bb17040fc813706464d82055c3f910210296a5f848726ad028e3ea91e8813b18e4a2b400f8456003c25780ad0f3a03740a485e501ca0e3c051803b1181003e00781db0b8e168c0899351257e029404e82ab0a59003e0ed80ab0792022ca7c81bd0b4651744c58a0d021a047c1b1815726da027420885ff01be0a4c17382e10d3a019c2e3814b208a003c99084cc82970b8413e8c3a8157) (ReplayFast.packedGroup 6 0x40448d410b856e26d42c281bf037a223206ed429023a5104060840d10c20ac49ee80450c52036406e848d021e042c35d8293056e0474154888d0e7e094c04b410f81b20474a149441018210347df927d031e460a080c2a52ac103769008fa105ae47fa060c11d0576008a048c2cd03fe1e1a032c26305ba0aec060840d01ba050499384ef07ce1c0c09d810102be024409d826305760b7406080dd264e0f9c381814109de2354409800d08160d4c206801d0362057c0878803116a216c0fc81371b5a34d407c806482bf462c0b690ca8277098c15d82dd0182037499383e70e06050427788d5102610340d88101027604e40af8b19178e03e4865410185ba098c15d80c1081a03740a084ef0362058c1d5881308164c9c1f383830e0607547bb871304d6448a06ec2dd0202037471f874d1c81037616e8263057606c415882950b620304206810105e6037c2058353003a14940da8b971a4e39740fc80bf07c207a43da87a90f8a202c0498d6d01ca51cc03580dd059d06d616e8263057606c4060840d02020bcc06f840b0e9a2e540fc867506de3242080c2dd04c60aec0d88101036a098c15d80c1081a04e4080840b036e0dbc642874d190d075616e8263057606c40608163224d06de16e8263057606c406081630e06449c0ccc84b13d9040616e8263057606c40608163081a040409c90e7223e07e418481990e06449c08786f50df21fdc6cc41998182102c1f3836f26522d043a68b3e8203098c16e82bb036203040b1840b081a0404381819902761be4893419997ba1d345ef4101863604043a68bdf06de2eca080cbdd06de2ec2060c2dd04c6066415d81b1036e04045f48be501822a2a0dbc1dd03b2098c15d840d11aa204c16e8199036206dc44680c1061607520eec1d904c60aec1588295081a235440985b105ba06640d885250392127c6f541c98dea1d4c26c83a9039225c20ecc2dd033223320eac139223e45fc32586ed03f243045b881830dea48c49f4927a8203098c15d810101160b740cc88910362172c139830922fe174c1298a0d04e61d3465f8d450cde1b5c93a877124f1040616e81991122205c080826303aa13ac20e83d1056226ac16e819911220aec0d885250272174c8c4873b230a4f7407280e100d602e43b387b90f6e209c3ba832f0e1a104a080c263057604020eac26305ba066444882bb02020b740cc881705ba06642e583d10562098c4d582bb05ba06c40ea85d322fd0756131813907a2103c049813f0cce0ac44d5845b052a15cc16e8199057606c40ea90e722e610d418186d31f122a4427e40c18332098c15d81b117da03040ec8263057645fc3a6817502da05dc4488fbb218248c440988d5007613bc11f927903a61c7c93940c18332098c15d81b117da1bd4292868310a6209c0ee911f22fe49ec9f49231031a1ca406041dd8332098c15d81b103b30c2c5f541d584c6149409c81f903b22dc437a81eb03a9076613182b107a223544d588de83331d5c13182bb036202bc3b1819903fe081461088d51655066613182bb03621dac72d876b04c60aec057917f183e0d9c8b181392432439c3db93e90f4a462c0cc870b06064624275917283870aec13485cf001a204c46a83af0eae39045c48d5f065202ba0dbc26302d610ac46a83eb03fe06d6601874d1809058e0b1840b003a0dbc38c81ef01c506c61548263052a0ac42a7405180a207e4171408f8982015411e84c1011d067ea8381dd0d0d067602782050751015e094841100ad055654884a100760fbc0aa8636831749e492c8301251505c604182b903f505a612995070d0d054e1a085f1219d045e08b83dc828f192c15a412784a6128a091c2ed05fa0ada08bd195065a45e2085cf8905ae460204fc1b90325025e02881ff076101c69409257065a3f0a033c37b00e1016e4e686af0d524a1a024c2cb0572025a016ca011a59008e026805b04e24d1c016827504de0de41b9837b136a0124236802326ae14d40cf809f022e042c21381d707620a9c44f82451cf60af2011c04d00b609c49a3802d04de09d41b9837b136a01241bc81b100ce008c170801b266e013c2f481d90859008e138934704de019c07584050012011406d8229055a091c01140eb910e05a4217812702e1008e033846d04e24d1c2028023008a036c16f945501d6089c189810712e21fbc8a1811b0db20c1c8e3411b927a3762083c46d0d761aa494440eb87aa50ec1c94049809a199c56381b908ee51e406880250016001c486933705c20f540b482cb09e100b6026827102a600b400680491d2a1414a7a833307e20674a3c81b0809300b40268271001a016c075848d08da00244868045009206e423b8625112a036c0db94450d0a197c409837f063e0cd416381c281d70134138802d001a054c333809f036e03ac9bd831304ed03ae1bf812303ae083204fd427083100b60a9804d04e24d1c04f816726ae51e496a846d138601340da816701d60a9c016814725f2075c0c58890813f0b4404f804d04e208cc1d6857305621234236811b008a51ec1179476813f013413882d104660eb42b9934700b6199c153802d01aa2184022809f0c524bfc0b88107265a067c034825108290b460268687138611b20ced3ff05ca036a0a9c04d04e20cfc1dc81170d9e0c942d3404d809a098a086c71b261d)) (q (ReplayFast.packedGroup 6 0x87c1e28655010610340348015132e539c223896103ea2232034c2a71a12328c1b38234808304740c985f30006036c47f82b700820a1416081b900d2043c4cb80a7850a04740dc85e90bea05f4270841880d30e54034409f85820a14004800708b200bc08740718be617a4216843109be002400389b508b254f2020c2b7032604740dc863b0bd2085400180ed008210b429a843105620ad40b3800705260aa407585a10c9501062278071016201041ff8deb0e92406c231925a80b726ec0ac92048007016c0018192813b1acc038400380060b0406e80d900b6010405883ff01aa18e431e807105921acc15b82cc80b7000c160805a811b0f7408b832105ae45da001c003050a037406c808d013a0adc05886bf089d02762118002811b027c142805b81ba03641384003800604942f980d901ba016c0c983a080b7000c1aa81250be617ac2fd811d287a036406880dd03260eec1ff808d0116030415c817d00b61b1410a82b7009e2fac6e88dd91bbe030c44881bb02661c4c104405b81ba03641dd811d00b6494c15b83fc811b000c06c811d01a204942f98193011a0274091813308a6126435f82b707fe029c0278beb1a120a846e840a78006027435f82b7014d027606c811d00060344a1e81250be6064c06e928f013a1acc15b80d90006047406880dd287a04942f98193251e0274053c3ff011a0b3204ec1d12435023606c811d01a250f40928663011a0354a528283071e01a698e89968007027400180a7027615fc2be806901e604dc20680f10a2a04f2078c0d5032618f431c865501ba036408e80b1089e01c43548139042a0bbc10e904501e21fbc13391b8826f04ec0348003032617d409b413980e202c4164925120aa0c1c16d82b31a4a12e4690413785260eb49c040698006064c2f485f50caa029c03483ad292a044e0be899680d304dc2068003032618f406a80d900d20c442f9809d014e04ec2bf857d023a0a4c2a784e709d212ec089873f087a227c0284137881a000c0c9863d01aa03640348311013a029c09d857d023a12e448988b1113e084c0288f150879027600180a7027615fc2be80dd01b2035404e84b9122612f40c986550bd218e431e8041230a0ae428a817d081a01a44cb931711620adc09586a50495027600180a70276037406c8041013a053409c813682c7095c195414d8006027406a81630299027606a840b003a51b432a809d05ee098400a4163832621fc10b863d0592061a0a6c0dd01b20104053813b0afe15f42a784e7026f1cfc4cb400381ba036400183a081df0adc30540038526000c20680a7027615fc2be80dd01b2035409b825b0a2a0c440778123087a053406182b706761b141c640c381aa0c4406e80d9023a030a09bc2930006029c09d813701e604f609c873f027a265a0a0c11d012f025c129855d111a19a4175413d81aa047420582b7068e0ba419a8161265210241e09560827315fc2be8162826f0a4c001840d014e04ec06c8123087a138c2a7412381b2037407780d50622047435f82b7111a094ca73809681df3e840e88175220d000e053813b052605ac06e80d901aa0ae400186cd0da21cfc1d0899726020fd4205801d056e0d1ca7e81a5026d000e15c82bb01ba036406a811d2702130c18883a1000602dc061c0c301de0ffc82481d10f5903be07781e12246074436282d881df417482486c507fa4152061c72f093502de0058019001a539c05b400381b203741d080d506220ae40b583f5003a0adc19994fd0e06000c34e8122814f04ec06e80d901aa04740dc8293013e030c1fa840b003a0adc1a393d501de1a1c1e0840907ce029c0b583c9034a0df41d081378006048e11689870d8a24a2001c9b70f0e0bf409e905d2246245c00140a7823a1a1c05382530372007406a8347056e027c06e80d9081a1a1c1e0840907ce383c9ea87010246096c17483a1045a080c0fc8139026e2d7a091ce0f08be4e04aaa83a1040605b40ba83db1ed903be09d811d0526027c06181b9003a4f5406a8347081615fc06e80d9001a050427093670c464f9c191819f06ee4c5c20683a1024641742948a48813f047404f40c3818600344cb40c3823a0a4c09d857f01ba036406a86870302030ca838c5511aa545481a80ef26ce188c9f384c3270209d415c840d074205ec2a583a483030a4c2bf857d03ea07c4108874282c7138443d40c381b2037408e956107420a4c09d857f0afa030c12d83ad09d212ec2068161111a0eac3d98fa0818704ec2be8667023a0a4c34381b92ac2036406e83a10afe12cc06a80930932030c1e4816303620e640c083fc8363152c08884cf06da0e8c1e5829d04aa196c32f82c90a3506063338357030209246e2879505fa34f490086b3053a196c94441818436370c2cc82fd1e723bca0b1c0dd023a058c0d880d901ba0e840c0811a82c7058c10a41b18a4a024c24c84690b2220b442284d50da609fc0eb8181031f0efc6ef879512e1060606e816385fa494a061c52501ba024c08e8499081a153c21584370aba223428a8591049211ac22a882d07a6211436984d704fe030c1ac816d05aa44120afc40d023a10dc2ae8693052d04ee08780250cce043c1ca931d073a0406204899681bb04744309441268e01149ee85eb0562049406e82c109be0404087c1810b0904060de8395074e) (ReplayFast.packedGroup 6 0xa9c020831300b310644e14041800600f401b846d005a017c08e9347054e0adc0208167070e4dec4e140418026047401692ff0a6900b600980370006047410a8017008201bc016805907fe028a016c0130006047410a8017006e00b4020806900de06b4206805b00b101a6170869c80b7004c01b811d002e010403782b7028222340068c54808321fc061403d90fe004a016c013007a0b84016403d8d3a004a01bc013023a00660dc933a802f047410a82b71ba211540278beb0b8206ec009868d0932005c00c8ddf091e20d441b8775006e149401e82bb081a13643418dea807b08546ec83fd0b2212d479188068033004c01b92ff056e0a1402780170026006408e8deb260200f40dc817d034d00f615b801326024cec0894037856e013c00b8013005b21fc0164019806e0afc00c8393260e00b200cc61d0059005e08e80170032096c9ab40198032047400980171d064d1c15b800306d2101406d82b5001230cc1378c648033004c00b8019081a04749a382b7009e000ca1682bf05be08cc23b888d00b5005e009811d002e022c00cce8300bd005e08e9347002e0adc6ef804f00060b9c446825305be049c65e942d0e6d005e15b8dd1009e2fac2e08499023a085422a80130d1a377c247883b0f7a000c4338fed22a6450c6668d0912020a3c6c19183197a1954006801680270adc08e8215000612640208013268e017c2068019009e2fac6e88455007a50b416f888d00d2096c26c81e51fda454c8c19143017e2402034c0410026017c20682b70032013c001811d007a50b416f888d268e08cc23b805b851a32f201ec2b70032013c020801300be103408e805b0596096c14989db0079016e10e8ddf09b2448493e89b30c96528a01ec11d0466279c23b83b108d9006600c80410026017c206811d268e0adc10a8003007a0ac412d82930552265c006930f10260ea44468971066e03e4146809528f23f8a01ed3470626279c113847707fe005200cc0410026017c206811d268e000c142942d0c8e0b7c00c825b08ee262445f80148033000c009811d285a0b7c32382c1050a010402f840d268e0adc2a783a909be081400a8667123e0094068810e802b0a9c14684190ec6339a009c041056e047410a805b00da030c009808b01820ae40d6849d049221b2009c041003201b406180d7007a016c1608285000600540098c5b00d208144ba401580da0adc001811d002a0ffc4468127261e05049014015807a00544e49186802b010400c806d0186035c01e8015055a559c12f886d2076047410a824900b602fc06a8e3680db00f402082b7009e2fac6e880bf019a1034036888d0742035c81d406d819a103408e8215056e013c01e82ad0006094c093930f076201b4048928e819b047410a82b71ba211540278beb0b8206ec01e805b0082126406082b91bb20ff46ef8591096a05247918858807b016c02082b7023a085407782e1007a0e840618beb1ba237ac06c81bb024211543988b6f111a25c42cc808b01820ae408d83fd1bbe1b6408f403d81de0b8402d8525056e04740668beb1ba237ac2e080d916de03741fe82bb04b610346ef803d111a204c0e440dd80b6010415b8003023a45cc446808b035205c41ae40d9856e000c16240d584b6070a066c0ef01ae0b2403082e100b6010415b80030faa20440d6857119ae103416f888d1fda454c8c189012285030e1d083ff077501c6154826f04ea1e0c99b406982c60052009c00700260f9420881ca80bf000c08e802301820ae4216842f0bda17ac00584c3013d016e00c8041056e000c08e8361004609c4201840d01ae0f5c01682e1009e0c440fa832b040a0fe402f83310736016c5a689bb02c60a8c1578cd723ad00b608e8023081a0d8415b800300d2049c4464019856e04740dc802d050a00642f485f5022501b6001918500b33fb423191728033047400182b7005a0a1416080710a4a06e42f98041042a0aec15f840d00b201ac06b806d08b200640948311058a22341d48599132e111c4b88221033501b6016806d011b0aec20682bf05820a1415b80030216138c16f819d111901b6020802d023a000c15b8285058201c44da81b9042a096476982c109ce1c7c8c4405980060aec20682c1050a0adc08e80db07420eec47f83ff0216013c27182df111900b60168643023a06e42f4804100460164034842d0a6a10c41c9803f028d01a608e8023081a0adc001836101aa04b202cc02d00820474011840d0c8606e42f482b700060b840278059085a09c41b080d7049a08140fa82a70662016a02cc11d00460e4c03482710a6a10c415a805902cd01a615882a9023a035c0f881550252002c2188218805b010401680c3081a01b406b806880db010401682ad0186103408e81b90bd2000c06d80cd037e01b404640cd823a17cc00180db11fe010406185e90c8a09c421685350862032415a8167067a1a82064c2cb056212e4087402d808200b4061c11d004500b608e81b90bd2010415b8003081a030c06b802d05c20334064808d085a4d1c1a5826f054e22341468c2a811b0adc0018465011a0356446930f028100b606b811d037217a415b80031a120354232808d040a2d34129930f0059035606b811d08624d1c0f1826f0295030e16480ee80d308748224041832618f402080d7059204740dc82b70006))) (q (q (ReplayFast.packedGroup 6 0x17e19980030a9e01dc0d4801b0106043432a81d7083e05c402f80618d82480202fc0030286433202ec387116e065435d86c12479016e001819680b32cf46448795191d015e14f85f105aa0d12028c00300c900fe01f8003047a019411b403f80063f0493a82d3250d00f68628301216900ce9468033000649ec180925a8067001c01e928d02d64eec0018033252a00fc392923a807f00fca5f89e728661fec8e191e324124a4493d86b908b604d4830805d01a60214243901b082e079c48081790a9e0ab4140859a8067462c94684ed21960afc262803d277600fc0b5816d03064a54893923b26721fec132805723c6470c90480e705f200cc10787c30f921a7c3cc940b020a41840e380d3203500f69468003005b3f1c169927a8047000c0328007007a014415c8023005a064c0ed86550bd2020c00f80e50086265c4ed800d04264d2c11c8407061a06bc46383cd00a749ec017cfc70606496a011c00300ca056c21094bf0866008c1f1402d8006001c02882b900ca107c145802f0352068c0698311005a0e2c05e80b30ae64b640b88703079a4a32016c0030516001c15c849d042a09248fa802d105205c492e83ff044500b600382b9093a085412480030516068c016833f02e2497488d9057044607843974051800601940208006807b001c0018065007a01062a7842307e500f60018065000e06b4072803b05160464a5f8023086500ee00382b9093a06b40018193046e19542fa85e906f21bbc22286d912e100de001917522aa45941fd83fc8063000c8fe402f8006038402e8065005e09f41b182df261e0a5401d80a5005900be001806507a200bc024807d00620f8c2174031893a001c1df81a90106000c207821504920d7407a81fb0102013a017c00300ca001c206854f111a0fcc02789db040a0c12016c68b0682062a011c00307a2008c09f862900a5008e005803901a6055c0018065000e510410a841f132e276c05b94e7088e4c741f9812f12e207d42a7849d02e20ea407f8013849242e2005c5e90326000c03292ff000e002c1458629002610641f989970a9e000c145862900ca00642f485ed000e010408a94fd06820f3494a4019a866188414540179f423f041488f96802b09bc6474013856209eca20401180c208ea003c2630007001c009811d00061e4401f893708624bfc00540038026000c02d811d0372064c009800300464a2435992008007000c003811d003201ba001c00701ae0044262801300060474333801500d2005c0608543005a103435f91f7200a4134308808708c600c421488190f16026c04c8287038a11441998050802f21fc00ac66700bd001e00880130006047406d8037000e005400b82c1057610340c985f311fe00bc35f86a508c23c1c78584e8805f047400180db002a00440098037000e005c0c985f311fe0b041588025021e004408e8013006e001c00180db002e00540c980a70976138c0dc82bb081a0afc21e899700c651b40b24017813a02c200ac00704e2001c01b80110562004c08e82c10576002c00a840d01a200941d083bb021e1acc36284e31491001e01b8013000e187c312800a800f00dc00180db002604742188009000e23fca8c85f30326002e01e8015002d001e001811d0862001c017800b0a6a004400980c900b2059c15a807100da006c2d080ea80db047429a8011000610c4003802f00b2002c06482b5056201b2038c11d056a004415880c100db0e7c0b0405985620b0426f810e806f000c06d8011023a240c038865501821034036934725fe14d401b8431054e001c01780c90d3a0b843258173087a13ac02c406d80e2195408e801900d901c643f800301b6047403882c304de4d1c0368627006d01c600180db023a39ec01b806d268e10c4abb800700e2078a036c013077600b40844011802221fc02f811d0372064c008405f8026016e12086bf0d664a3a01ec05f002a486a008c011007a004c084805a80bf005435992b480b700f49004011807a48040088037007a004c3599288807b0474008842d002600b40118037823a505c0068074805b004c016803700de1b140e840378d6e004a016c013002a004c00bc6c50d56488a008c01325fe055c00a80110046005c95a92b90c461c2c95b40238d8a1aac90240178d66488490d86230e16487a00ac6a50d7e1adc90e4011a5fe17ac2f485ed0026000c08e8015002e17a42f686ff0bda17a40ab803d00460a4c0208397072a0e3c2f58003023a144c28c815112a6043c04f81f311fe116443580db002202149e9840d25fe004c24a88af03fe07e40d04023871e4bfc009811d13b609f4142802d04e2008c34380d707824b249968036802f0b2c37f401588ee10bc00b800b002a027a020c2b90dfd00f6020803d0201010601e895307ce265a01ec5eb0bd2276c09840378026057c457402d802e07dc1204017a6a6279c0838226802b144c2614013805a004c08e8015007e4bfc2184015823a00b49a38037002e004c00180db12060104323803d1cf610b40468014807b000c06d8013023a00b49a3803d0082016c01b8647083250b416f805f081a0a9c15b82ad05c2270c44691591fe24514480919c80b709bc161869c8083000c06d803d023a00b49a38013008209bc13a945505860ce473d85350569010601e803708da000c016811d268e) (ReplayFast.packedGroup 6 0x1b0c35e805e804f009c02b4045a23e3ddc181911880730c04891402d805a10e2019d0cd0d8a4282016c2f101fa10ea00bc01722fd0076028854e801f00b4946400980124ce402880e50017011421993dd00150026145805103460d3c27f80390066022c004800f01c207b401e841f0306001400e887307b100760d180468013068c1a7803900a2002420d834f0072107c12782ec8013002400e876c8067068c1a780390012106c0198ecd00b2033c3b64059834600cc27f85e505da107a019c1a3083e13fc01e8051081a060c00280470a9e01cc28c815d040200ca023c05113d60e1201ec03d218100160029230806b000c00cc05d23f9005e8b983031f11001691483012469000600182b9057600040028017008e08dc20580350352020c22b801910da1fb200cc003046e48bc00c91fb07f2462a00cc40b003218ec92d40198ca64edc3108019234e016a01ac00500060ae402382bb046e005c03087170069011e00b800505760ae400180470352020c03e80592866108496893730bca0c5438281d70bca102c0a187ed21950166002840b002e000415c8003083e21bc38187ed24b5011e001828b05720aec00280710006039404994330842056c96894bf015a011c02c83b712e20454632407180060702036c00302b610ca02dc8fd217a46d4916803b85ea310a00cc9db0efd005e0028003002e195410b80290106053c0a2801f01ca038c02188da802f001420580050576000c00b94330842056c96894bf002203940718047012602b405088c7003206bcaab94dd0ab1004615d800302b652fc968842128660ae40d485e5062a075c008897116de127407f8990802f0c7c00280010572000c00b81a90346020c8fa841f0076034c16f81fb24a500ee01d83432232078482a403ba456446c9f29056802f000c14540058576000c0d681a5000a108400b8217051500be0088018802f0aec0018005084206b42e482bb0006001421081ad06f20a2c00b82bb0006001421081ad05720f3c0c9802f0372004425f40358e0600ba00bc005035a0dec15d800308421722002c003035a039404981ab05760ae42f2800506f60ddc00b847f002201644b84017800a0dec0d682b90ea20dc400186550a7a0612002c003035a03940d585e5034a0ae400b93dd0516000c07293dd0caa085c1e784cf0009005e00b805a80330ae40eb82bb031e127200bc003035a039405482bb0866000c0d6800b01c900163f6802e8003000c20e8035032e00ec01a8301083a000c000817f24021b0410a400180760ae415d803506061074001827901ca00040d58f63002e00141bb82fb00d9005e20e804304ce285438493cb005e11141b684d30311001600081ab006a0aec01d82790606107400b836b001a094c0368379100a082a000c03b006a0aec002841d04f2017436083031f123eac20583f91b860c3c0008f97002e55ec118400180760ae415d841d04f2017420583031f123eac1fc8dc50006039407180891cd2010c03881af1eee0064495831d00023e7200cc03505720aec01d82790006038c0728089083a017420583031f123eac1fc8dc5008601c40d780f70032370c25a8525063e08ac5f1825d0b7a0d343798507109e210c39192e30b1211142c388910d9605f2038cdc30172018c155802117c60514239892a800b00fc8c29203035a020c91b840b000900ee01a830108ba00fc13c9286806b000c03a80e500e2116c181841d02d600ec22280771ec600d430684d310361e6404081a51eee03a408182f105f211f47cb40819ec6000c07180e508b605ac0d78fab00c6158c07388ac80ef000c03a841d0076111418181ab0e463eaa01dc07506063e2420e805d00060a2c03882b90d920ffc49c802f007606ac38b8faa80770aec15c8077007652545f080ba80ef000c07281af0816231c3f64075835a020c205865506024804364802280e30aec0388309049201d40418c8080eb107402e83031f120ffc001828b0c3601c4124830905760ae41cc8e35292a53f42558199005d01c620e807500e2017203ac301035a020c03a840b2402460c0558c5c80eb020c0d940718d920852036c03f08ba0444181800301ca024c15c83d1027e01c4199840b00da06ac7b1407186ae37146e187951a7901b63458a05088901a602d803f0a9e022c165806f025601b42a782cb00d201be001827d052901a601f854f00d2057402d808b00060fcc8b989db0d16111439d893503f211ba034c011000601a41c18381066626a4264406d8606117426e8f6280d3102c4788061a4520c0c7d5405da3ea0c0c7d040478d7a00fa008c01100060174023828a804f000c35b8026808f000c02e804702b64bfc219405d8022000c43f8237011d0046001801100ba0184034821f03b6064c91f92912a4e17ba034c00302fd018602e8011000605fc008821f03b621fc0c992912a4e480c35a816f0e224af202fc6c924350176008828900ae1b241f4405780064834362929680231adc35e800300220a24013c6bf24150046008868b00c2000c10f81db10fe009c26380570d5248448f54057a4821c44950401180060ccc006805f057207f402e807f00c2087c00881db10fe064ca9384c70e821e7c1c8838f02560d244c988f10d52015c85940618006018435c86bb23f90186030800324e50176001865500b9)) (q (ReplayFast.packedGroup 5 0x264cb89db000a015c00a40018caa004c013800700a20ed4002841b00020b2c03790330006195400480110819004e0038051000a106c00082cb00de40cc001865500121034292801b00d6322459e80fb00420e2c00f89e700260852010cb3d000a103400d84cd18ca00341d7887907fe0fdc18b401f8596001420680030766081c64d8343077a073a00dc3530816007c3a9801b006200da00fc7d5003653c4018800515c1006e01c801b29e20d9c1af80350ea6360a00dd4f1132e1c8c38b8353005e00e41b380350442377c2dd881304fe376436f801f00360f7c05a95091119007e6ef80c70042007c5b74039805e00140ef402fa9e21d4c0178037800a02ba00fc133003d00c601a875306be0d9c6c182cb006a1d341b28367000600c41d98d42806b0d941af83671b0a351401780318596000c2128294805f00bc427884310560d9c1b28d450e4637844cb8deb088e204c3338ddd103e2dc4a84843f0712375404989f2805f0d9c6f0835f1b0a0d946a287230e2e0d4c4cb8deb04fe1b7c4098ddd005e031c0108b710266007c2dc8492805f125428781cc80430fbc0258cc0803f0a6440f401d911a11440068096803711c424a8760802b014402c40118072107a007c00105960e2a000c00700020072005c2150ea62472002c0070003003c15c82bb000a00040d2800301ca038c005808900c6005c008865503b600a400f8053006a09b402183f9004205143f64011800601c400440018022064c31e86550052076c43f8217000a0aec15c800f0006000403691fd008a014c8ec8055079a1fb4193805b05aa01ec14d8cb28023000c00282bb0572003c0088031051650cc01b80e5015a01b4071809327ba00540fd807106f200ba00ac5e9000a0aec15c800f063e0b84065801b0e0a4cdc25f8443002900de15d8420806300140234011800249ca002c1a300be01240078003009a0004170808307a206a40d68655002200dc13d8243090612041c580d312be00c420f803d000a15cc06283f92a6a00ea01bc0030caa003c01b805d2a0e07ec939405f801e01340008083035a1954008805f0006195401b88ef001e0d6c166869d2531017e007804d035a000c041865500220f4400083c300460644018405d80061954032800f006e23bc02e827d067e284c0b4868b11fa0ec494f4037800601940079155231a1b1401b405d8006195400788ef03f6224492e875f07f9003e02e800308160dec1b880670caa1d4429e800e80bb0ae4003405b936e1be437a83cd122e33f202cc54f000d015e00183f2808f011c8bf4039807205b401e40479f120b4c8c14039a23e00e488c4027804e) (q (ReplayFast.packedGroup 3 0xc6200dc00b000e004443f8193001e06e40018013003609ac04785f500520014206800900de019401186e906ea04ac03481528037102c4cb4015800a1034005800301ca038c136818d02ee060c02288cb1ec5004e32a80118002000c145800b801e000c0288420801300141658014800301440008005000e000c020400180120004002840d000e000c2058065262e09ac2a782cb00de0ecc1c5812b0be226a40a9834113ce435c18090bc80130004002840d000e000c00880270cce00940048065262e0f44015854f059601bc1d9838b0802002c28680330ebe00b2008c07900fe006c00181d310fe08948f586b32481) (ReplayFast.packedGroup 2 0x2c0028003081a00440c9800f0372006c1998001007e0024003801d002d001e000801b000e00440c9800f037217d400980290016000ca83879f002e4f9c00a40098016004443f8193001e06e40018001011e006400d8333001a276c39985f3000a103400482e1009e005c071820513ba23fc0ac80df2a56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32111 : (runProg 6 (evenMask 217) (s32111,get4 s32111 0) p32111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h80 h88 h99 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z6974 u88 88),(R u1 Z3 1)⟩,⟨Z784,(R Z4550 u127 127),(R (R (R Z7654 u35 35) u88 88) u99 99),Z784⟩,⟨Z1627,(R (R Z5288 u103 103) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2518 113),(R Z5774 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3866,(R Z7189 u80 80),Z181⟩,⟨(R u93 Z1082 93),(R Z4917 u120 120),(R (R Z7778 u35 35) u99 99),(R u93 Z1082 93)⟩,⟨Z1971,(R (R Z5390 u20 20) u103 103),Z1971,Z1971⟩,⟨(R Z2781 u120 120),Z6078,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z481,Z4156,Z7330,Z481⟩,⟨Z1333,(R Z5038 u120 120),Z1333,Z1333⟩,⟨Z2189,Z5533,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6468 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z576,(R Z4340 u103 103),(R (R (R Z7454 u35 35) u80 80) u99 99),Z576⟩,⟨(R Z1462 u124 124),(R Z5161 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z5657,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6777,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,Z7016,(R u65 Z34 65)⟩,⟨(R Z907 u20 20),Z4595,(R Z7676 u88 88),(R Z907 u20 20)⟩,⟨Z1725,(R Z5312 u127 127),Z1725,Z1725⟩,⟨(R u113 Z2552 113),Z5800,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3902,(R Z7230 u88 88),(R u72 Z277 72)⟩,⟨Z1140,(R Z4941 u20 20),Z7812,Z1140⟩,⟨Z2035,Z5422,Z2035,Z2035⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6188 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z503,Z4198,(R (R Z7363 u35 35) u99 99),Z503⟩,⟨Z1370,(R Z5065 u103 103),Z1370,Z1370⟩,⟨(R Z2240 u99 99),(R Z5568 u120 120),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z6534 u35 35) u99 99),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z599,Z4404,(R Z7476 u80 80),Z599⟩,⟨(R u93 Z1493 93),(R Z5192 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3432,(R (R (R Z6820 u35 35) u88 88) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,Z7084,(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R Z4659 u120 120),Z7708,(R Z960 u20 20)⟩,⟨Z1834,(R Z5340 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z5827 u103 103) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4090 u103 103),(R (R Z7257 u35 35) u99 99),(R Z321 u8 8)⟩,⟨Z1191,Z4980,Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R Z5464 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2856,(R (R Z6260 u35 35) u99 99),Z2856,Z2856⟩⟩,⟨⟨Z536,(R Z4239 u120 120),(R Z7401 u80 80),Z536⟩,⟨Z1403,(R (R Z5087 u20 20) u127 127),Z1403,Z1403⟩,⟨Z2269,(R Z5604 u120 120),Z2269,Z2269⟩,⟨(R Z3206 u128 128),(R (R Z6586 u35 35) u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,(R (R Z7536 u35 35) u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5227 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R Z5717 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3472,(R (R Z6851 u35 35) u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R (R Z7143 u35 35) u99 99),(R u65 Z117 65)⟩,⟨Z1024,(R Z4707 u127 127),Z7746,Z1024⟩,⟨Z1940,(R Z5366 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2719 113),(R (R Z5865 u120 120) u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4126 u20 20),(R (R Z7295 u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u29 Z1255 29),(R Z5008 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z5498 u127 127),Z2165,Z2165⟩,⟨Z2989,(R (R Z6366 u35 35) u99 99),Z2989,Z2989⟩⟩,⟨⟨Z560,(R Z4286 u20 20),(R Z7434 u80 80),Z560⟩,⟨Z1425,(R Z5134 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z5632,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6753,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z729,Z4506,(R (R Z7602 u35 35) u99 99),Z729⟩,⟨(R u29 Z1567 29),(R Z5258 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5742 u127 127),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3543,Z6895,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6986,(R u65 Z20 65)⟩,⟨Z793,(R (R Z4558 u100 100) u103 103),(R (R (R Z7658 u35 35) u88 88) u99 99),Z793⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5293,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z5779 u100 100) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R (R Z7193 u35 35) u80 80) u99 99),(R u65 Z221 65)⟩,⟨Z1096,Z4922,(R (R Z7783 u35 35) u99 99),Z1096⟩,⟨Z1975,(R (R Z5399 u20 20) u120 120),Z1975,Z1975⟩,⟨Z2785,Z6106,Z2785,Z2785⟩⟩,⟨⟨Z488,Z4170,(R Z7339 u88 88),Z488⟩,⟨Z1348,(R Z5046 u127 127),Z1348,Z1348⟩,⟨(R Z2211 u35 35),(R Z5538 u120 120),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3051 u127 127),(R Z6479 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z580,(R Z4354 u120 120),(R (R (R Z7458 u35 35) u80 80) u99 99),Z580⟩,⟨(R u29 Z1472 29),(R (R Z5171 u103 103) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3372,(R (R (R Z6784 u35 35) u80 80) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,Z7028,(R u1 Z38 1)⟩,⟨Z922,Z4615,(R (R Z7688 u35 35) u99 99),Z922⟩,⟨Z1737,(R Z5322 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z5806 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4062,(R Z7235 u88 88),(R u72 Z286 72)⟩,⟨(R Z1145 u88 88),(R (R Z4951 u20 20) u127 127),Z7820,(R Z1145 u88 88)⟩,⟨Z2047,Z5436,Z2047,Z2047⟩,⟨Z2844,Z6218,Z2844,Z2844⟩⟩,⟨⟨Z507,Z4206,Z7370,Z507⟩,⟨Z1381,Z5071,Z1381,Z1381⟩,⟨(R u60 Z2245 60),(R Z5577 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6554,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z606,Z4415,(R (R (R Z7503 u35 35) u88 88) u99 99),Z606⟩,⟨(R u93 Z1497 93),(R Z5196 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),(R Z5694 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3452,(R Z6826 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R (R Z7109 u35 35) u88 88) u99 99),(R u65 Z70 65)⟩,⟨Z970,(R Z4678 u120 120),Z7719,Z970⟩,⟨Z1838,(R Z5347 u20 20),Z1838,Z1838⟩,⟨(R u60 Z2645 60),(R (R Z5837 u103 103) u127 127),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z329 72),Z4102,(R (R Z7262 u35 35) u99 99),(R u72 Z329 72)⟩,⟨(R Z1197 u88 88),(R Z4987 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2145,(R Z5471 u100 100),Z2145,Z2145⟩,⟨(R u64 Z2860 64),(R Z6300 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z543,(R Z4250 u127 127),(R (R Z7411 u80 80) u88 88),Z543⟩,⟨Z1408,(R Z5101 u127 127),Z1408,Z1408⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5610 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 Z3216 64),(R (R Z6594 u35 35) u99 99),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z684,Z4462,Z7552,Z684⟩,⟨(R u93 Z1532 93),Z5240,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z5723,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,Z6859,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3759,Z7159,(R Z139 u99 99)⟩,⟨Z1031,(R Z4716 u120 120),Z7754,Z1031⟩,⟨Z1947,(R (R Z5372 u20 20) u127 127),Z1947,Z1947⟩,⟨Z2748,(R (R Z5994 u35 35) u99 99),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z4131,(R Z7300 u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R Z5016 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R (R Z5505 u120 120) u127 127),Z2175,Z2175⟩,⟨(R Z2993 u124 124),Z6410,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z564,(R Z4306 u20 20),(R Z7438 u80 80),Z564⟩,⟨Z1440,(R Z5140 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z5639 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6759,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z748,(R Z4515 u100 100),(R (R (R Z7634 u35 35) u88 88) u99 99),Z748⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z5748 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3548,(R Z6932 u80 80),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z6999,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4567 u100 100),(R Z7664 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z5785 u100 100) u120 120) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3879,(R Z7197 u80 80),Z244⟩,⟨Z1108,(R Z4929 u103 103),(R (R Z7789 u35 35) u99 99),Z1108⟩,⟨(R Z1999 u35 35),(R Z5406 u20 20),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2796,Z6130,Z2796,Z2796⟩⟩,⟨⟨Z495,Z4182,Z7347,Z495⟩,⟨Z1355,(R (R Z5053 u120 120) u127 127),Z1355,Z1355⟩,⟨(R Z2215 u35 35),(R Z5549 u100 100),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3056 60),(R Z6485 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z584,(R Z4366 u127 127),(R Z7464 u80 80),Z584⟩,⟨(R u93 Z1485 93),(R Z5177 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5670 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R Z6788 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z7050,(R u1 Z42 1)⟩,⟨Z930,(R Z4627 u103 103),(R (R Z7697 u35 35) u99 99),Z930⟩,⟨(R Z1761 u100 100),(R (R Z5330 u20 20) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2576 49),(R (R Z5813 u120 120) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z4070,Z7243,Z290⟩,⟨Z1155,Z4964,Z7828,Z1155⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5444 u100 100),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u64 Z2848 64),Z6238,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z511,(R Z4216 u100 100),Z7379,Z511⟩,⟨Z1390,(R Z5075 u20 20),Z1390,Z1390⟩,⟨Z2251,(R Z5586 u127 127),Z2251,Z2251⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6572 u35 35) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4427,Z7517,(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5206 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z5701 u127 127),Z2382,Z2382⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7116 u88 88),(R u1 Z89 1)⟩,⟨Z984,(R Z4690 u127 127),(R (R Z7734 u35 35) u99 99),Z984⟩,⟨(R Z1843 u35 35),(R (R Z5353 u20 20) u100 100),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z5848 u120 120),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4114,Z7272,(R Z352 u103 103)⟩,⟨Z1205,Z4996,Z1205,Z1205⟩,⟨Z2154,Z5475,Z2154,Z2154⟩,⟨(R u113 Z2933 113),(R Z6310 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,(R Z4258 u20 20),(R (R Z7424 u80 80) u88 88),Z547⟩,⟨Z1412,(R Z5117 u100 100),Z1412,Z1412⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5616 u100 100) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 Z3268 64),Z6658,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z696,(R Z4475 u100 100),(R Z7571 u88 88),Z696⟩,⟨(R u93 Z1536 93),(R Z5246 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2455 64),(R (R Z5728 u103 103) u120 120),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3501,Z6865,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z7173 u80 80),(R Z165 u20 20)⟩,⟨Z1039,(R Z4730 u127 127),(R (R Z7769 u35 35) u99 99),Z1039⟩,⟨Z1954,(R (R Z5376 u20 20) u100 100),Z1954,Z1954⟩,⟨Z2757,Z6034,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R Z7305 u80 80),(R u65 Z446 65)⟩,⟨Z1307,(R Z5021 u103 103),Z1307,Z1307⟩,⟨Z2179,(R Z5520 u127 127),Z2179,Z2179⟩,⟨(R Z2998 u124 124),Z6434,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z568,Z4318,(R Z7442 u80 80),Z568⟩,⟨Z1445,(R Z5147 u127 127),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z5645,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩,⟨⟨(R Z772 u80 80),(R Z4523 u103 103),(R Z7639 u88 88),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R (R Z5757 u100 100) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R Z6941 u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R Z7004 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4586 u100 100) u127 127),(R Z7669 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5303 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z5794 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3883,(R (R Z7206 u35 35) u99 99),(R Z269 u8 8)⟩,⟨Z1119,(R Z4937 u20 20),Z7804,Z1119⟩,⟨Z2030,(R (R Z5411 u20 20) u127 127),Z2030,Z2030⟩,⟨(R (R Z2835 u120 120) u127 127),Z6154,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z499,(R Z4190 u20 20),(R (R Z7353 u35 35) u99 99),Z499⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨Z2225,(R Z5558 u127 127),Z2225,Z2225⟩,⟨(R u60 Z3060 60),Z6508,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z590,Z4379,(R Z7470 u80 80),Z590⟩,⟨(R u93 Z1489 93),(R Z5183 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5679 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,Z6801,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7070 u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z934,(R Z4643 u103 103),(R (R Z7701 u35 35) u99 99),Z934⟩,⟨Z1830,(R Z5335 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z5821 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,(R Z4083 u100 100),Z7251,Z300⟩,⟨Z1167,Z4974,Z7838,Z1167⟩,⟨(R u109 Z2110 109),Z5455,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6251,Z2852,Z2852⟩⟩,⟨⟨Z519,(R Z4222 u103 103),Z7386,Z519⟩,⟨Z1394,(R Z5081 u20 20),Z1394,Z1394⟩,⟨Z2257,(R Z5594 u120 120),Z2257,Z2257⟩,⟨Z3158,(R (R Z6579 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4434,(R (R Z7532 u35 35) u99 99),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5213,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R Z5712 u100 100),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3464,Z6846,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7133,(R u1 Z100 1)⟩,⟨Z1017,(R Z4695 u120 120),(R (R Z7738 u35 35) u99 99),Z1017⟩,⟨(R Z1920 u103 103),(R (R Z5362 u20 20) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z5858 u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4119 u127 127),Z7281,(R u72 Z392 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5002 u100 100),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2159,(R Z5490 u120 120),Z2159,Z2159⟩,⟨(R u60 Z2962 60),(R Z6326 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,(R (R Z4274 u20 20) u100 100),(R (R Z7429 u80 80) u88 88),Z555⟩,⟨(R u60 Z1417 60),Z5125,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),(R Z5624 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3272 64),Z6696,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4490,(R (R Z7597 u35 35) u99 99),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z5253,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2483 u80 80),(R Z5734 u120 120),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3531,Z6874,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3823,Z7182,(R u72 Z173 72)⟩,⟨(R u29 Z1044 29),(R Z4905 u20 20),(R (R Z7773 u35 35) u99 99),(R u29 Z1044 29)⟩,⟨Z1963,(R (R (R Z5381 u20 20) u100 100) u127 127),Z1963,Z1963⟩,⟨Z2769,Z6062,Z2769,Z2769⟩⟩,⟨⟨Z471,Z4147,Z7318,Z471⟩,⟨Z1327,(R Z5028 u127 127),Z1327,Z1327⟩,⟨Z2185,(R Z5528 u120 120),Z2185,Z2185⟩,⟨(R u60 Z3009 60),(R Z6454 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z572,(R Z4332 u100 100),(R Z7447 u80 80),Z572⟩,⟨Z1453,(R Z5155 u100 100),Z1453,Z1453⟩,⟨(R u109 Z2321 109),(R Z5652 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z6772,Z3337,Z3337⟩⟩,⟨⟨Z778,(R Z4539 u120 120),(R Z7648 u88 88),Z778⟩,⟨Z1623,(R Z5281 u120 120),Z1623,Z1623⟩,⟨(R u113 Z2514 113),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3570,Z6954,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z6975 u88 88),(R u1 Z12 1)⟩,⟨Z787,(R Z4551 u127 127),(R (R (R Z7655 u35 35) u88 88) u99 99),Z787⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5290 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R Z5775 u100 100) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3868,(R (R Z7190 u80 80) u88 88),(R u72 Z184 72)⟩,⟨(R u93 Z1083 93),Z4919,(R (R Z7779 u35 35) u99 99),(R u93 Z1083 93)⟩,⟨Z1972,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1972,Z1972⟩,⟨(R Z2782 u120 120),Z6082,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z483,(R Z4159 u103 103),(R Z7332 u88 88),Z483⟩,⟨Z1337,(R Z5041 u127 127),Z1337,Z1337⟩,⟨Z2199,(R Z5534 u103 103),Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6470 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4343,(R (R (R Z7455 u35 35) u80 80) u99 99),Z577⟩,⟨(R Z1463 u124 124),Z5163,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),(R Z5659 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R (R Z6781 u80 80) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z7017,Z35⟩,⟨Z908,Z4599,(R Z7678 u88 88),Z908⟩,⟨Z1727,(R Z5313 u20 20),Z1727,Z1727⟩,⟨(R u113 Z2553 113),(R Z5801 u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z4050,(R Z7232 u88 88),Z282⟩,⟨(R Z1142 u88 88),(R (R Z4942 u20 20) u100 100),Z7813,(R Z1142 u88 88)⟩,⟨Z2036,(R Z5427 u120 120),Z2036,Z2036⟩,⟨Z2841,Z6194,Z2841,Z2841⟩⟩,⟨⟨Z504,Z4200,(R (R Z7364 u35 35) u99 99),Z504⟩,⟨Z1374,Z5066,Z1374,Z1374⟩,⟨(R Z2241 u99 99),Z5570,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z6535 u35 35) u99 99),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z600,(R Z4406 u120 120),(R (R Z7492 u35 35) u99 99),Z600⟩,⟨(R u93 Z1494 93),(R Z5193 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R Z5689 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3433,(R Z6823 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7086 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z967,Z4666,Z7712,Z967⟩,⟨Z1835,(R Z5341 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R (R Z5831 u103 103) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4094,(R (R Z7258 u35 35) u99 99),(R Z323 u8 8)⟩,⟨Z1193,(R Z4981 u100 100),Z1193,Z1193⟩,⟨Z2133,(R Z5466 u100 100),Z2133,Z2133⟩,⟨(R u64 Z2857 64),Z6288,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z539,(R Z4240 u120 120),(R (R (R Z7402 u35 35) u80 80) u99 99),Z539⟩,⟨Z1405,Z5088,Z1405,Z1405⟩,⟨Z2272,Z5606,Z2272,Z2272⟩,⟨(R Z3207 u128 128),(R (R Z6588 u35 35) u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R (R Z7537 u35 35) u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5231 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z5718,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3488,(R (R Z6852 u35 35) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,Z7152,(R u65 Z125 65)⟩,⟨Z1025,(R Z4708 u127 127),Z7748,Z1025⟩,⟨Z1943,(R Z5368 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z5868 u127 127),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4127 u20 20),(R Z7296 u80 80),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1278,Z5010,Z1278,Z1278⟩,⟨Z2166,(R Z5499 u120 120),Z2166,Z2166⟩,⟨Z2990,(R (R Z6368 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨Z561,(R Z4290 u20 20),(R (R (R Z7435 u35 35) u80 80) u99 99),Z561⟩,⟨(R u60 Z1426 60),(R Z5137 u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2307 45),Z5633,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z6755 u35 35) u99 99),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z745,(R Z4510 u127 127),(R (R Z7603 u35 35) u99 99),Z745⟩,⟨(R u29 Z1568 29),Z5259,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),(R Z5743 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,(R Z6902 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z6987,(R u65 Z21 65)⟩,⟨Z796,(R (R Z4559 u100 100) u103 103),(R Z7661 u88 88),Z796⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5294 u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2524 49),(R Z5781 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R Z7194 u80 80),(R u65 Z226 65)⟩,⟨Z1102,Z4926,(R (R Z7784 u35 35) u99 99),Z1102⟩,⟨Z1976,(R Z5401 u20 20),Z1976,Z1976⟩,⟨(R Z2786 u120 120),(R Z6110 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z489,(R Z4174 u120 120),(R Z7341 u88 88),Z489⟩,⟨Z1349,(R Z5047 u120 120),Z1349,Z1349⟩,⟨Z2212,(R Z5541 u127 127),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6480 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z581,(R Z4356 u120 120),(R (R (R Z7459 u35 35) u80 80) u99 99),Z581⟩,⟨(R u29 Z1473 29),Z5172,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z5666 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z6785 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z7032,(R u1 Z39 1)⟩,⟨Z923,Z4616,Z7691,Z923⟩,⟨Z1756,(R (R Z5323 u20 20) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z5807 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4064,(R (R Z7239 u35 35) u99 99),(R u72 Z287 72)⟩,⟨(R Z1147 u88 88),Z4957,Z7821,(R Z1147 u88 88)⟩,⟨(R Z2054 u8 8),(R Z5439 u120 120),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 Z2845 64),Z6222,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z508,Z4207,Z7373,Z508⟩,⟨Z1382,(R Z5072 u127 127),Z1382,Z1382⟩,⟨Z2246,(R Z5580 u127 127),Z2246,Z2246⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6560,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z607,(R Z4418 u127 127),(R Z7505 u88 88),Z607⟩,⟨(R u93 Z1499 93),(R Z5197 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R (R Z6830 u35 35) u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7111 u88 88),(R u65 Z71 65)⟩,⟨Z972,(R Z4679 u120 120),Z7723,Z972⟩,⟨(R Z1839 u35 35),(R Z5350 u20 20),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2651 u20 20),(R Z5839 u120 120),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4106 u120 120),(R (R Z7263 u35 35) u99 99),(R u72 Z331 72)⟩,⟨(R Z1198 u88 88),Z4989,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R Z5472 u100 100) u127 127),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,(R Z4251 u127 127),(R Z7419 u80 80),Z544⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨(R Z2290 u100 100),(R Z5612 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3237,(R (R Z6596 u35 35) u99 99),Z3237,Z3237⟩⟩,⟨⟨Z692,(R Z4466 u127 127),Z7558,Z692⟩,⟨(R u93 Z1533 93),Z5242,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z5724 u127 127),Z2435,Z2435⟩,⟨Z3495,Z6861,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7161,Z141⟩,⟨Z1035,(R (R Z4718 u120 120) u127 127),Z7757,Z1035⟩,⟨Z1948,(R (R Z5373 u20 20) u100 100),Z1948,Z1948⟩,⟨Z2749,(R (R Z5996 u35 35) u99 99),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z4132,(R Z7301 u80 80),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R (R Z5017 u100 100) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R Z5508 u127 127),Z2176,Z2176⟩,⟨(R Z2994 u124 124),(R (R Z6414 u35 35) u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4310 u20 20) u127 127),(R Z7439 u80 80),Z565⟩,⟨Z1441,Z5141,Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z5641,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6760,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z750,(R Z4516 u100 100),(R Z7635 u88 88),Z750⟩,⟨(R u93 Z1582 93),(R Z5264 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R (R Z5749 u120 120) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,(R (R Z6934 u80 80) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7001 u35 35) u99 99),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4572 u100 100),(R Z7665 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5299 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5788 u100 100) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3880,(R Z7198 u80 80),Z247⟩,⟨Z1111,Z4932,(R (R Z7792 u35 35) u99 99),Z1111⟩,⟨Z2001,(R (R Z5407 u20 20) u127 127),Z2001,Z2001⟩,⟨Z2797,(R (R Z6134 u35 35) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z496,Z4183,Z7348,Z496⟩,⟨Z1356,(R Z5056 u127 127),Z1356,Z1356⟩,⟨Z2218,(R (R Z5550 u100 100) u127 127),Z2218,Z2218⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6488 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z585,(R Z4367 u127 127),(R Z7465 u80 80),Z585⟩,⟨(R u93 Z1486 93),(R Z5179 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z5671 u100 100) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3390,(R Z6789 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7054,(R u1 Z43 1)⟩,⟨Z931,(R (R Z4633 u103 103) u120 120),(R (R Z7698 u35 35) u99 99),Z931⟩,⟨(R Z1762 u100 100),(R Z5331 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),(R Z5816 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z4074,Z7244,Z291⟩,⟨Z1158,(R Z4965 u127 127),Z7830,Z1158⟩,⟨Z2083,Z5448,Z2083,Z2083⟩,⟨(R u64 Z2849 64),Z6242,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z512,Z4218,Z7381,Z512⟩,⟨Z1391,(R Z5076 u20 20),Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z5587,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6574 u35 35) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4430 u100 100),(R (R Z7522 u35 35) u99 99),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5207 u20 20) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z5703 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z6839 u35 35) u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,Z7122,(R u1 Z90 1)⟩,⟨Z985,(R Z4691 u127 127),(R (R Z7735 u35 35) u99 99),Z985⟩,⟨Z1871,(R Z5357 u20 20),Z1871,Z1871⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z5849 u120 120) u127 127),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4115,Z7275,(R u72 Z380 72)⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨Z2156,Z5479,Z2156,Z2156⟩,⟨Z2946,(R (R (R Z6314 u35 35) u80 80) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z548,(R Z4262 u20 20),(R (R (R (R Z7425 u35 35) u80 80) u88 88) u99 99),Z548⟩,⟨Z1413,Z5118,Z1413,Z1413⟩,⟨(R (R Z2294 u100 100) u124 124),Z5618,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6680,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z714,(R Z4476 u100 100),(R Z7576 u88 88),Z714⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨Z2457,(R Z5730 u103 103),Z2457,Z2457⟩,⟨Z3503,Z6869,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3800,Z7177,(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1040 u88 88),(R Z4731 u127 127),(R (R Z7770 u35 35) u99 99),(R Z1040 u88 88)⟩,⟨Z1956,(R (R Z5377 u20 20) u100 100),Z1956,Z1956⟩,⟨Z2758,(R Z6042 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z447 65),Z4139,Z7309,(R u65 Z447 65)⟩,⟨Z1315,Z5024,Z1315,Z1315⟩,⟨Z2182,(R Z5522 u100 100),Z2182,Z2182⟩,⟨Z2999,Z6440,Z2999,Z2999⟩⟩,⟨⟨Z569,Z4322,(R (R (R Z7444 u35 35) u80 80) u99 99),Z569⟩,⟨Z1447,(R Z5150 u100 100),Z1447,Z1447⟩,⟨(R u109 Z2318 109),(R Z5646 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R Z6767 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u80 80),Z4527,(R Z7641 u88 88),(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),(R Z5275 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),(R Z5759 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z6948,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7007 u35 35) u99 99),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4587 u100 100) u127 127),(R Z7673 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5306 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z5795 u103 103) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3884,Z7210,(R Z270 u8 8)⟩,⟨Z1120,(R Z4938 u20 20),Z7806,Z1120⟩,⟨Z2031,(R (R Z5413 u20 20) u120 120),Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),Z6156,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z500,(R Z4192 u20 20),Z7356,Z500⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨(R Z2236 u99 99),(R Z5560 u103 103),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3061 60),Z6520,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z591,(R Z4382 u100 100),(R Z7471 u80 80),Z591⟩,⟨(R u93 Z1490 93),(R Z5186 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z5681 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3422,Z6803,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R (R (R Z7073 u35 35) u80 80) u99 99),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),(R (R Z4646 u103 103) u127 127),(R (R Z7703 u35 35) u99 99),(R Z957 u20 20)⟩,⟨Z1831,(R (R Z5336 u20 20) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R (R Z5822 u103 103) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,(R Z4084 u100 100),Z7252,Z314⟩,⟨Z1170,(R Z4975 u120 120),Z7840,Z1170⟩,⟨(R u109 Z2116 109),(R Z5456 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,Z6252,Z2853,Z2853⟩⟩,⟨⟨Z522,Z4227,Z7393,Z522⟩,⟨Z1395,(R Z5082 u20 20),Z1395,Z1395⟩,⟨(R u60 Z2258 60),(R Z5597 u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 Z3169 64),(R (R Z6580 u35 35) u99 99),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4438 u103 103),(R (R Z7533 u35 35) u99 99),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5218 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z5713 u100 100) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3465,(R (R Z6848 u35 35) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7138 u35 35) u99 99),(R u1 Z102 1)⟩,⟨Z1018,(R Z4696 u120 120),(R (R Z7739 u35 35) u99 99),Z1018⟩,⟨Z1924,(R (R Z5363 u20 20) u100 100),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z5859 u120 120) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4120 u127 127),Z7284,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5004 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2160,Z5492,Z2160,Z2160⟩,⟨Z2965,(R Z6334 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z556,(R (R Z4276 u20 20) u100 100),(R (R Z7430 u80 80) u88 88),Z556⟩,⟨Z1419,(R Z5126 u127 127),Z1419,Z1419⟩,⟨(R u45 Z2302 45),(R Z5627 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3273 64),Z6704,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4492,(R (R Z7598 u35 35) u99 99),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5254 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5736,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3538,Z6875,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z175,Z3830,Z7183,Z175⟩,⟨(R u93 Z1070 93),Z4910,(R (R Z7774 u35 35) u99 99),(R u93 Z1070 93)⟩,⟨Z1966,(R (R Z5386 u20 20) u120 120),Z1966,Z1966⟩,⟨Z2770,(R (R Z6066 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z472,(R Z4151 u100 100),(R Z7320 u88 88),Z472⟩,⟨Z1328,(R Z5031 u103 103),Z1328,Z1328⟩,⟨Z2186,Z5530,Z2186,Z2186⟩,⟨Z3018,(R Z6456 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z573,Z4334,(R Z7449 u80 80),Z573⟩,⟨Z1456,(R (R Z5156 u100 100) u127 127),Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R Z5653 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z6774,Z3339,Z3339⟩⟩,⟨⟨Z780,(R Z4540 u120 120),(R Z7650 u88 88),Z780⟩,⟨(R u64 Z1624 64),Z5283,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),(R (R Z5770 u100 100) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z6956,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z6976 u88 88),(R u1 Z18 1)⟩,⟨Z789,(R Z4552 u127 127),(R (R (R Z7656 u35 35) u88 88) u99 99),Z789⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5291 u103 103) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z5777 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3873,(R Z7191 u80 80),(R Z191 u100 100)⟩,⟨Z1091,(R Z4920 u127 127),(R (R Z7780 u35 35) u99 99),Z1091⟩,⟨Z1973,(R (R Z5395 u20 20) u103 103),Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z6086,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z484,Z4163,(R Z7333 u88 88),Z484⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨Z2205,Z5535,Z2205,Z2205⟩,⟨(R Z3049 u124 124),(R Z6472 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z578,Z4346,(R (R (R Z7456 u35 35) u80 80) u99 99),Z578⟩,⟨(R Z1464 u124 124),(R Z5164 u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),(R Z5662 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R Z6782 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7022,(R u1 Z36 1)⟩,⟨Z920,(R Z4607 u120 120),(R Z7683 u88 88),Z920⟩,⟨Z1735,(R Z5316 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z5803 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4054,(R Z7233 u88 88),(R u72 Z284 72)⟩,⟨(R Z1143 u88 88),(R (R Z4948 u20 20) u120 120),Z7818,(R Z1143 u88 88)⟩,⟨Z2042,(R Z5433 u100 100),Z2042,Z2042⟩,⟨(R u64 Z2842 64),(R (R Z6198 u35 35) u99 99),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z505,Z4202,(R (R Z7365 u35 35) u99 99),Z505⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨Z2242,(R Z5573 u120 120),Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R (R Z6536 u35 35) u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,(R Z4408 u120 120),Z7499,Z601⟩,⟨(R u93 Z1495 93),(R Z5194 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z5691,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3434,(R Z6824 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7100,(R u65 Z68 65)⟩,⟨Z968,(R Z4670 u127 127),Z7714,Z968⟩,⟨Z1836,(R (R Z5342 u20 20) u100 100),Z1836,Z1836⟩,⟨(R Z2626 u99 99),(R (R Z5833 u103 103) u120 120),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z325 u8 8),Z4095,(R (R Z7259 u35 35) u99 99),(R Z325 u8 8)⟩,⟨(R Z1195 u88 88),(R Z4983 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z5468 u100 100),Z2136,Z2136⟩,⟨(R u64 Z2858 64),(R Z6294 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z541,Z4246,(R Z7406 u80 80),Z541⟩,⟨Z1406,Z5093,Z1406,Z1406⟩,⟨Z2275,(R Z5607 u127 127),Z2275,Z2275⟩,⟨(R Z3208 u128 128),(R (R Z6590 u35 35) u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z671,(R Z4454 u120 120),Z7547,Z671⟩,⟨(R u93 Z1530 93),(R Z5234 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5719,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R (R Z6853 u35 35) u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7154,(R u65 Z126 65)⟩,⟨Z1029,(R Z4714 u120 120),Z7749,Z1029⟩,⟨Z1945,(R (R Z5369 u20 20) u120 120),Z1945,Z1945⟩,⟨Z2731,(R (R Z5871 u120 120) u127 127),Z2731,Z2731⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4128 u20 20),(R Z7297 u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R Z5011 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z5502 u127 127),Z2170,Z2170⟩,⟨Z2991,Z6382,Z2991,Z2991⟩⟩,⟨⟨Z562,(R Z4294 u20 20),(R Z7436 u80 80),Z562⟩,⟨(R u60 Z1429 60),(R Z5138 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2308 45),Z5636,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3279 64),Z6757,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z746,(R Z4511 u127 127),Z7614,Z746⟩,⟨(R u29 Z1569 29),(R Z5260 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z5745,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3546,(R Z6905 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6994,(R u65 Z22 65)⟩,⟨(R Z802 u8 8),(R (R Z4560 u100 100) u103 103),(R Z7662 u88 88),(R Z802 u8 8)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5296,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z5782 u100 100) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7195 u80 80),(R u65 Z227 65)⟩,⟨Z1106,(R Z4927 u100 100),(R (R Z7785 u35 35) u99 99),Z1106⟩,⟨Z1987,(R (R Z5402 u20 20) u127 127),Z1987,Z1987⟩,⟨Z2787,Z6114,Z2787,Z2787⟩⟩,⟨⟨Z491,(R Z4175 u120 120),(R (R Z7344 u35 35) u99 99),Z491⟩,⟨Z1353,(R Z5050 u127 127),Z1353,Z1353⟩,⟨(R Z2213 u35 35),(R Z5546 u100 100),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u60 Z3054 60),(R Z6482 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z582,Z4362,(R Z7462 u80 80),Z582⟩,⟨(R u29 Z1483 29),(R Z5174 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z5667 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,(R Z6786 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R Z7038 u80 80),(R u1 Z40 1)⟩,⟨Z924,(R Z4618 u127 127),Z7694,Z924⟩,⟨(R Z1759 u100 100),(R Z5325 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),(R Z5810 u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4066,Z7241,(R u72 Z288 72)⟩,⟨Z1148,Z4961,Z7823,Z1148⟩,⟨(R Z2056 u8 8),Z5441,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2846,(R Z6234 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z509,Z4211,Z7375,Z509⟩,⟨Z1383,(R Z5073 u20 20),Z1383,Z1383⟩,⟨Z2249,(R Z5582 u120 120),Z2249,Z2249⟩,⟨(R u60 Z3072 60),Z6562,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z611,(R Z4419 u127 127),(R Z7509 u88 88),Z611⟩,⟨Z1500,(R (R Z5198 u20 20) u100 100),Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z5697 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3455,Z6832,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7112 u88 88),Z87⟩,⟨Z979,Z4686,Z7728,Z979⟩,⟨(R Z1840 u35 35),(R (R Z5351 u20 20) u127 127),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z5845,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4107 u120 120),Z7266,(R u72 Z332 72)⟩,⟨(R Z1199 u88 88),(R Z4990 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R Z5473 u103 103),Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z6306 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,(R Z4254 u20 20),(R Z7420 u80 80),Z545⟩,⟨Z1410,(R Z5111 u120 120),Z1410,Z1410⟩,⟨(R Z2291 u124 124),(R (R Z5613 u100 100) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6620,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z694,(R Z4467 u127 127),(R Z7567 u88 88),Z694⟩,⟨(R u93 Z1534 93),(R Z5243 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2447 64),(R Z5725 u103 103),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3498,Z6863,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3793,Z7163,(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1036 u88 88),(R (R Z4719 u120 120) u127 127),Z7760,(R Z1036 u88 88)⟩,⟨Z1950,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1950,Z1950⟩,⟨Z2750,Z6020,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R Z7302 u80 80),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R Z5019 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z5516,Z2177,Z2177⟩,⟨(R Z2995 u124 124),(R (R Z6416 u35 35) u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z566,Z4314,(R Z7440 u80 80),Z566⟩,⟨Z1442,Z5142,Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R Z5642 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6761,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z767,Z4519,(R Z7637 u88 88),Z767⟩,⟨(R u93 Z1590 93),(R Z5267 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z5752 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R (R (R Z6937 u35 35) u80 80) u99 99),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7002 u35 35) u99 99),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4576 u100 100) u120 120),(R Z7667 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5301,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5791 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3881,(R Z7199 u80 80),Z267⟩,⟨Z1114,(R Z4933 u120 120),(R (R Z7794 u35 35) u99 99),Z1114⟩,⟨(R Z2002 u35 35),(R (R Z5408 u20 20) u120 120),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2807,(R (R Z6136 u35 35) u99 99),Z2807,Z2807⟩⟩,⟨⟨Z497,(R Z4186 u127 127),Z7349,Z497⟩,⟨Z1357,(R Z5057 u20 20),Z1357,Z1357⟩,⟨Z2219,(R Z5551 u103 103),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z6498 u35 35) u99 99),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z588,Z4370,(R Z7468 u80 80),Z588⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z5673,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3412,(R Z6790 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7068 u80 80),(R u1 Z44 1)⟩,⟨Z932,(R (R Z4634 u103 103) u120 120),(R (R Z7699 u35 35) u99 99),Z932⟩,⟨Z1763,(R (R Z5332 u20 20) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z5817 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z4079,(R (R Z7248 u35 35) u99 99),Z293⟩,⟨Z1160,(R Z4969 u100 100),Z7833,Z1160⟩,⟨(R u45 Z2084 45),(R Z5450 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R Z6246 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z513,Z4219,Z7383,Z513⟩,⟨Z1392,(R Z5077 u20 20),Z1392,Z1392⟩,⟨(R u60 Z2254 60),Z5592,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6576 u35 35) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4431 u100 100),Z7528,(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),Z5209,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z5704 u120 120) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3462,Z6840,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R (R Z7128 u35 35) u99 99),(R u1 Z91 1)⟩,⟨Z986,(R Z4692 u127 127),(R (R Z7736 u35 35) u99 99),Z986⟩,⟨(R u45 Z1873 45),(R Z5358 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z5855,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4116,Z7279,(R u72 Z383 72)⟩,⟨Z1216,(R Z4998 u120 120),Z1216,Z1216⟩,⟨Z2157,(R Z5480 u127 127),Z2157,Z2157⟩,⟨(R u60 Z2958 60),(R (R (R Z6316 u35 35) u80 80) u99 99),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,(R Z4266 u20 20),(R (R Z7426 u80 80) u88 88),Z550⟩,⟨Z1414,Z5121,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z5621 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6693,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4482 u103 103),Z7581,(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5248 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2466,(R (R Z5731 u103 103) u127 127),Z2466,Z2466⟩,⟨Z3505,Z6870,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3811,(R (R Z7179 u35 35) u99 99),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1041 u88 88),(R Z4732 u127 127),(R (R Z7771 u35 35) u99 99),(R Z1041 u88 88)⟩,⟨Z1960,(R (R (R Z5378 u20 20) u100 100) u120 120),Z1960,Z1960⟩,⟨Z2760,Z6046,Z2760,Z2760⟩⟩,⟨⟨Z455,Z4142,(R (R Z7311 u35 35) u99 99),Z455⟩,⟨Z1321,(R Z5025 u120 120),Z1321,Z1321⟩,⟨Z2183,Z5526,Z2183,Z2183⟩,⟨(R u60 Z3005 60),Z6444,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z570,Z4328,(R Z7445 u80 80),Z570⟩,⟨Z1450,(R Z5152 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R Z5648 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),Z4531,(R (R (R Z7643 u35 35) u88 88) u99 99),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z5276 u100 100) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z5760 u100 100) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3568,(R (R Z6950 u35 35) u99 99),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,Z7011,(R u65 Z31 65)⟩,⟨Z883,(R (R Z4588 u100 100) u127 127),(R Z7674 u88 88),Z883⟩,⟨Z1712,(R Z5308 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z5796,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3885,Z7212,(R u72 Z275 72)⟩,⟨Z1128,(R Z4939 u20 20),Z7808,Z1128⟩,⟨Z2032,(R (R (R Z5414 u20 20) u120 120) u127 127),Z2032,Z2032⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6178,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,Z4194,Z7360,Z501⟩,⟨Z1368,(R Z5063 u100 100),Z1368,Z1368⟩,⟨(R Z2237 u99 99),(R Z5561 u103 103),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3062 60),Z6524,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z593,(R Z4383 u100 100),(R Z7474 u80 80),Z593⟩,⟨(R u93 Z1491 93),(R Z5188 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z5682 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3424,(R (R Z6809 u35 35) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7078 u80 80),(R u65 Z64 65)⟩,⟨(R Z958 u20 20),(R (R Z4647 u103 103) u127 127),Z7706,(R Z958 u20 20)⟩,⟨Z1832,(R Z5338 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z5824 u103 103) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z317,Z4087,Z7254,Z317⟩,⟨Z1172,(R Z4978 u127 127),Z7843,Z1172⟩,⟨(R u109 Z2121 109),(R Z5460 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2854 64),Z6254,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z531,Z4231,Z7395,Z531⟩,⟨Z1396,(R (R Z5084 u20 20) u120 120),Z1396,Z1396⟩,⟨(R u60 Z2261 60),Z5599,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3183,(R (R Z6582 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,(R (R Z7534 u35 35) u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5220,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z5715 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R (R Z6849 u35 35) u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R (R Z7139 u35 35) u99 99),(R u65 Z115 65)⟩,⟨Z1019,Z4702,Z7742,Z1019⟩,⟨Z1936,(R Z5364 u20 20),Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z5862 u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4122,Z7288,(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5005,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2162,(R Z5495 u120 120),Z2162,Z2162⟩,⟨Z2978,Z6350,Z2978,Z2978⟩⟩,⟨⟨Z557,(R Z4278 u20 20),(R (R Z7431 u80 80) u88 88),Z557⟩,⟨(R u60 Z1420 60),Z5131,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2304 45),(R (R Z5628 u103 103) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3274 64),Z6748,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z722,Z4494,(R (R Z7599 u35 35) u99 99),Z722⟩,⟨(R u29 Z1565 29),Z5256,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5737 u127 127),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3540,Z6878,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3854,Z7185,(R u72 Z178 72)⟩,⟨(R u93 Z1076 93),(R Z4911 u100 100),(R (R Z7776 u35 35) u99 99),(R u93 Z1076 93)⟩,⟨Z1967,(R Z5388 u20 20),Z1967,Z1967⟩,⟨Z2778,(R (R Z6068 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨Z475,(R Z4152 u100 100),Z7321,Z475⟩,⟨Z1330,(R (R Z5032 u103 103) u120 120),Z1330,Z1330⟩,⟨Z2187,(R Z5531 u127 127),Z2187,Z2187⟩,⟨Z3045,(R (R (R Z6458 u35 35) u88 88) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z574,Z4336,(R Z7450 u80 80),Z574⟩,⟨Z1460,(R Z5157 u103 103),Z1460,Z1460⟩,⟨(R u109 Z2323 109),Z5654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z6775,Z3341,Z3341⟩⟩,⟨⟨Z781,Z4546,(R (R (R Z7652 u35 35) u88 88) u99 99),Z781⟩,⟨(R u64 Z1625 64),(R Z5284 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2516 113),(R Z5772 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z6971 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z6979 u88 88),(R u65 Z19 65)⟩,⟨Z790,(R Z4555 u100 100),(R (R (R Z7657 u35 35) u88 88) u99 99),Z790⟩,⟨(R (R Z1655 u80 80) u128 128),Z5292,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2522,(R (R Z5778 u100 100) u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R Z7192 u80 80),(R u1 Z195 1)⟩,⟨Z1095,(R Z4921 u20 20),(R (R Z7782 u35 35) u99 99),Z1095⟩,⟨Z1974,(R (R (R Z5396 u20 20) u103 103) u127 127),Z1974,Z1974⟩,⟨(R Z2784 u120 120),Z6092,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z486,Z4167,(R Z7337 u88 88),Z486⟩,⟨Z1347,(R Z5043 u120 120),Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z5537,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6478 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4350,(R (R (R Z7457 u35 35) u80 80) u99 99),Z579⟩,⟨(R Z1465 u124 124),(R (R Z5168 u103 103) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R Z5663 u100 100),Z2329,Z2329⟩,⟨Z3359,(R Z6783 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7025,(R u1 Z37 1)⟩,⟨Z921,(R Z4608 u120 120),(R Z7685 u88 88),Z921⟩,⟨Z1736,(R Z5318 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5805,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4058 u20 20),(R Z7234 u88 88),(R u72 Z285 72)⟩,⟨(R Z1144 u88 88),(R Z4950 u20 20),Z7819,(R Z1144 u88 88)⟩,⟨Z2044,Z5434,Z2044,Z2044⟩,⟨Z2843,(R (R Z6200 u35 35) u99 99),Z2843,Z2843⟩⟩,⟨⟨Z506,Z4203,(R (R Z7368 u35 35) u99 99),Z506⟩,⟨Z1380,(R Z5069 u120 120),Z1380,Z1380⟩,⟨Z2244,(R Z5576 u127 127),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6538,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z605,Z4414,(R Z7501 u88 88),Z605⟩,⟨(R u93 Z1496 93),(R Z5195 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5693,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3451,(R Z6825 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7107 u88 88),(R u65 Z69 65)⟩,⟨Z969,(R Z4671 u127 127),Z7716,Z969⟩,⟨Z1837,(R Z5345 u20 20),Z1837,Z1837⟩,⟨Z2628,(R (R (R Z5834 u103 103) u120 120) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z328 72),Z4098,(R (R Z7260 u35 35) u99 99),(R u72 Z328 72)⟩,⟨(R Z1196 u88 88),Z4986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2144,(R (R Z5469 u100 100) u120 120),Z2144,Z2144⟩,⟨Z2859,(R Z6298 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z542,Z4247,(R Z7408 u80 80),Z542⟩,⟨Z1407,(R Z5098 u120 120),Z1407,Z1407⟩,⟨Z2281,(R Z5608 u100 100),Z2281,Z2281⟩,⟨Z3209,(R (R Z6592 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z682,(R Z4455 u120 120),Z7549,Z682⟩,⟨(R u93 Z1531 93),Z5235,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z5721 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R Z6854 u35 35) u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7158,(R u65 Z128 65)⟩,⟨Z1030,(R Z4715 u120 120),Z7752,Z1030⟩,⟨Z1946,(R Z5371 u20 20),Z1946,Z1946⟩,⟨Z2734,(R Z5970 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z406,Z4130,(R (R (R Z7298 u35 35) u80 80) u99 99),Z406⟩,⟨(R u93 Z1286 93),(R Z5014 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R Z5504 u120 120),Z2174,Z2174⟩,⟨Z2992,Z6390,Z2992,Z2992⟩⟩,⟨⟨Z563,(R (R Z4298 u20 20) u120 120),(R Z7437 u80 80),Z563⟩,⟨(R u60 Z1432 60),Z5139,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),(R Z5637 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3280 64),Z6758,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z747,(R Z4512 u127 127),(R Z7633 u88 88),Z747⟩,⟨(R u93 Z1580 93),Z5261,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R Z5746 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,Z6912,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z6995,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4564 u100 100),(R Z7663 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R Z5297 u127 127),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R (R Z5784 u100 100) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7196 u80 80),(R u65 Z233 65)⟩,⟨Z1107,Z4928,(R (R Z7787 u35 35) u99 99),Z1107⟩,⟨(R Z1998 u35 35),(R (R Z5404 u20 20) u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2795,Z6118,Z2795,Z2795⟩⟩,⟨⟨Z492,(R Z4176 u120 120),Z7346,Z492⟩,⟨Z1354,(R Z5052 u120 120),Z1354,Z1354⟩,⟨(R Z2214 u35 35),(R (R Z5547 u100 100) u120 120),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3055 60),(R Z6484 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z583,Z4364,(R Z7463 u80 80),Z583⟩,⟨(R u93 Z1484 93),Z5176,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R (R Z5668 u100 100) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z6787 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7047,(R u1 Z41 1)⟩,⟨Z926,(R Z4619 u127 127),Z7695,Z926⟩,⟨(R Z1760 u100 100),(R Z5329 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,(R Z5812 u120 120),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z289 72),Z4068,Z7242,(R u72 Z289 72)⟩,⟨Z1154,(R Z4962 u120 120),Z7824,Z1154⟩,⟨(R u72 Z2071 72),Z5443,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2847,(R Z6235 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z510,(R Z4215 u100 100),Z7377,Z510⟩,⟨Z1388,(R Z5074 u20 20),Z1388,Z1388⟩,⟨(R u60 Z2250 60),(R (R Z5583 u120 120) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6570 u35 35) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R (R Z7513 u35 35) u99 99),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5204 u20 20) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R Z5698 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7114 u88 88),Z88⟩,⟨Z983,Z4687,(R (R Z7733 u35 35) u99 99),Z983⟩,⟨(R Z1842 u35 35),(R Z5352 u20 20),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z5846 u127 127),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4108 u120 120),Z7269,(R u72 Z334 72)⟩,⟨Z1203,Z4991,Z1203,Z1203⟩,⟨Z2152,Z5474,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z6309 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,(R Z4256 u20 20),(R (R Z7423 u80 80) u88 88),Z546⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5615 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 Z3266 64),Z6648,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z695,Z4471,(R (R (R Z7569 u35 35) u88 88) u99 99),Z695⟩,⟨(R u93 Z1535 93),Z5245,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2453,(R Z5727 u103 103),Z2453,Z2453⟩,⟨Z3500,Z6864,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3794,Z7168,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1038 u88 88),(R (R Z4720 u120 120) u127 127),Z7764,(R Z1038 u88 88)⟩,⟨Z1951,(R (R Z5375 u20 20) u100 100),Z1951,Z1951⟩,⟨Z2754,Z6030,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R Z7303 u80 80),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z5020 u100 100) u127 127),Z1304,Z1304⟩,⟨Z2178,(R Z5517 u120 120),Z2178,Z2178⟩,⟨(R Z2996 u124 124),Z6426,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z567,Z4316,(R Z7441 u80 80),Z567⟩,⟨Z1444,(R Z5144 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2316 109),(R Z5643 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z6764 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z771 u80 80),Z4520,(R Z7638 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5271 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z5754 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R Z6940 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7003 u35 35) u99 99),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4583 u100 100),(R Z7668 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5302 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z5792 u103 103) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3882,(R Z7203 u88 88),(R Z268 u8 8)⟩,⟨Z1117,(R Z4936 u127 127),Z7803,Z1117⟩,⟨(R Z2003 u35 35),(R Z5410 u20 20),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6146,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z498,(R Z4187 u127 127),Z7351,Z498⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨Z2222,(R Z5555 u120 120),Z2222,Z2222⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z6500 u35 35) u99 99),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z589,Z4374,(R Z7469 u80 80),Z589⟩,⟨(R u93 Z1488 93),(R Z5182 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z5676 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,(R (R Z6797 u35 35) u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R Z7069 u80 80),(R u1 Z45 1)⟩,⟨Z933,(R (R Z4635 u103 103) u120 120),(R (R Z7700 u35 35) u99 99),Z933⟩,⟨Z1829,(R Z5334 u20 20),Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R (R Z5819 u103 103) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z4080,Z7250,Z298⟩,⟨Z1164,Z4970,Z7837,Z1164⟩,⟨(R u45 Z2089 45),(R Z5453 u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2851 64),(R Z6247 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z518,Z4220,Z7384,Z518⟩,⟨Z1393,(R (R Z5078 u20 20) u100 100),Z1393,Z1393⟩,⟨(R u60 Z2256 60),Z5593,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6578 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4432 u100 100),(R (R Z7531 u35 35) u99 99),(R Z617 u80 80)⟩,⟨(R u29 Z1507 29),Z5211,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R Z5707 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,Z6843,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,Z7131,(R u1 Z99 1)⟩,⟨Z988,(R Z4694 u120 120),(R (R Z7737 u35 35) u99 99),Z988⟩,⟨(R u109 Z1906 109),(R (R Z5359 u20 20) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z5856 u127 127),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4118 u127 127),Z7280,(R u72 Z386 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5001 u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2158,(R (R Z5484 u103 103) u120 120),Z2158,Z2158⟩,⟨(R u60 Z2959 60),(R Z6318 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,(R Z4272 u20 20),(R (R Z7428 u80 80) u88 88),Z551⟩,⟨Z1416,(R Z5123 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z5623,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6694,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4487,Z7584,(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2472,Z5732,Z2472,Z2472⟩,⟨Z3528,Z6872,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3813,Z7181,(R u72 Z172 72)⟩,⟨Z1042,Z4904,(R (R Z7772 u35 35) u99 99),Z1042⟩,⟨Z1962,(R (R Z5380 u20 20) u100 100),Z1962,Z1962⟩,⟨Z2768,Z6050,Z2768,Z2768⟩⟩,⟨⟨Z459,Z4143,Z7317,Z459⟩,⟨Z1323,Z5027,Z1323,Z1323⟩,⟨Z2184,Z5527,Z2184,Z2184⟩,⟨(R u60 Z3006 60),(R Z6452 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z571,(R Z4330 u100 100),(R Z7446 u80 80),Z571⟩,⟨Z1451,(R (R Z5153 u100 100) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R (R Z5649 u120 120) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R (R Z6770 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z776,(R Z4538 u120 120),(R Z7646 u88 88),Z776⟩,⟨(R u64 Z1616 64),Z5278,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,Z6952,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,Z7012,(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R Z4591 u103 103),(R Z7675 u88 88),(R Z906 u20 20)⟩,⟨Z1723,(R (R Z5309 u120 120) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z5798 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3886,Z7224,(R u72 Z276 72)⟩,⟨Z1131,(R Z4940 u20 20),Z7809,Z1131⟩,⟨Z2033,(R (R Z5417 u20 20) u127 127),Z2033,Z2033⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6186 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z502,Z4196,(R (R Z7362 u35 35) u99 99),Z502⟩,⟨Z1369,Z5064,Z1369,Z1369⟩,⟨(R Z2239 u99 99),(R (R Z5562 u103 103) u120 120),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6528,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z594,Z4388,(R Z7475 u80 80),Z594⟩,⟨(R u93 Z1492 93),(R (R Z5189 u120 120) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R (R Z5683 u103 103) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3427,(R Z6818 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7083 u88 88),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),Z4654,Z7707,(R Z959 u20 20)⟩,⟨Z1833,(R (R Z5339 u20 20) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z5826 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z4088,Z7255,Z320⟩,⟨Z1174,Z4979,Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R Z5463 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2855 64),(R (R Z6258 u35 35) u99 99),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z533,(R Z4238 u120 120),(R (R Z7399 u80 80) u88 88),Z533⟩,⟨Z1400,(R Z5086 u20 20),Z1400,Z1400⟩,⟨(R u60 Z2262 60),Z5601,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3205 u128 128),(R (R Z6584 u35 35) u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4443,(R (R Z7535 u35 35) u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5224,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),(R (R Z5716 u100 100) u127 127),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3469,(R (R Z6850 u35 35) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R (R Z7140 u35 35) u99 99),(R u65 Z116 65)⟩,⟨Z1023,(R Z4706 u127 127),Z7744,Z1023⟩,⟨Z1937,(R (R Z5365 u20 20) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z5864 u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4123,(R Z7293 u80 80),(R (R u72 Z402 72) u88 88)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2164,Z5497,Z2164,Z2164⟩,⟨Z2979,Z6362,Z2979,Z2979⟩⟩,⟨⟨Z559,(R Z4280 u20 20),(R (R Z7432 u80 80) u88 88),Z559⟩,⟨(R u60 Z1423 60),Z5132,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2305 45),(R (R Z5631 u103 103) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6749 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z724,(R Z4499 u120 120),(R (R Z7600 u35 35) u99 99),Z724⟩,⟨(R u29 Z1566 29),(R Z5257 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5739 u120 120),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3542,Z6879,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3861,(R Z7188 u80 80),(R u72 Z179 72)⟩,⟨(R u93 Z1077 93),Z4916,(R (R Z7777 u35 35) u99 99),(R u93 Z1077 93)⟩,⟨Z1969,(R (R Z5389 u20 20) u127 127),Z1969,Z1969⟩,⟨Z2780,Z6070,Z2780,Z2780⟩⟩,⟨⟨Z478,Z4155,(R (R Z7323 u35 35) u99 99),Z478⟩,⟨Z1332,(R (R Z5035 u103 103) u127 127),Z1332,Z1332⟩,⟨Z2188,(R Z5532 u100 100),Z2188,Z2188⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6460 u35 35) u88 88) u99 99),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4338 u103 103),(R (R (R Z7453 u35 35) u80 80) u99 99),Z575⟩,⟨(R Z1461 u124 124),Z5158,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z5656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6776,Z3351,Z3351⟩⟩,⟨⟨Z783,Z4547,(R (R (R Z7653 u35 35) u88 88) u99 99),Z783⟩,⟨(R u64 Z1626 64),(R Z5287 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2517 113),(R (R Z5773 u100 100) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R (R (R Z6973 u35 35) u88 88) u99 99),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32111 ok32111)
