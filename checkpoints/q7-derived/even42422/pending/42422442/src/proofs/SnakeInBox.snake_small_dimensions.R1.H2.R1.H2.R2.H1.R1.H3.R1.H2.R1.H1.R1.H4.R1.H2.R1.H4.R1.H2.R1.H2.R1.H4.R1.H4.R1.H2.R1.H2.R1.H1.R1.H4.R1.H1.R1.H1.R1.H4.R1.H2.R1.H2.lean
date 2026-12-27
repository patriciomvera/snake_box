import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s38761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 82472901722126) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1144014369366499382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1130494775867523092) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 4899086345) (lf 3244369) (lf 8560027923010472411158) (lf 4899086345)) (node (lf 90673421238059478307651620) (lf 6641530507245635469328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 117659421818926) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 2097275) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 878287698908119056) (lf 6494001601647080685604) (lf 26939175854093)) (node (lf 35737416605713) (lf 6641539521041959993372) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 9372081002112122585152) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 1144003926154002462) (lf 2080563207) (lf 2080563207)) (node (lf 12953510069) (lf 10603528222) (lf 12953510069) (lf 12953510069)) (node (lf 794697) (lf 698136016963354636) (lf 794697) (lf 794697)) (node (lf 14020088513050675347516) (lf 6124994647185017716744) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3309863) (lf 7305649321597894688782) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 954873077803057219) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223011888) (lf 1008923970718318632) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3514795) (lf 135250937036836) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 9371657637358869921808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 1130537657895387172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059469) (lf 9663963152) (lf 1153049059096592422) (lf 114908697059469)) (node (lf 7717953587) (lf 7379472334386467536924) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 9371909876321398472788) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 1098987171132375110) (lf 16443547861) (lf 16443547861))) (node (node (lf 963870385950048390) (lf 139648916504616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 7084360459103108497438) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 17180983304) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 6493929535256949604372) (lf 11074084997)) (node (lf 57727649128487) (lf 14227767363) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1098963531296833558) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940485) (lf 3260781) (lf 135251742343216) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 7896071254737473241142) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1130533259983028262) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 1153049061109858372) (lf 10134659219)) (node (lf 11363716799950764670996) (lf 9371756723147742019612) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098999269653364884) (lf 1130480481410842632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 1130537662458789992) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020865789331144716) (lf 963865988708352046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 9298059819944828796958) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 10403037198) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 1153018270757289992) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 1153018271562596372) (lf 2617434119)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 138550008840236) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 13959913552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 130855843250256) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 7822320286348798918672) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963874826322060) (lf 9372080996614564446262) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1144045712696983726) (lf 1130531061630828592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371454885892) (lf 810737553727979550) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 1130511267736879112) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023657) (lf 6124949611188743929864) (lf 2023657) (lf 2023657))) (node (node (lf 122606218043535) (lf 12080021539) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 963864884028997672) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 7674485122781442850828) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 9076473702282449567758) (lf 1106053)) (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 12885426216) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 1130511268542185492) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110510650499207) (lf 3178841) (lf 9076590800270807924758) (lf 110510650499207)) (node (lf 130304007577771) (lf 85771570872336) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416069) (lf 139649654702126) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 792723704772952100) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 783715955024183312) (lf 8560172045895129923620) (lf 44533509398543)) (node (lf 106114751783085) (lf 7822131141761518780444) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791027728) (lf 8265105225299742343240) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13724936101522781798484) (lf 1130534361507938372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650327059) (lf 107213926793256) (lf 30238650327059) (lf 30238650327059)) (node (lf 12886393012) (lf 7379472335485979164702) (lf 12886393012) (lf 12886393012)) (node (lf 1007709) (lf 698140415009931276) (lf 1007709) (lf 1007709)) (node (lf 141304224719085) (lf 8559964864919107715080) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3391789) (lf 8560036925811680657422) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 13423108168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 15033172008) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 792718756635082774) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3228003) (lf 114360350015526) (lf 24740957888523)) (node (lf 1433647) (lf 864770297587630096) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7896161325630509187124) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 140754334023716) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 1134996725959720976) (lf 9002893910262034235440) (lf 97316510998665)) (node (lf 16308936883) (lf 9297933718055750565916) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 9372081013107238862932) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 140750777180230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 188437) (lf 819749701120606252) (lf 188437) (lf 188437)) (node (lf 1564843) (lf 7896026205547059920926) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 1153011673687425032) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 91269397528596) (lf 13221601413)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 105564659515436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 11007123492) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3482023) (lf 127556503011396) (lf 95118293049477)) (node (lf 131403519221931) (lf 7379508356586416799760) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624713357) (lf 8265042165009354391606) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 1130537658029604902) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 9076843028238220197958) (lf 14161207443)) (node (lf 12685058213) (lf 100066027552796) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 1130484879457419272) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1130534364192292972) (lf 17114783927) (lf 17114783927))) (node (node (lf 846763051944411276) (lf 11677491246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 8265105202209998159902) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 747682759824424974) (lf 1810645) (lf 1810645)) (node (lf 3293443) (lf 9076680864566774104072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 91269531746326) (lf 10134560903)) (node (lf 1417261) (lf 15033983072) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 7822239238048180518958) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 15838961772) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 3416479) (lf 129757942218856) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 9298059812248247402512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436432455) (lf 109964048269376) (lf 5436432455) (lf 5436432455)) (node (lf 1144045712696983726) (lf 1130534360165761072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 9371900838335818137628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105577) (lf 6051171642093026263048) (lf 2105577) (lf 2105577))) (node (node (lf 999903581552459918) (lf 1135006070465912884) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 900815587817930792) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1098963530759962638) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 90169349013516) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 108861181181966) (lf 1597573)) (node (lf 1026915284114751620) (lf 1008911880586788928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 1008916274136809512) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1044920335634071572) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3473755) (lf 9076843001849941131286) (lf 900799099506311300)) (node (lf 130304007577765) (lf 6346391609265000529936) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899512329) (lf 9297978767246163886132) (lf 4899512329) (lf 4899512329)) (node (lf 1621353597059760200) (lf 891802896575283236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398537) (lf 864770297789153296) (lf 7231916401692590342182) (lf 44533509398537)) (node (lf 864788446912544912) (lf 9297870667660967264284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 123158724870216) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101521842143284) (lf 936857584546742342) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118209782145171) (lf 105564055535656) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 7084333437505344225310) (lf 499739) (lf 499739)) (node (lf 680011) (lf 1130493675819008012) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 96766150443016) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 7674728318260832927758) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1135017070347386952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 7084333445201925619756) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 891797948437413910) (lf 1925315) (lf 1925315))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 17181229094) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 9664004112) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747652) (lf 117659824472116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 1130511269750145062) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 1143993478645571600) (lf 9076689893756261417008) (lf 792713258540826760)) (node (lf 1482805) (lf 9371729701549977747484) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260727) (lf 1130533262801600592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 237595) (lf 963864889196724268) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 7822284265248361283614) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 9076545756577952743432) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3506491) (lf 127553281785876) (lf 1105927)) (node (lf 1400875) (lf 14362632278) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 9298059827641410191404) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 11811553307) (lf 15638241477) (lf 15638241477))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 17181474884) (lf 6346382602072256233604)) (node (lf 131404458762415) (lf 100065222246416) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611409) (lf 9371900852629469298742) (lf 15906611409) (lf 15906611409)) (node (lf 8523735147) (lf 140754334040102) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004465171) (lf 1008913529384468508) (lf 29139004465171) (lf 29139004465171)) (node (lf 16443154597) (lf 7896071240443822080028) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 16845438984) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323415) (lf 1108016360619688046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 878307492533633076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 9371954882630858309662) (lf 8389107741) (lf 8389107741)) (node (lf 1810589) (lf 882790748645785614) (lf 1810589) (lf 1810589)) (node (lf 3449251) (lf 1153030365385375752) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 114359276273686) (lf 11208351879)) (node (lf 59926403964965) (lf 16913031292) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 16375570548) (lf 7449927719) (lf 7449927719))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 130857722298476) (lf 6420178585566483398790)) (node (lf 26941189365801) (lf 9371900831738748370960) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747471) (lf 116561118134336) (lf 7449747471) (lf 7449747471)) (node (lf 7986896979) (lf 1130538758212337712) (lf 7986896979) (lf 7986896979))) (node (node (lf 810733704834072708) (lf 963857187447791646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819292327) (lf 9371909845535072895004) (lf 12819292327) (lf 12819292327)) (node (lf 6510272597) (lf 1071941932593037320) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 81372987424776) (lf 1040507) (lf 1040507))) (node (node (lf 352291) (lf 954863187500105782) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 11677319208) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 140747891392526) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 129751768203276) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 135249460641806) (lf 1597575)) (node (lf 30239724216359) (lf 1135012667535679552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 963886874261880872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 1130537656821645332) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 3375457) (lf 114360215797796) (lf 1006739467)) (node (lf 130304812884133) (lf 7379409277394614468624) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059530792) (lf 1062939682415673380) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10035389090457605750792) (lf 963859940119330832) (lf 8560172046994641551398) (lf 10035389090457605750792)) (node (lf 105564995960976) (lf 963856087935942684) (lf 105564995960976) (lf 105564995960976)) (node (lf 102158438002440724053245970) (lf 139651399532616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 1062958374113345606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 1335336) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 8264925058224903012382) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1130500272888872972) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 127552476479496) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 8560226076996030562318) (lf 4630683653)) (node (lf 26940786663461) (lf 963886874261880899) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3342697) (lf 127555160834096) (lf 10537246859)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 138550545711156) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429613) (lf 1130517866820010022) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 936845489248256136) (lf 783715955829489692) (lf 1153051258790969392) (lf 936845489248256136)) (node (lf 64324987297813) (lf 7896017197248293535772) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 138000520839195) (lf 121510330671253) (lf 121510330671253)) (node (lf 65427854778423) (lf 1130538760359821392) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1269907) (lf 1135014320024813612) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 7822320294045380313118) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 140747891376140) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 7674638242969750470664) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 135249863294996) (lf 4764803079)) (node (lf 7181033515) (lf 1135024762163740739) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 13154607172) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154255887) (lf 3211639) (lf 130855172161606) (lf 3154255887)) (node (lf 131403384971407) (lf 7822284257551779889168) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906414733) (lf 123157516910646) (lf 15906414733) (lf 15906414733)) (node (lf 13503584176538450182190) (lf 1130512369932877872) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3556941829) (lf 1135014318951071772) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 7822320292945868685340) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1130494775062216712) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896681) (lf 140753998405750) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399830) (lf 954862082686738484) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 783720896249823272) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 936833944174329870) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 1153049057083326472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 135249997512726) (lf 13356032135)) (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 16509788278) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908614) (lf 3473791) (lf 17181818990) (lf 783713206245908614)) (node (lf 26941189333009) (lf 139647641436176) (lf 26941189333009) (lf 26941189333009)) (node (lf 12322920488879407054862) (lf 9371909865326282195008) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 1130512371275055172) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577388695) (lf 9372080982320913285148) (lf 16577388695) (lf 16577388695)) (node (lf 712777) (lf 1107970729612066824) (lf 712777) (lf 712777)) (node (lf 2056435) (lf 8559955857719852957704) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 12215148598) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 12080021544) (lf 4228243487) (lf 4228243487)) (node (lf 6510321745) (lf 16845537300) (lf 6510321745) (lf 6510321745)) (node (lf 3391773) (lf 7674593209172499939340) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 6493929531958414721038) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1144021519950659638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 12214255656) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 792718756500865044) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 40134926016521) (lf 3293521) (lf 8560036930209727168534) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 6715317483540607893520) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 9371909855430677545006) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 2097403) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 734173610343907344) (lf 1153012775078117412) (lf 44531361898509)) (node (lf 35737416572945) (lf 6715326497336932417564) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436416017) (lf 7896161336625625464904) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415221) (lf 1062957274601717828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691241495) (lf 1144001175226966046) (lf 3691241495) (lf 3691241495)) (node (lf 1499317) (lf 1144001175226744862) (lf 1499317) (lf 1499317)) (node (lf 1549291054145634376) (lf 1130481581190922252) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14020088513050675216444) (lf 6493929528659879837704) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597587) (lf 3326247) (lf 8781388847497343172622) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 954873085252239432) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575601) (lf 14362001448) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1130493676490096662) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 17181212708) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 774698303698042896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 109963242962996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1107975678689460260) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 10939924496) (lf 1153052357631524902) (lf 97316511015049)) (node (lf 7717969971) (lf 7822194192156302082076) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1130537660177088582) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870386419851398) (lf 783720904101576748) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 936833944040112140) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 6493992579054663139336) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 7674521155976508391444) (lf 13221568645)) (node (lf 57727112241161) (lf 14228676692) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910847266882) (lf 100067101294636) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852630117) (lf 1130537656955863062) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293082253) (lf 3309933) (lf 17181311024) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 7895990169053459496976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027415749) (lf 105565330604086) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 1071947981182058534) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 12148170917) (lf 7379517370382741323804) (lf 12148170917) (lf 12148170917)) (node (lf 1098995421161226388) (lf 698136016694919176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 1108013062084804712) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020038606868) (lf 1008901984982138926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 9371846796239801221150) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 16845488142) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 1153049057888632852) (lf 4764917767)) (node (lf 15772016811) (lf 15033172003) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 139649520484396) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3219847) (lf 134154378182736) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 7896107262643771342864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472298791052) (lf 7822320312737077985344) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 131407344877742) (lf 1062946279485440048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 810734798842003486) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437260579116744491030) (lf 8265096193911231774748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 891797947497889800) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 8559919828922833928200) (lf 17248985321) (lf 17248985321))) (node (node (lf 855771350710796430) (lf 12080930868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 11543085096) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1152999579327774732) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 90169483231246) (lf 1138821)) (node (lf 125905692565637) (lf 954870336271843392) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325175) (lf 1144019866924613672) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652176) (lf 891797948303196180) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110510650499205) (lf 3211609) (lf 7674737329858134196246) (lf 110510650499205)) (node (lf 130303739125925) (lf 9297861653864642740240) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1130500274499485732) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 878297594512916496) (lf 9076843009546522525732) (lf 26939175837705)) (node (lf 97318524526737) (lf 7895918118056491204636) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206729) (lf 117661166649416) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781798452) (lf 1130537660042870852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47832447049751) (lf 95668450738216) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 7895981169550786134046) (lf 516157) (lf 516157)) (node (lf 761883) (lf 10403020812) (lf 761883) (lf 761883)) (node (lf 9445872513900345131228) (lf 9076473698983914684424) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 7305703364793423233038) (lf 1409359877)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728433) (lf 1135030259721961512) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 1130500273559961622) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3260771) (lf 127554489745446) (lf 15944059559941)) (node (lf 26941189349415) (lf 900799095143464976) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 116560312827956) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 792724804284579878) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 1134986279256612880) (lf 9076680886557006659632) (lf 114908697043081)) (node (lf 12282388627) (lf 9371720694350722990108) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 123159664394326) (lf 7852433477) (lf 7852433477)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 188425) (lf 864785697394393132) (lf 188425) (lf 188425)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 6494001586253917896712) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 96766955749396) (lf 11074183301)) (node (lf 57727649128457) (lf 1144030866671910996) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295834821) (lf 9371810775139363586092) (lf 14295834821) (lf 14295834821)) (node (lf 7852564517) (lf 16845668388) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246853) (lf 3178869) (lf 130855037943876) (lf 10537246853)) (node (lf 105015240155303) (lf 7822230214356251344912) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832771269) (lf 109963377180726) (lf 14832771269) (lf 14832771269)) (node (lf 16980484269) (lf 1107976778201088038) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 963859940924637212) (lf 1153049061915164752) (lf 7748434236364146507923)) (node (lf 12685058197) (lf 9371765730346996776988) (lf 12685058197) (lf 12685058197)) (node (lf 7986667591) (lf 698140414741495816) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 1130537662727225452) (lf 16577781975) (lf 16577781975))) (node (node (lf 990878240020267148) (lf 1135014320159031342) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107765) (lf 117658348077086) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130494775464869902) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 1153029265873731592) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 96767089967126) (lf 11208302727)) (node (lf 26941055131661) (lf 1144037461594194016) (lf 26941055131661) (lf 26941055131661)) (node (lf 963880284776317062) (lf 7896026214343152943150) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 15973179502) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 3441021) (lf 130857453863016) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 9371846788543219826704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376005703) (lf 9371846814931498893376) (lf 6376005703) (lf 6376005703)) (node (lf 7986913395) (lf 1098975076504469552) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 900806791725080606) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 8265105201110486532124) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108003719927611542) (lf 1044920334828765192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134952) (lf 6124958618387998687240) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 954858784151683112) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1130537656418992142) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 96766418878476) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 114358739402766) (lf 1138823)) (node (lf 1026919682161262724) (lf 12886237248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9371810785588483047582) (lf 13422362664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843843) (lf 1130533258775068692) (lf 843843) (lf 843843))) (node (node (lf 109960357789828) (lf 3490139) (lf 91270471270436) (lf 109960357789828)) (node (lf 103915728511117) (lf 6420178585559972954128) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760168) (lf 1130512369127571492) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 7674638259462424887334) (lf 10035244958226898321416)) (node (lf 105564995961004) (lf 783712100156768284) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329702032) (lf 9298167929425630068808) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980549875) (lf 1130517868967493702) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488007) (lf 109962102112296) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7379481342685233922078) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 747682759690207244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 107761266884616) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 8560172033800502018062) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1144024267454660680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130512368188047382) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3211625) (lf 107763951239216) (lf 86321394720907)) (node (lf 61026184060943) (lf 6420241635954756255760) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 9371909858729212428340) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 891803996086911014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 734173611149213724) (lf 1153030368069730352) (lf 936828446616682632)) (node (lf 29140480991253) (lf 7084360458003596869660) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 139653010145376) (lf 134704470319301) (lf 134704470319301)) (node (lf 65428660084791) (lf 1071971070926241872) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 253979) (lf 11543085091) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 1153012773199069192) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 129752305074196) (lf 1006706695)) (node (lf 3154485291) (lf 14362001475) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 9371846803936382615596) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 11812429872) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3309941) (lf 114362497499206) (lf 1171471)) (node (lf 131403519221903) (lf 9297978747454954586128) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906513037) (lf 8265105215404137693238) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324271) (lf 882802294390292528) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1946329093) (lf 10940022812) (lf 1946329093) (lf 1946329093)) (node (lf 16443154581) (lf 105563585773596) (lf 16443154581) (lf 16443154581)) (node (lf 65427317907527) (lf 738675560167014408) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 900818886352986164) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 138549069316126) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 1130511268139532302) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 8560226073697495678984) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 127553416003606) (lf 13355835527)) (node (lf 59926403964941) (lf 17046986878) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 16846323828) (lf 7986798663) (lf 7986798663))) (node (node (lf 711647915559436422) (lf 3383707) (lf 135255768875116) (lf 711647915559436422)) (node (lf 35737416622125) (lf 117657408552976) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449698319) (lf 9371900858127027437632) (lf 7449698319) (lf 7449698319)) (node (lf 16577896691) (lf 140749300785200) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 1008895937332641822) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292311) (lf 123155772080156) (lf 12819292311) (lf 12819292311)) (node (lf 712789) (lf 1130534357481406472) (lf 712789) (lf 712789)) (node (lf 1007723) (lf 6493920521460625080328) (lf 1007723) (lf 1007723))) (node (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 900818886352863272) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 698140415546802196) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 130851279847436) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 17181032462) (lf 1204363)) (node (lf 30239321546759) (lf 1135014321366990912) (lf 30239321546759) (lf 30239321546759)) (node (lf 175926223028284) (lf 1008922871206674472) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130538756333289492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3408225) (lf 127554355527716) (lf 9597722763)) (node (lf 130303739076749) (lf 7822131135164449013776) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028745) (lf 9371810779537410097204) (lf 7047028745) (lf 7047028745)) (node (lf 1621353596925313064) (lf 1130533259848810532) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10035389090457605734408) (lf 963849490866397200) (lf 8560226090190170095654) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 1008892084880736284) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430150867) (lf 9372081006510169096264) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 1130533262130511942) (lf 16980549861) (lf 16980549861))) (node (node (lf 819742003734659206) (lf 548904) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 95668115193886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 882790748511567884) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 129751499767816) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 8707800029585975410702) (lf 4630814725)) (node (lf 22542605918217) (lf 963886881576763476) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130533258909286422) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3457387) (lf 129754184122416) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 9371720687753653223440) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 1044926383417786406) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 936845489248239752) (lf 878297595318222876) (lf 1153055656837546032) (lf 936845489248239752)) (node (lf 11363464594523139899412) (lf 8264952078723155656732) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134704470204565) (lf 138004682096667) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390102) (lf 1130533264412213352) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 7896107270340352737310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 698139315632504846) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 8560081958509419560968) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3473729) (lf 17181081620) (lf 1543626759)) (node (lf 11745468587) (lf 1135024766928781398) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 16845930564) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497675) (lf 3252619) (lf 135253218738246) (lf 2080497675)) (node (lf 105015105872015) (lf 105562780467216) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611341) (lf 9371954895824997842998) (lf 15906611341) (lf 15906611341)) (node (lf 140203773485231) (lf 936845489918836784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 1144021518205829148) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258023) (lf 109961632350236) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 792718755695558664) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 140754334695542) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399822) (lf 963869287243235380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 864785690750451752) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1130517865209397262) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1153052355618258952) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 17181098006) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 1144052856904466556) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 7896161322331974303790) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 16846340214) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3506559) (lf 135256305746036) (lf 783713206178758790)) (node (lf 35737416622097) (lf 9372080975723843518480) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879407022094) (lf 123158187999296) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880243) (lf 936856485035114564) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248516) (lf 13087522846) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418967) (lf 864777994169024542) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510256201) (lf 1130538755527983112) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 1153002877594271752) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 900819985864507432) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 8560036924712169029644) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548871) (lf 3408159) (lf 7305586271203111387150) (lf 548871)) (node (lf 88255274414894044026257412) (lf 900825483422752832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 954868679756480552) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 1130500273425743892) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 4899282953) (lf 3342675) (lf 7231916392896497319958) (lf 4899282953)) (node (lf 97318390292645) (lf 7084252365015470014480) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528713) (lf 123156980039726) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 747687708499165220) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 89619861667856) (lf 8560081973902582349860) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 7084261378811794538524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510223377) (lf 116561655005256) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300533) (lf 1130533261996294212) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 5838725143) (lf 5838725143)) (node (lf 1581239) (lf 6420241643651337650206) (lf 1581239) (lf 1581239)) (node (lf 778333) (lf 698139315498287116) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 7231799291609604079624) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 1153011674090078222) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 963880282359513160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 1135024762163740712) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3162467) (lf 96768163708966) (lf 1155085)) (node (lf 8707709974640019669132) (lf 783705503087001616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 9298059832039456702516) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 1130538757407031332) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 9664225296) (lf 7305793455477668479024) (lf 114908697059465)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 1107994370387132486) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551422750854) (lf 783720897659125804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 7084369466302363254814) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 8560027915313891016712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 9002686729286012026900) (lf 10000375941)) (node (lf 26940786647049) (lf 1135023665269669972) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 7822284272944942678060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 1107970730551590934) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537279629) (lf 3162479) (lf 108864805060676) (lf 10537279629)) (node (lf 97318524510375) (lf 95667175669776) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415693) (lf 9371810780636921724982) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 1130534359494672422) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 9076734941847163109446) (lf 14161191059)) (node (lf 12148170901) (lf 7896026204447548293148) (lf 12148170901) (lf 12148170901)) (node (lf 9003002017000365523092) (lf 1130481580922486792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 1130538761970434152) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606860) (lf 1008913530592428078) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 116558836432926) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 9076897043945958047764) (lf 4765048839)) (node (lf 15771984011) (lf 15033720928) (lf 15771984011) (lf 15771984011)) (node (lf 127007083520135) (lf 9372080991117006307372) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 15570526312) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3375485) (lf 135253889826896) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 8265042144118633463824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970471896088716) (lf 7896107289032050409536) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139654017663150) (lf 1130533260654116912) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117108525670547) (lf 819744752982736926) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 116558702215196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951430) (lf 1130512367248523272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105589) (lf 9076428662987640897544) (lf 2105589) (lf 2105589))) (node (node (lf 999886538786652302) (lf 12080144436) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091037) (lf 810743593928343592) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 1071941932995690510) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 91268994875406) (lf 1204357)) (node (lf 810742502000967812) (lf 963875879145463872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 954873077803057192) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1130512368053829652) (lf 843877) (lf 843877))) (node (node (lf 79174032212100) (lf 3359067) (lf 8560181045397803286550) (lf 79174032212100)) (node (lf 103915728511141) (lf 9371648630159615164432) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 810737552788455440) (lf 1153049058962374692) (lf 44531361882121)) (node (lf 106114751783057) (lf 8264852999531353325596) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027399313) (lf 9298122893429356281928) (lf 14027399313) (lf 14027399313)) (node (lf 13724936101522781667380) (lf 1130538759554515012) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615985488019) (lf 107214061027368) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 94568603549726) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 16845471756) (lf 1007711) (lf 1007711)) (node (lf 9445872513900345131196) (lf 90169080578056) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 8560081961807954444302) (lf 2483101701)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559281) (lf 16912449576) (lf 17248559281) (lf 17248559281)) (node (lf 1892515) (lf 882790749182656534) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3309923) (lf 130853024677926) (lf 24740957921293)) (node (lf 26941189349391) (lf 954842291477217296) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 9371900851529957670964) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1130500274633703462) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559501) (lf 1135014318145765392) (lf 7674737344151785357360) (lf 114910844559501)) (node (lf 16308953267) (lf 95667980976156) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 138552827412566) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 1044949473161969744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 172041) (lf 900814488306475052) (lf 172041) (lf 172041)) (node (lf 2056383) (lf 100066161770526) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 7674593206973476683784) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 107762072190996) (lf 13221666949)) (node (lf 10920688686960707141640) (lf 1008923977362178134) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15369576645) (lf 7896107278036934131756) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 11141341222) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 3195253) (lf 134153572876356) (lf 11610988677)) (node (lf 97318524477583) (lf 98965710602256) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513093) (lf 9371846809433940754486) (lf 15906513093) (lf 15906513093)) (node (lf 1135037413930598572) (lf 1130538757541249062) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 963856087936163868) (lf 8781713142954398154832) (lf 1220629)) (node (lf 16443220149) (lf 7379562406379015110684) (lf 16443220149) (lf 16443220149)) (node (lf 5839052823) (lf 1130485978969063432) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 1099009161364930670) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651873428) (lf 1144009973803499566) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 9371909846634584522782) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 792718756098211854) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 7674737322161552801800) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 107762206408726) (lf 13355786375)) (node (lf 59926672416811) (lf 16912769148) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035937878814244998) (lf 100067235512366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 16846274670) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 3506557) (lf 135255500439656) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 116557896908816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 7896161332227578953792) (lf 7449747527) (lf 7449747527)) (node (lf 7852679251) (lf 1130537658700693552) (lf 7852679251) (lf 7852679251))) (node (node (lf 117110136348821) (lf 954852741804097566) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388647) (lf 117658213859356) (lf 12282388647) (lf 12282388647)) (node (lf 1108007568553853078) (lf 1130531058946473992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 6493893499862860808200) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 1144013269854871604) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 963865983540641832) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1107970730014720014) (lf 17114603743) (lf 17114603743)) (node (lf 3522833) (lf 108861046964236) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 127552879132686) (lf 1204359)) (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1135017065582231592) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 1071941933398343700) (lf 843811) (lf 843811))) (node (node (lf 109960827576454) (lf 3539291) (lf 96768029491236) (lf 109960827576454)) (node (lf 130304812916909) (lf 6641539514444890226704) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047094345) (lf 8265006135112823734324) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 1044925283906158628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389073414974177288) (lf 954852740864573456) (lf 8560081975002093977638) (lf 10035389073414974177288)) (node (lf 97318457409680) (lf 810733698323644444) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 9371954905720602493000) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 1044943975603830854) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532423) (lf 109955995164712) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 7822203200455068467230) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130494775330652172) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 108860778528776) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 7674737325460087685134) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1144024264971190339) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 9297942734051098345516) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 936833944711200790) (lf 1990851) (lf 1990851))) (node (node (lf 9731940491) (lf 3228009) (lf 108863462883376) (lf 9731940491)) (node (lf 25841409253391) (lf 7084324422609508073488) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 89620666974236) (lf 8560226095687728234544) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 7379508363183486566428) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 139654889193596) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975162455) (lf 1130534362313244752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1286299) (lf 11544059948) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1107970729880502284) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 7231916385199915925512) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 130851816718356) (lf 1543577607)) (node (lf 3020251147) (lf 14362894422) (lf 3020251147) (lf 3020251147)) (node (lf 15369674949) (lf 116559775957036) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 11812167728) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3342709) (lf 127556637229126) (lf 25840603766799)) (node (lf 96218744414351) (lf 9371765723749927010320) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611397) (lf 117659958689846) (lf 15906611397) (lf 15906611397)) (node (lf 8523735143) (lf 1130511270421233712) (lf 8523735143) (lf 8523735143))) (node (node (lf 3557007381) (lf 10469531676) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130493675550572552) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 1130538762775740532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551816850382935736334) (lf 954862082686615587) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 891797947900542990) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1153035862943596552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 129752439291926) (lf 11208417415)) (node (lf 26941055082509) (lf 17046683715) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 9371810776238875213870) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 16509747227) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 3408255) (lf 17181802604) (lf 783705509597364358)) (node (lf 26941189365777) (lf 123154966773776) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449665551) (lf 8265105220901695832128) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 140754334122032) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087519248530) (lf 1008913529518686238) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282290327) (lf 138548935098396) (lf 12282290327) (lf 12282290327)) (node (lf 6510272585) (lf 1098963530357309448) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 7305577260705321746440) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 963870381587324982) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 954862082686615592) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1130485979774369812) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 135249326424076) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 6125057700878335901710) (lf 1335435)) (node (lf 30239724199943) (lf 1144019866924638272) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702576) (lf 14227767336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 10403102742) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3473761) (lf 129753378816036) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 86871082516496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 7822320306140008218676) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1071946881670430756) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 8707800042780114944038) (lf 79724190736521)) (node (lf 1466419) (lf 10469310492) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 117661971955796) (lf 16309199059) (lf 16309199059)) (node (lf 16980549845) (lf 1071965573368102982) (lf 16980549845) (lf 16980549845))) (node (node (lf 963857191810515078) (lf 1597480) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 9297942726354516951070) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1130511268005314572) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 130851011411976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 1153051256509267982) (lf 9463472261)) (node (lf 57727112241189) (lf 14227767331) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1071941933532561430) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3195245) (lf 130853695766576) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 7084333429808762830864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 876619) (lf 9372080995515052818484) (lf 876619) (lf 876619)) (node (lf 1639370194860933164) (lf 1130531060959739942) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1204243) (lf 819744752848519196) (lf 7674737355146901635140) (lf 1204243)) (node (lf 11363716799950764785700) (lf 98966515908636) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098999269653364932) (lf 138005219033115) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286173) (lf 900815593925050414) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8265042151815214858270) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 9002803816279254106120) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 1153011674492731412) (lf 2617368583)) (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 9371909854331165917228) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 13288824902) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497671) (lf 3277175) (lf 17181491270) (lf 2080497671)) (node (lf 131404458746023) (lf 9298023783451228373008) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472298791108) (lf 138550679928886) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140203773452463) (lf 1130517867491098672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465157) (lf 89620801191966) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633258007) (lf 9298059818845317169180) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 1130500272620437512) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001705) (lf 5534653800828964536328) (lf 17249001705) (lf 17249001705))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 900814488306286632) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 1153055654153191432) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3490127) (lf 6125057705276382412822) (lf 1122313)) (node (lf 59926403915789) (lf 5829873768000938803216) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416071) (lf 116559910174766) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 2097179) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 3539327) (lf 17181868148) (lf 1187857)) (node (lf 35737416605737) (lf 711654505716105244) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920488879004368910) (lf 138551351017536) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16309182643) (lf 1130517868833275972) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1134993975838007326) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 900806791724859422) (lf 135801968320663) (lf 135801968320663)) (node (lf 794709) (lf 140747891343368) (lf 794709) (lf 794709)) (node (lf 2072701) (lf 82472499068936) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135007169977540662) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 954863182198259752) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 1130493676355878932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473693) (lf 8781587004781436207116) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 8781325797102559870990) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 954868685058244672) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 963875879145439272) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 882790749048438804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 7305703369191469744150) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 7822122127965194256400) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130494776941264932) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 107212047712272) (lf 9076590807967389319204) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 7379409283991684235292) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 9298113886230101524552) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 1071964473856475204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 94568939094056) (lf 5838921751) (lf 5838921751)) (node (lf 1581237) (lf 7084324430306089467934) (lf 1581237) (lf 1581237)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 7674521149379438624776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3375405) (lf 6494001589552452780046) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 963880277192015939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 1144031961552699432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1130494776001740822) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3195235) (lf 108862791794726) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 810727101253877776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 140748495478820) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114910844559503) (lf 13087408144) (lf 8560172052492199690288) (lf 114910844559503)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1130538759688732742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675913) (lf 810742501865848876) (lf 1543675913) (lf 1543675913)) (node (lf 1564851) (lf 7379517371482252951582) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 9076536749378697986056) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 90169885884436) (lf 11074117765)) (node (lf 57727649128485) (lf 1144030864524427348) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611021453) (lf 3285391) (lf 114362363281476) (lf 11611021453)) (node (lf 97318524510351) (lf 7084360451406527102992) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906463941) (lf 7896107283534492270646) (lf 15906463941) (lf 15906463941)) (node (lf 139104127590573) (lf 1098969578946330662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 954848888547205148) (lf 1153035867104346182) (lf 12013723795)) (node (lf 16443154611) (lf 8264961085922410414108) (lf 16443154611) (lf 16443154611)) (node (lf 1098999269653250196) (lf 698139315229851656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783959) (lf 140754334580840) (lf 17114783959) (lf 17114783959))) (node (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 9371900839435329765406) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130493675953225742) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 8560172030501967134728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 90170020102166) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 15033172035) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 98967723868206) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 16846225512) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365063) (lf 3391869) (lf 17181573200) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 109960827043856) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298741900) (lf 8265042170506912530496) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139654017630382) (lf 1071953478740197424) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117110136283283) (lf 819741998096760862) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 9298113862040845713436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917328870719638) (lf 936833943771676680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007273) (lf 78074452492296) (lf 2007273) (lf 2007273))) (node (node (lf 999903581552459926) (lf 1135006073083625524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 864786790262095912) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 778271) (lf 1130534357884059662) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 6493929530858903093260) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 96766553096206) (lf 1335429)) (node (lf 1026919682631049378) (lf 963877535526600768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 963880277192015912) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 936833944576983060) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3391835) (lf 9076734915458884042774) (lf 900799099506311300)) (node (lf 97318390243469) (lf 711647908646338576) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 100067638165556) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1130511269615927332) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 819744752043212816) (lf 1153052357497307172) (lf 44533509398541)) (node (lf 106114751766673) (lf 86871887822876) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 9371909869724328706120) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 140754334285892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 98966985670696) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 9297933719155262193694) (lf 499755) (lf 499755)) (node (lf 778267) (lf 738675560435449868) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 91268592222216) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 7305793436785970806798) (lf 4630585349)) (node (lf 819750800901554310) (lf 1135017065582231619) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231151792) (lf 17046683688) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 1130511268676403222) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 135251071254566) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 963849490866176016) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 8265105214304626065460) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 882796796832153638) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 1144003925214478352) (lf 8560181059691454447664) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 9297942725255005323292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 139652339056726) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 1130531063778312272) (lf 2023543) (lf 2023543))) (node (node (lf 153933104447496) (lf 954857684640227372) (lf 153933104447496) (lf 153933104447496)) (node (lf 1466539) (lf 9371765731446508404766) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 8560036922513145774088) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 114359142055956) (lf 13221798021)) (node (lf 10920940892388331913224) (lf 14362001443) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13490495621) (lf 109962706092076) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 16845684774) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611119757) (lf 3228021) (lf 135253084520516) (lf 11611119757)) (node (lf 131403519221927) (lf 9371756716550672252944) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027366541) (lf 116560447045686) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 140748629696550) (lf 1957999) (lf 1957999))) (node (node (lf 1946329107) (lf 963877533110681628) (lf 1153052362329145452) (lf 1946329107)) (node (lf 12148056213) (lf 7822284264148849655836) (lf 12148056213) (lf 12148056213)) (node (lf 7986667543) (lf 10402988040) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421719) (lf 1130537662861443182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990895282651873420) (lf 864790095440904244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 2072797) (lf 1130500273023090702) (lf 2072797) (lf 2072797)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 108861718052886) (lf 10134610055)) (node (lf 24741897609229) (lf 16912449603) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 9371765740242601426990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 16375832692) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 3539325) (lf 17181769832) (lf 96217938911367)) (node (lf 1450033) (lf 9298113855443775946768) (lf 1450033) (lf 1450033)) (node (lf 5436399631) (lf 8265096213702441074752) (lf 5436399631) (lf 5436399631)) (node (lf 7852679219) (lf 1107982275759226928) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 963859941058854942) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388631) (lf 9298122869240100470812) (lf 12282388631) (lf 12282388631)) (node (lf 9076798001593970114710) (lf 1130533257969762312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8559928836122088685576) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 900819985864613942) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 1008901980485435432) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1130538755930636302) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 114358605185036) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 130851414065166) (lf 1335431)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1144024264971190312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 1130534358286712852) (lf 942187) (lf 942187))) (node (node (lf 109960827576452) (lf 3318163) (lf 108862657576996) (lf 109960827576452)) (node (lf 103915460010125) (lf 7084261372214724771856) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416009) (lf 105565196386356) (lf 5436416009) (lf 5436416009)) (node (lf 13282128667113555558440) (lf 1130531060825522212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750796) (lf 954842291477438480) (lf 1153018272770555942) (lf 10035389090457605750796)) (node (lf 864788446912544912) (lf 954848888546983964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 1130531063107223622) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 117658683621416) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 7895990176750040891422) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 792718755963994124) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 114358336749576) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 9076689875064563744782) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3309929) (lf 114361021104176) (lf 95118293049483)) (node (lf 61026049810471) (lf 7379472327789397770256) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747592) (lf 9298167918430513791028) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 936839992360697894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 936845489248256140) (lf 774708756574732316) (lf 1153035865627951152) (lf 936845489248256140)) (node (lf 64324987412501) (lf 7822230220953321111580) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 137997836312584) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 1130537660848177232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 13087637548) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 105563719991326) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 7305703361494888349704) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 134150351650836) (lf 2617319431)) (node (lf 7181017131) (lf 1135024764781297750) (lf 7181017131) (lf 7181017131)) (node (lf 14295801989) (lf 9298113870836938735660) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 16845766704) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080514063) (lf 3162487) (lf 129755660517446) (lf 2080514063)) (node (lf 131403384971431) (lf 7379562399781945344016) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832672909) (lf 9371909859828724056118) (lf 14832672909) (lf 14832672909)) (node (lf 8523735087) (lf 891809493645049904) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704491029) (lf 13087506460) (lf 5704491029) (lf 5704491029)) (node (lf 9002857884217955877012) (lf 9371810766343270563868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 747682759421771784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001717) (lf 140754334679156) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960965571011592206) (lf 954862087988478004) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 9372080983420424912926) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 9076842994153359736840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 130851950936086) (lf 13355901063)) (node (lf 59926672416805) (lf 1144052854756982908) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528773) (lf 7896107279136445759534) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 16510050422) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908618) (lf 3441023) (lf 135255903092846) (lf 783713206245908618)) (node (lf 35737416622121) (lf 138548129792016) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322848423588385046542) (lf 117660629778496) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662515) (lf 891820488761327684) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 10940039198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577388711) (lf 139648446742556) (lf 16577388711) (lf 16577388711)) (node (lf 794711) (lf 1130537656016338952) (lf 794711) (lf 794711)) (node (lf 2089211) (lf 7674512142180183867400) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 963869282075574312) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 10403086356) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 17181016076) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597579) (lf 3260711) (lf 6493992582353198022670) (lf 1597579)) (node (lf 56628540203047) (lf 1144021520621748288) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028272) (lf 1144030862041055272) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 16845553686) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3490145) (lf 130852890460196) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9297870661063897497616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 1130534359360454692) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 1008913528579162128) (lf 9076843010646034153510) (lf 97316511015053)) (node (lf 3691421747) (lf 1134992876326158364) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 9298122900026426048596) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 1130534361642156102) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870386419851410) (lf 138549404860456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 9371729702649489375262) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 135249057988616) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 82473304375316) (lf 10000343173)) (node (lf 26940786663433) (lf 14228414548) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3244397) (lf 134152230699056) (lf 95117487743109)) (node (lf 91277957880799342247591950) (lf 7379481334988652527632) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1925323) (lf 7822284278442500816950) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 1062940781927301158) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 11363716799950764785684) (lf 9297969746852769595420) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 990909030104334484) (lf 698134917183275016) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783987) (lf 1130534363923857512) (lf 17114783987) (lf 17114783987))) (node (node (lf 51129237020685) (lf 900827139535339566) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130485979371716622) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 9076590792574226530312) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 9002758786880050085908) (lf 4764852231)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 123156845821996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 16845946950) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 3449251) (lf 127557308317776) (lf 3154370575)) (node (lf 131403384938639) (lf 9371810759746200797200) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280788394124) (lf 139650191573046) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139654017663206) (lf 1044931880975925296) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 9371846795140289593372) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 882790748243132424) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105591) (lf 76974940848136) (lf 2105591) (lf 2105591))) (node (node (lf 105014031999119) (lf 1008913530995081268) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 954857684640038952) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1130531059349127182) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 78074720927756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2751602697) (lf 3539279) (lf 6493992586751244533782) (lf 2751602697)) (node (lf 90671650296583557193433100) (lf 6420169578360718196752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 9371900848231422787630) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 2097307) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 17181884534) (lf 9346855575561)) (node (lf 26941055115281) (lf 6420178592157042720796) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 139650862661696) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 1135014319085289502) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 963857187447570462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696393) (lf 140754333794312) (lf 696393) (lf 696393)) (node (lf 68727329366109) (lf 6051207670890045292552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 747682760227078164) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 1153052355886694412) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p38761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec23452db80e611b296cc7470e92067a96bc5eb0c05475e03c91d6a5ab142c9674c998c361cec45388e311b130fe0d18c99079e30e20d1c3c5077e0f0461f419f834600540cf45378e9214da969c1f5008e0832968c14102e14b3e2e08602a59b006c05c917e9057232441552cb8cd21a5a964c25305814b1e32f8214a58b14d42d852c3813603420f4c3a3073a17bc0f452c18eca182211bc409081a08da95fc141033945d6160877122e94af642988b8840307b4019827d04014aee0a08176a573026c07a5191836e46442d852af82ca4aba95bc7bd0c114936200924c8c1703d412e809b0549182630585950c114ad62f98564a5670d9c958c8f7108f237c42352af8b9a07320e7c1b5039d4ab62f78602a557147437f52a990e2233647188cca54f026c07952a5868a05c2951c79f0dbd4a860fc825d00494a7e00b8638a53b10cc032845e91a3231c468529b87460ed414e529983ee1a1431c52978dca1f6294ac68500d608ca949c08710232044948c8e30fb54a3e45a883b91b620ea946c69525170894944c6e51161220e44b8882a50f238441b5285810e21bc47087d8a5070054940c01b01e549fe24c847f1ac949f612d82e2a4f7010c22c46f98c721de437c85b0a4f30fb420c52778786106a222c431088949d6470886ea4e749cc93a90ab0472426a93ac2470482424a939d095217208f485252718b3a16bc26f526f83da08023c0c76f0f0149b6034808ea4d70b8c37146f58ef21bd2934c4310c7e122c22252678fc6204a37ac6f50b61499631f848f0d2d498e931810f0202404a931cfdf02123fba930c7290f1d497e0a08172a4bb17d420887a6a4b7172422584dea4b31ddc2f887530f49495e0d983f50306076292ac1b307f2037c0ed5253880a1ddc39f87b30f4948ae1f6922aa4a317ec20e924f913e228442e41e7836e079a924c5ed2491493612d830905d1492e3ba85cb0e3a1e4a924c7770f6a491e20287a6a48b06c429781c28f23173c3c852438eea1e3c3c886f302f7195431c417582ea00340bd409783ea010432e83510425025604b80090129490603480948f8f006c00a85f301e51f1600387c70f8911c603b8470a47f1ddc39f87a50b3e1bfa91ec5fb0f3623c444c47f591be1fd2238c43b0ac61a1c238523b881e1ea291cc6530d4148de3208200a46b07dc1ba82348a6f102c3d145338a6614dc2d8523383ee19fc11952318cca1a62917c5c909c548b60268176a4570f1420e522980360672913c8e1116148961348316a44705040d047a98eee1ea2910c43903ea013c012521f8a3616c290dc49f2425234e90d86968fdf238c3f748c591c223123e5c7cb11a548766f38de50b61486e90b88b2a433225c435521791c6204290ac4a3242719f4908481782860eea3e7c04b06aa05da165c7cf102d028e0dd80a2858b0b2c16283ba88d710ec2355211887611b2907c683241b1a2c1725205887648128fcd1c31b991f5e40685fb0fae228a401d1f91005482e36782e8a41313dc3e9880891f322642fd487b91f221ea903c6a90dbd4816345846ca4071a2411a520183ee08da8ffc147033547f60a0819aa3f7142c301515d8b8e45728fcc8f3113147de0b58165004947d62e4853ea3e71a1c8f8c43b08e147be44385faa3db10ec3458470a3a706d48e951eb83ee1a2c11b51e987ae10ba8f3c5c30a16137a8f2c51b0a89478e43387e391b61f8a8f0c3d9085d47460da91d090f323cc43c48bf91b622fa8efcd310d96317a8eec5c309bd476e3ba8790a3b3238c43251d78d1608d28eac7f911351f4e3e9887a905323a4414488791ce226a3e8c7d1110d47060da91c0a3a717448e8c3d7039d473e4358897102947362e784e4a3970f548d3515f8ba2457a8e4c84111be1fea8e0c5d323811e8e3bb87a2a38f1a5c8e2c86511c622ca8e1c1b7037603ca8e0c3e5039d46fe35486cc91d7210446f88eaa37b1a0436f51bb84b60b928dcc6290c5e1b7a8dbc61d0c3e1b7a8dac7ff11d946ce05286b5234d46c603f8f90a35f05bc22b8546a35b0dfc1d782eca357032c0e751a983f207ec1dd51a784b60a8a8d2c81911c2218a8d1cae70602313a8d0c30315cd467e3ba83e30d961e4a8bcc76f22f1467603780f2a3370fac8bd5199a306106a8cbc7d30fd2045a8cac8570ff323a43fc47eba30610623eac7d50fd531461e283c118a1464e07781e8a32305240f3483f91d220fa8c7c43d087e16c28c6c14d0e0215028c5c325230d46261e283c316b9461e12d83db077546160d885bf0385460e4738856a303037c54c517f839e072c1ee8176a2fb0b041cc8366a2f70c7c1b351798b7e1e0a8bbc65b08b11b9e40786e591c2206207cc6e50c4e1b9a07bc0f7002603e2452c41910bf1f5c42f48358fae20d23e1c7c3114a186a8bad1750f3523e646488f8a2eb23e4418c8c9106120b6479882ca2e705040125171836e07a28b7c51b0a81239e47488e6a2db019c079516b90aa45a64798802a2cf23ec405c8a1101523c647988f0a2cb0f6c14f5163883a458647888f310a9457e0da80cf22bb0f840e7515b87da0f0c0d882f3083a02b442e81c50fff1f543ff44218ff223a43f3441f8bb217ea0e6c1b503990e2e210838b083d45660d885b90786070a8abc1b30bba0fbc0ec5155897e13728a9c3eb083d454635983b50b61) (ReplayFast.packedGroup 6 0x46da9adc0b300494d462f79170a63f19e490353058b8e0f740e752f1806a471e31f91c724d14bae3d88608a5cb171c0e5502389de13b481152a58b86181a94ac59f0a814a3616792618d0a08ca922c63b0d2548de345846ea46319f423751af8b7249128d5c075271545fe0da917ea32719ac94651518cd648c2479c77b22a123a6038938491c700f49c148e180ce4de246fc48326a12376029935a91b7015c98248c9823e4bc2463c43925d522ee032931e915f10cc97248ad82864a92455c1ed246d22a63ba9260914317248d741c38362070a0eac1b303a9076e0d981da913f17448d547878ede1e1a102c1ed0409080e0f68202838b06c40e241c183620702221c43108851126218844883bb06cc0ee41d9836607620ebc1b303ad08a60f78228844307bc110445f8866117a112c1ef0449088e0f78222912f10348c947978ee21e5a3cec7710f391e663b887988f071dbc3c147858ede1e123cdc7710f3521862479294901b2184406480190c220023f6c8610fd9213e450884e90fb228444f4853914221f23e6c8530f991f7e42987de8f93225c3e44875912e21d2353c8c90d4d209646488248fd323243f4484191be2102426c8e910991f0647487c0910b23cc442484391e6210a44ac8c711b9220646d88808fc3238c3f0400791c2001a353c8bb0d4d186e457861a912722b430d48919156186a447c8a90c35164e44a8592911b22442c94885911a164a427c8930b25213644785928a33221428c439b909e0e6a3e0c84d0735001e3e080068f931f2400347cd8f9a001a999c1b526654e3e3418468a71b171c956530980ca4c2298cc48526314b6e21d92da846f07dc11b52c783ea4b1a955c7792555080632382008f231dd43c852558bce4952923c777248d48d603a9234a47319fc91c515d836a45720a5c1b902951bfe3bc86fe84cf07e413347a18eee1e823d2c7770f491e9e3bb87a6846707dc119423183ee08c20e4c1b50391072e0da81ca83a306d40e8421583ea0852109c1f50425083e0fa820e842307d4108422f83ee08ba359c77b0d651e3e3ba878e8f1b1dd43c6478b8eea1e2a237c43b08dd0cbe0fd832e8a4b10fc292420d83ea08320f2c1b703c907ae0db81ea83c706dc0f147938eea1e4a8bcc3d122f10df603a837ca69b1a1c9a6530780ea4c1a163c1f9058d4c960389324a4b3102c92c525d8eee49728f5c07923d5467e2e7919ea71707dc0cf80eb045d4e2628d8564a70f048c9205385824602429c1c12901194e060718024a6df123c9b7537f8e3a1efa113c66b03de4db4113537d8c7e21ac94a42a780d607dc166823285430a841d082a6a6f712849085379824602329bbc06d23e10b762c9839b05ba224a974c48f25d14a5601c92e8a51b0904946522780da462e3419210903319a440c922725952146203918a85bb2284428423580d607dc94a868505ae0b7411a53758d0a1b7a97ac33102ed21be03593109047214c411481983de10cc40c886f044e117c1ac8549034108d611a928b86da0eea918c24103de48c4158928aa51b07bc158928c90d74bd443553738342006c07a53718c7a1a4291dc5f124754dbe01c9265238a4ba291ec5db24794db69448696a6d70234901c00b01e90df60fb837d24054da63e28870a6cf07dc1bb868904614d960fb823504660db416252cd8ba24b32988c1f726214ba6218863f25d14d8e8ca8416a6bb10cc9ae52c580f247b229cc5392589111e21884468d5b07bc11342c78d5a0b1a9b0c2a926254d7e07f8086a3af07dc8eb535d8a9a117a977c1ef25dd475e1ba91d6a6b719ac9825359813a16c29abc07323e14d5631f93538cca1a529a8c63d25954c463449310a5471aa495152bd8fbe4af434a534fa57a1f7a2acc55d0ab14d3621d80770ac611ba9a5c5c90a814d2633e846d887601b423653478cf21a8245ec8e311794d1632485310e1d1f9647087e4a68709e43229328a50f4a1c1825341807e024a99fc5ed0c0d212e479884b07354cf61438132a60b07bc11f9304a677033c0b9462f8c5e1b8a99cc43b0cfa129c236454783ee475a2a1c5430b2e151a99bc7cb0e1d4cd63a6856a88b310e422c53338b9a072a998c61f0dc54cbe2d385a10ac94a1e9438818a65b0de40cf532b86960d141dd53298d461af2993c35302e94c961669232a64718ac3168024a6430aa407a531f88660d84972930925f74bec43a44d789ae13242d845598ab216c2163c2c70512027c133531d8d521b7c98dc73f0c714c6602c9300a62f127c35048a791c6229c30d531583ee08d23e5c7cb10d5235e47088d6a627026c08f80f4a6230ddc11a530f8d521b8a948c7f9100921969488864a61b00bc93d530b83de19d41b08226a61307bc33b8226a60f19fc91a5305855e0892981c2a901f54c0621986730a96117a97fc8b10d294bf620885f503cd4b9e9738822850f0a4c14383baa5f7225c41052f990ea4bd697a8690a5ef168426e52f5912e22da979d27511614bc614981c725854bbe1588224a4f710c4324852b088d15b621d84a124f515ae2b5859f0ad9481603c9204a5db146c2b452eb8de6196c31c52e98a5a111a8bbc43922ed4b761b092dca5cf214c45c8692a5cb19cc2aa845e8fbb225c3ee52dd83de4b72971c2a901f14b86006800903354b7e004819ca5bb19ac030822688d3)) (q (ReplayFast.packedGroup 6 0x5536aa682c0aaa31964107554f8f8221141b1554d901620caaa5c5c129b1552641682c0aa8f03148e9554587ca476aaa1c5ed0f621812aa0c75f0ad554fe38388eaaa7b17ac30348938f6e53b23e4c7c9112554ee1f88798aa730f2c3838782aa6f143c2e18602aa6b50dc2a055278e3a549aa99c5a109c554c632b8458aa5f1fac3c1552d8832460c3c2552b8a8254a62d384e2aa4f0f8c3db85c50f1d4ac61b392b10f311eb62f687ad0c0923ae1e588eb0f0554961b39523908e201aa90c6850461547e03882e8aa330f84a8c551d8bda180aa8dc51f0295445611d9114aa33171ca6355038bce540aa8bc29d2a2b19641095513880a17b43ad87a4a9cb0f5418494e4aa23146c2b3436584320d92a87c50f0c1154362e294d8aa174e94271550980ce03eaa83c13702760a7403394caaa0b031c151550381be0772a80c4050f6610ba9f2c68127c90e6e18f8219073620c415e54ff87b2539aa6bc40d29ad53f61fe879929f7459c0ed54f98d0e11a2a7bc6d70f3553d60aa81c291d723ac19f487b8f3621ec27c54f38d9e31b4069924ca9e3146c29e54ef82da0732a76c71f0f1d53ae42788faa9d31c743c754e7861a5396200842ea9c7171c9d954e18e6e1e62a6fc7bd29a953762e094d529b7167c29e54d98bd61812a6bc0eb26a153562e08604a9a71ed420285c707ae073c096842ea9a303ac17454cfa36e4d1aa66c21705c920d641a887ea98b53140d754cb8082024aa64c65d041d531e06181cea98b1fe43f954c380960832a60c7d309ed52fe329820ea97b171c8e854bb8b8e073aa5cc07708d552de3f48808a96b101c94582eca9671934a2254b18ca652be0208210a62f194498b517380de45caa56c677044952aea22810b252552a60a1832ea80301c4a0054a78c8200b43ed87d9242e1b94455820309ce0f1c12994a0a94b00b408592932901528e2f981e6a94319ac02b84e70d5a0c7c1f982c110620e6aa4fc66b2809527604387dd116e4b2aa4dc5ed0f495266039918a8c9314c4324526180e24982a4bc66b0d2d0a0e4258827050518be314862ea92b00ac2489434a927109c1dd549189321a62a3ac65f28e951ae025946aa5eb193497a548f8be645c2a46c6f7065d522e32f804f28515226025865d06aa084aa43c0870fba22dc9c554858c824b2aa41c55f23e152063209444a8ff021c9e3c7dd278d51f63348487005a51c63209470a8f71ac413348d38c8219944699444a6a719049a952bda57a4d7e014805326bd51e60a0834f02ed51de1a88212a8eb013c22c5473805219940869471a57a021aa37c2cd262551b615c84e68a77013429d52ef8ce24bbaa35c65328d30d3c10954678ce2236aa32c0772425515e33e9456a8bb19c401480ff28b9518e3268444a8c312a435046b3897e1acaa2fc67100ae041ca2ec2b928b7021ca2cd2970449515e25192daa8ab19f43505453a8a24d9430e821304220d0c14282c507760dc41175451851a0d24106544f8d1608caa26c28507750a5e1a48296a89701ac049544988fe1a52a23c067023a026ca015445806609d493754438cba084a947c305251e1a62a20c5950ad150fe1ed91a6a87b01a4049543b8ca60842944c241276e4a2493254398d164deaa1bc59f0c0550d62968446a8671c942a1542d848e123ca164297852e0832a18c66b281550be2a6847d08bd50b6326926f239e111aa15c8d3115550a698a82330426214410854278cbe084aa12cae3030a2a62a11c3a90545508602184ab0121507e32f8210a83b0a3c1085369827e02640189368a83701a4046536988664da49ae541980820832a0bc64111a5505690b88b30d25504e035808ca823010c2568090a81f0f74a06c5d10399502e01d864128131a54a03c8b323b21112a02c6410d2d4bd601d84470406149c97a53938cd64e4a273c66b04860892270c4e10b32139a9e1c6e528064c2400d93c2a80719dc03286e526420892a00c2df0d0a48029c0c14127024afa930c2df24c14d76031935ca7ff1c4c31c53fd8dd649ec39e889510d14fee19692aaa7f3098c31c53f7829600929fac54f0e794fce201842ea7e319e498751e38c8a026401a82790162478c22253ef8ed218229f6c06d01194fae1988388a7d310b418c53e7885a0c6a8bbd17720154f968dc8754a7c70e840e753df8c761a428bbd17727be402a9f0c36f03414f7e036909909e247c4341909ea7bb0d4c29e53db91661a429ecc8850fed4f5e34191f0a7ab050c1bf5393a7264e429e9d1d927a322cc34c53cf88224f362fa9170a797170c26e53c991624b2a9e3c8b70d314f168ec88b324c94f0e1ac81a0a78318f434b53bf806a49a2324c649088d331e9df8bbb0306331a9dfc187030a2e9a9dec18708bd441e2a79106a777303c0c28b7ca77318fc8c953b7855e08929dac39d06fd4ece1eb81cca763100c0f153afa5e61a629d6c32702954eae195814aa75317440e553a78a7e169c26f53a58b42180a9d1c06b251922e644088668d371f3445c46998d36183434c53838bde07928bbd383213114ee29d9176a74301b4235539f8cfe1a829cec5f503d54e6e26080a2a7333a4474985b0a35b101c8d653978f9220829cac64f0d414e4e944938aa7230174157866b04494e2e31f869488df1a0c2375385a5f64c229c1c4ef212d4de633c86a10f62) (q (ReplayFast.packedGroup 6 0x35e4333886a82f305e4333866b1af24c446ab4179806a18fc0dc81b50d2e4dbc4598d4723b2485c223927b2966149c6ba8d5306a6012c0bc55fb8d524a62afcc23d1d1157de9ee81a91c054f760dc81b50b3a16ac0b993dd02e157d62b491f0abe7199c34b55f1840e0a72991c1b903764c8a781c73f1e061bfaaf7c4f51b995786af08ed6abd70ed41d581bb036e19e433f82e501f5579e76b84ed1db5578676d84ef1b99575638e85409073394c41c8e689bc30e0c98a48399bc216bc2ce95d51071573604c8101016120e641c8d4eab7f397423c8e64a57b11e496548399072362a790c059037606dc07d82df1b2636a611f88f38cee516a41cc8f31bc2009c0858da91e4220e402c92bd293a377477182a905be3aec11f8677044a516c40d847b242e3bfc100804f1d29527602c863b0496121ca4e52bd80b210cc0858279004e026495e95bf1dfe013c0268e951c2207b41228201101e204c00387e3029e02baadfc10b08f6478a95ec63b0496121c33492bc9073009cae6810b04f23c5412595e1103620e418282a92b7e01347058ee31baa4e4475981a70d0a48041ba8e30abc318ec2d781b90b4a16742d581bb23b2485c100939924423bdcaebc493088957362d7859d0d06484424e84e49e4316bc2ce84e29d3311cc24c94991e2936a62d7859d09c636a41228647288a20543ee88f31bc2009c0dd81b7242a3c84a55935f00b2015c6ea8e991d653c863b38485074609e41da82a31e4207f41d1859d076216ac2488ef7009a0d5c7058541067214bc61d55c5890a125c78855bd888a21940434da99b5209e403e83a3076a0a8cae68f1917c53a6616f80fa9b5323cc33c83a3076a0a8c98a8da9070652fa6d4d30703563882479c59d0b5e37842d285ab11e60ed41d58e9905ca36a4aeb8245049656f427251ed8ad247b2461d5c5118556f60078011076216ac02795bd1d29575e6d483b507563a64172859d0b4a16bc2d588f31bc2003c00883b12bae56fc22095e9048e35acadec67f0ca24c4431c87670dfd36a61da83ab1d320ba41548de1037606dcade95e7004e5784af58d3f008601046cd8da91b1e1914182926f2bdb485c41c55eb84f20c1441c88bd242e4d0c10095e9abd2013c0218d52abd3357c0208e8cabc316bc2ce95d51ae156f61da83ab1d320b941548de1004e57346d495e10c8e49bc409883b060a0ed41d595bd05d1579e07e80f2abcb38b4af1c37525c157866d48d8f1d3a042c1828839117a4d0c746804d1bf6577e0dc81b7034e3884aeec37503353a66ae68e991c91576e6a98f19049608cc33f8e949d33575cae68e991e32091412382330cfe35aa74cce992b9a39ac6d48201102620ecae981bb036e03ec6e055d99dc604c274cd5d72b9a39ac6d48d8f1a7e09141d183b5054606ec0db8e9917b1570e0dd81b72b85575e2ce85af1bc2575602184e4aba70acc0808304ab7f16742d784e49d330acc07d8d809b533a64adf8da89d3309d413c8e98aba3574415982af1d8557462d785a50b3a16ac6e495cf85624872771c1bb036e03ea6f0c3a3076a0a8c2d781b90b3a06ec6f08ee31b2e5734744827d09c6139421c802503ee3aac3168625130e08f4a308edeab9b16bc0dc859d03765732ae4ceaf055e3742ae3c1b9037657226f0cde10b5e06e42ce81bb2b8e09dc13c8d8f2b9b4884272526b876a0eac935545b837606dc07d91c3055203f4a2d55cba52e021aae4c21103ea188c01255c787460ed415181b9037626d44db8024ab830fbc20d53039d7e12b478ccf19047209146ab4f199d0a08fc6a94ebf9d7e091c1208e849d7f3a5411c8eba9bc306e40dd8da91bc200940fa8e9904ea3afa781c7630f493afe1d183b5054626d26f0c3a3076a0a8cae08ebf1b5206ec0db843908763c0c78c80350cee01949818e9904ea193411c926f1bc2203a981c6230421378637293b7044a4c0c6f055c5a4321112ae1c12501e157062d781b90b3a06ec0fb802508721392a15c247285556fe13b8d8eab7b03f48e155bb830a075a454c5cb07be22a2a45c68b00f2522aadcc16d071156de1a8820eab6b195c32a853cab6717cc3a681970ad156c64238858ab5f1decad6c6af0b6156ae0fc81f705c556a62e680a1013616c41d281ceab4f16e4a7a543382de50caad2d1c1008a55c2ad1c18f032a0092abec51b0a7d0d561aa957cab430984174559f887210f426e559d85fe566e03f811aa2eb094c06c9174ab3310242f9819703cd565e25c84b30cfa47c2acac5b92b0945d617a83fb0dae45d2ac9c4090326078aac8c5050bb2563e2dc95852b1b47542fd558b822e1fb63f688a2ab13032c0e855878b4e16842b45585879a02b40e255838b9a1edc38e958187ca1e3aaa2c5d32a8955c62e99570aaff01cc2b7557d8cba0852abdc40f05d71d1c2f887a485cf0bac1d482e6aaf317b43d89577881e1e9aabac0c5238155ce3db8608aae30f940e6556fa2c21e62a66c251299955b606281caaad71a2411855698e0e0cfaab3c523029555962e19542aa271ed41ec85c52a261e3aab1c3d923b555862e387b52ab5557e038822eaabb0ff42f4879aaab717b430255598be2491aaabc659042120d6160883509f1534e0968608a67f171ca69933eaaab0dd403a91fcaaa71beca54533f8f6a4cfa905c0d32415209e42588270501) (ReplayFast.packedGroup 6 0x3b8c0dc81bb115e367c78c823f048a364c7058d8e9e33394c0dc81bb1e32363c91095d909da36b42778f211b013c6602c88390c9e0ed41d181fd005a0a7404387db23b2518c6cd84ed1b5a1aa43668b131b2613bc33b945b1b0122be3ac88af1ca63c6412283a3076a07f414e81b90376261c4c48bdd27a249c278cce530eb205e45518ee3107216bc1da83a30b4a16742d595db053a4e64014864f09da3a7435486cd24e22c4c78c55db8eb2565e2d781b90b3a06ec69f54bf837606e4705d2211c1548c62768f069c1712cc91c48af8052394c3ac817915463b8c2d781b90b3a06ec13a8e0b0fb249d469f88ae9d473c1c70a86492b6e3d32457c5af0b4a16742d5939900b23c6498393111c4222bc7514f1980b23c6474284ef0cee516c6e24b1388720e8c2ce83b10b562c4c94c4e0b9ca61d640bc8aa31dc6382c02c805700aa3acc9838e309c17394c13a80290eb2583c0bc8aa31dc6021c11f92311d663a44983946b1c62069c70552319ca608fc13a81b9037613b4277923124423a1474e95db05be3712918c75924e1385674e946b1c29486e9838e3c9dc716bc0dc859d03763694771827524353b8e6d28d6b1e5a3c54b0785af037216740dd8ee3243734fc74a4ee380b2120401481bb036e0914276808729563cf43ed860d0fc257346ee945b01f60b7c75d4aa382f22a8c7324e998e261e3a737c1f71a852a8e55187590b4a16ac90d91d7262215a4acb92309abf124424b8efa9a87193c1d885ab0d5218e43b387610dfd34fe91084de97d7021c94b92ee97cb3ccc2468f0695471d642d7859d1546137a589c7130dfe1d743c74aa3a436116c3ac81791ca60ed40dc83a3037636946b58f2d1d7600a4085823f00ae2c4c79e8be51dfe488414e8e9504ea2a8c09a8e9929561834a2d4be580ae08fc0858029091a021c3ed87d923b21b94222860d11b60894b088ddc9627015c11f810b005206e40dd82b125de2074410883b0fba0c140438275091a3a549108efe8eb305e473287591ca620e41da83a30c9e52fc14e8b131a7e2f94b118d631ae219bc0dd81b92442357c01a83b5075613d46a18ee305ca4c541ac8beb0ec235e25f5c6a108e6152c9fe87671ae92f966b881bb037248841da83ab0cfe19f433d93231aae0b9402582b11a8e35e46b18d5f0b4a16742d585650a7e14b42a58c7a9627394c73783b50eb20eac1748b130cfe19f4ae89629047e2fc2589d61d1ca639bcb0583b50eb20eac17481bb03720e8ca5f829d244257640fa88390c9e06d42ce85ab2c4608ccae8962b004a081c025853f2c5208fc02b8b1317ca021c5f587d902be1b9470a94671b7558aeae8898d047e58a67618eb32c4b13d46e4562389461a82b0ec1bb03720e8c1da94bf053a488441c864f08e65154a404e6f87460ed4a5f829d0eb20eac7378473247258361728ee2abb300a40178d9a9cdf06ec0dc83a3076a52fc14e92210eb23964aec887123b21d9c9868e6eabb339aca2b8e5d0cde06e40db93270a9206742a68e1ca97f394cb0e960d0eb220e4b0e94bf0c9e0ed41d595d9273e0b92aecc7591ca657647719622a97f1434a5f9624ac4f0bcc55c56259ca6582c1da83ab05d2588e56292332ba158763ac8d71076a0eacb0e82e51dc6350c27a92151ac558763ac88390c9e580c3668627076a0eacb0e5267a4ce02c2b0ed61d2c430ba4119561d8d4252fe28691c29bc319fc6f094beac070e8c2ce87690ece1e3a3acc8390d52580c3ac961cac3f00b40148d8e8eb3193c3668679074616941d5859d0dbe1eac3c787590f4958760bc8e6486ab012c1aa561b802218e2b01c1792c063992942c059250a4c62b0cc6790dbd580e33c8d4f10721aa42d283ab0ec2580c2d5867907460ed414e88390cb207d435483b10ec61bfc31c867910720e8c1da829d0cb2394c0dd81b70d421434079960b124d585e2a58a54a90312442428ef682f320e40bc94812c2e1334239918b0936358c23c8d5eac2f05e4b0b84951acd585e24d8178ac2b585424984991df558566b3848b1abd52060bc849b2c2a394c69f8d711aa619943208247282a5202b0ac179037206ec9109615091e357ab0ac1bb037248842398e530496124c2438ef72c2a48361da83ab037606dc07d920d25b5585678383b507560ba46e882b317e1584e37288dcac230aa4771560f8222042c6d1560d8216362aa3ec05928f9582e082810b1b01582609d91c2ac0f01948c956058d024a8ab01c7a50dbd58061239480a7a3113c01241799ca606e40dd817927a234fc6af92211aa6091ca409217116606ec0dc92211aa6091c34c53d19ca6092c9e88d9b0d32042c014824b116e1f7404381ab00b2015c7168ef723ae3aba9e8ce53049606e40da81bb24424f446c78641005a1a64459921704060cc40d581ad1b123614affc04d25a14f4612595ff2902485c9e855ff821606ec0dc922104964f1c01481b9036e021c0d580571c425774742417982f2394a993c05908bd05e60bc824b278e05e412593d3049600bc31f8861088e49ec29396010216021caff8057036a3b1c9938dfeabff57fcb00c1b51b0a4c9c6d855ff836a06dc085808703560164aff955502ea0d4c72055ff9c16475c6f955fd837206d4025817282f318fc69f803502f2091c1208d531aae57f4430927b1a8e52246ba55fda622)))) (q (q (ReplayFast.packedGroup 6 0x1a47128e291b7a38c412093dc9d7f48c445781b9036e05e401e809326463b8c75f8e1d033a066c1bc93689d7f3afc91a8e211c52091c71b4ee385363b8a9eece371a8613d471e5231a8aa22bc0dc81b71c3a01a40ce819b06f20dd472493dd246151560209630a7bb16942d593691ae215929b4c5a50b56129c2b24f218b4a16743014d718c9e5152457c8af007e37da53fc4ef1b8122be0be85af0b3a4da453f88af11c23c8404988e309be16942d584ad1ae212842b381f7246245da981c1b9037618c431980249e4301b40358a7f26d23c8472492319c9a08f47324f219a86363a457ca7f26d24c0c457806700d601b475f8f2102fa16942d5856727ba58bc11c91769e43350c0368067246122be9818a7f26d205f42d285ab01260234457811d1e423afc253856727ba58bc8bb82392bed3c86991817d076a06e42d283ab0b5606ec0fb931104660094174843b0c6215bc8bb95e1048e1d64790530394fe4da4ae180931ae207dc98155c382fa16942d5806700d601b475f8d430ec215bc8bb923104723adcaec8dc8a4633b6caec8dcc9d7f3afc9185303895a4c0c918cedf2bf23aaa53fd3690cb2025c109963104220d3c14d817900d629fc91895c2aa0f1a0437152318b3a16ac25685412a6129fe14d817900ce01b41d583b500d60b8c41c834f012e06d42ce85ab0a8a58ccb1a8d432a0e57440448a7f158257ac918563582f201acae1563382f2019c03695e0aa0f0ed41d1950701294da69b4812b025e05e4044806b2c661964109834f1bed58ce1d1859d2536570c32786a10ece1da4313878f0d9937de0d48df6a6d3133404a808d08e612bc252805100ce01ac9ee962f2c661964b18821105364da40d48e10a6d307bc33582411b9a365c76b93691c0558ce0d48e11047a37eab18c2912aad58be0d48dfeac5b049c8e154778cba51dab15c2a92c554c5e33e9316ac571b9411249a380524d7c04c80e181c21f6249cc939015a268a373c6e724dd588e095803d012158760dc81bb03ee01e401256158c9a00ec949d29324dd582e2d781b50b3a06ec068804909b91f9603984b68c270b34b0542218476021a0c4c07506ea08ba070c1ef0fca1b94112822101c2184c0c48006a8e308ec24c866b28e158462f481daac1f22e4222560d8c76090c34a560b837606dc03880faa90f5854a438efaac133b6c79992ef1d6d580e0d58e3cabfb16fc1e887849d9f3bcc11f8eceabdb45ac20d55ebabb2571aa27c079289d576e42b8416a8e71264320824928e5576627895c989de3c72ae3c5af0b4a16742d58dd9243a13b46ea4f219bba3c8479655c39ca639941208e4cab7f56fc755824b1d7556fe11f82431dbd565eb0095ed06094a8e95192429a87005c00c86791a854a1e158928725dd52ce341930ea82f1a1473752e98e8e159241cc1791ca6362c080810b1b82019c6a74179907222bc2668178a44300ec3269221296505e60bc9597007e009ca0b8e532b7e362c72c8df72c02205490c92e8ab7f0104724559782f2023445781790a1a024aa5fd5bf1cb1505e73288af02f2394c41c83b507460eac32784af0d42189c33c867f26460b9402095c3053a57443668bf1076a0eac1728c3307460eac17e8c7327a31ee421748af82f216bc2ce88af03ee35c426f52318a4e055cafe8e0ea443473c2225023a82e5802790c4ef1e293c669188ef69dc70104ae34d9b9b4a09d474a4aa39546366a6c7ce611cba23ce2768e6a915f22bc47949bd89425262479c8f3076a565c73081791ca620e41d582e3137a363cae893f11c1600cc13a8e912c02204c40a87e324323b8c9df95c89dc757346ea804326464dea748cddd055e3aea705ce85055e37126c7ce53137a0eac1da82e311e60e8cacb829d02f2363c31689a304ea3a449bd92709b1f05e49388d71837206ec21c8043004926f61d583b505c623ccacb81791ca6367c6c98d811b1e08e415789bc96271eac3c749bd887606e40dd89bd131600924dec5af0b3a010c26f48f39cc222bc47983b5115e16bc58983a32b2e0a7473081791ca6167426f83ab076a0b8c6b881b90376010c99180250c6626f437195d09b5313bc6e249bd937a4c0c4c54d71837206ec23a898900864c8c01286330dc657444d18275204522be1d183b52b2e0a740bc8e530b5e16746c58d7109be3afc0218e4904ea22ba6b8c83902f2193caf59271095a1a8269fc3b507565832589c5af0b3a10e426f4aa384ea3a324c4c4ef1ba123ce2778d80915f06e40dd8987131200923acc6df0ed21e920bcc3b5075606ec0db8759154622bc78888f31e6605e417280fb09ea37620bcce530eb205e45518ee30cfe23cc1da83ab0466582417448f38eb222bc6b38e5302f22a8c77181b9037623cc11f82451d6e382c84c48f39ae220e43548e5302f21d645518ee30cf21b8c4578d671e22016469f83b507562c4c17188f31d6d2c4e41c8e5302f21d645518ee3076a0e8c58994bf05392c4e354864f0d9a2c4c9384d718eb22a8c45795c51acd358e77b805909da13bc7838dd10d5219e437182df1b523aba69fc1b90376587c91095d8915f1d642d781b90b3a06ec4578d631a7e354a6b1c8af1546358c78c84ed1ae13c661d183b503fa0a74729883902f21d645518ee30c9e1aa4b0186cc915f1d6455195c51ca61d64b0781791546) (q (ReplayFast.packedGroup 6 0x47646dd92691cb136ee26c8e689b6b39a430980090092011402380c11b6a47646cd8ef71bba3a34088947c9b6b36d40dc81b70fb621c404381051cba19a422f8549238606746dd81a71b7936d60dd81b700b2015c0298eb31baa0b7c0784beb8c2639a476b80591b6a2fac04387db23b2380e26984d91db649a47694de98c2639a4134829b11563a226dace6917d603f43098e69036a06ec6da84d301a2136476d826905363b4c9348e8910da379616588aa9b6b012476986690c2639a426991c71db5268e4638e69134636d477384d32bcd36d673481111b6a134c7994db59cd23774309802f26aa36c631f94069b2739a42698f109347231c30981b9036e268c6da8d931e3a36c49aa88b70fba021c02880552bba38c26d8cdb11cd1364e3098e6900b2021c3ed87dd23b222dc6f28d9b1b2537963098e6909da4d546eec4d309b23bea6dac1f71cd206e40dd8027005e364c6d884f51b1201c4012843909a613b477d4db189b23bda6c9c4d91e0d362626c8dd0954704848e149a3918e0ed41d582e513463b5c77384f5154637325f5c02f09b23b4a551c1b72bce048407b49a39346231c73580571cd2464c31f84d309b23c6477d49a3918e39a47598ec309a613b475b48c78c2639a40bc883900a2231c4d1807100de36d45518beb1b12364c7598e25005219a404387d91b2f49d49ae4d898c2605e44d180711b6a39a44638aa317d601bc6ee80291b2e367c6c48dad2c0e18f43ad8db09bbb05e403780511072184c04387d90dca139c6d282b1035638a26d2c17900de580a5f5c17900a220e476f8da51d763cf40148bea9b6b231c7348aa3134639a4354817900de01c446380511072184c6da8ddd1b3e3acc7188029010e1f6437284e725ba0aa4a838f249bbb184c41c817900a2231c4d1807100de39a43548db51b1639a435486130052021c3ec86e524ea377471284e70552541c9428e449bbb19a49ae4db59e2a369475d8e37005219dc45d80871e861f64b1595069b1336946c48d931b6a121c45d4da98b4a0eac1d885ab0dfe1e243d24d9b8c7e111246dc67711b535e66d490989547121478a849909263c442668ef69347184c41c807d02622ac2463c83902f201f43098073118e04d455848c782f201e446383ab00e60ed417180510c2639a4a5984cd13463aec7428eab1b262a8c75749a382f201444d18ee71e7a3a746d68f071547124ca5249a3ac3e4a6c0bc8051107235e441087dd010e268c15c8bd91bba2a8c2498d9a9bbb3b7c2498ed29af319c4977822505723732463c3ab02f201cc1da807905c601443098e69118e52cc2668d791dce3b4c7558dcd1dbe365c249945c9af3184c6f48d791bca37746e493b91ba135e66bc87d90fba1b9445b8ded11ba519c79e4ded9d763b0c9aa8eae9bd339a4266849b1b47124477f49a39bba124c6e848c780fa05e403c83ab00e60ed41718839026a231c4d1849b092e3cb24d1c07300ee01e402886131b46369471b8ddd1d763a444d14da38c26014403c807700e603840db8de92ba22a4c55f84631586368c0c28dbc9b4735e427887d92c263b0a070cdd91c6a368c75b8d790052026415780e09bd3005c73486a90cb20064341863900e601dc03c80510c26380c6e48dbd1b0219ac01480870fb21f7437288b725ba1a546f6863d0de637a2701c0790c2635e43ec86e5272239326bcd35f1b15231e0bc807300f201dc00b86131cd23aac6e68edf1b2e38a476d866b00521264a2f935f1dce1f6c3ec87dd0d521a0c8ec86e5116e4efc96e8ed31dde231c9e08eea915f3adc1578dd88c2739a430988af2bc235e432c8d7502f20024109834f2b7e01d4701824b1c22069c71b4e03915e5784adf8d791aea05e432c800904260d3c03a8e03034e38a26bccd791dbe09247444d798496091474a48af8ec222ba6a5c383033d22be6a588af1a9e19fc3b48ece9a97352c6ba8179001250ec3278213003207d41d885ab06a21bfc36186389aeb011c9ee4d4b9a9635d43b48ea69aeb0914434c7691de51d661da83ab26ce547c98846139cd221a46a586130eb2392411d8e4c8eb30eac3b087590d9e184c32783b52c620a440238d47041e0e1c18d831305da049c93847598b4a0eac6ba86a90cf21d626bac6131a96193c76195c31ea208ecb1882911a8e3854013820f1e0e56dc19884911e9a57e475146138c2635d46a581ab243535d69468019282d184e3b085a50cfe16ac0db8613087601e48f8961d2bc615a2309c7691e52184c3b484f51be1352e45787691af9351e027963090d339a445781b9036e38840fe86592c620a4402595b70012009c10783311c5a3904af48d6b1a8e35d431f848f286a21a446881a9268a352c3758d7906f2066a720ce6504863932716ce691c421964148820f066256dcb18804f0096002445795d9262257dc0d58e371c5a37cc7228e410c7e525429686eb266d57e637587caabef351c0d48d4a9c4322bc7108d4eabc322bc6a74e21915e354caec81ab1c4157660dc85a50b5606dc03a837d06ea475c2b281a4ab873b0c11d8e9c9aa7570c6a98d6a8f971f2c9a24e219c6e092471055c3ab863aec11d8e94ab87090c1248e849aa7355c11e8d52a7bb196414d8210a6d3571caec84f51e6548c68e18ee3823a048c0bc4ebf8dbe0bb2457c8af24623afc033806b00da) (ReplayFast.packedGroup 6 0x185402b80531b9118561d5843b0eb258741da82e31ca606ec0dc886d004a07d498180e1088239a426c867d0c261b8c30a486d81c2110473484d908761d64b0e8e530c260ed41d5805100e60b8c4108d750c29208633e930e8c2b35e430a88211df6582401795ca8c2b3a7430a8f06904319bc97788210fba021c278802f1ba119be7428eaf0c2b00b455140e1827e394c3ac861302f220e430a805100323c44b0e807700e6038230ac179002e006441c8e530eb239a4220864f00fa0ed41d586150cde19f4b0e807305c604d455f95d10d521b8469f86388cdf05e40288839027e394c22086131cd2367c6a18029010e1f64372866e8c2b49c40bc8051107204fc72987590882184c734849f1b3e00a404387d90dca1854337c0511e3a4bbc75980712bd504fe220813f005200ac337961f28d63612337ce691b6a04fe734813f09a619bc09f845b1ca61d64309886d26d239a46ba81f7037206ec0db8071254e009407e843911e6016430980870fb6476477d9463213121b602c83b5075606dc172886d01ee03f404387d90dca3622436c45b2b8e57ac4368eb68cdf04fc7298e690882193c30986a90cf219bc36684d304d20a6c4638e6909b2134c33c86a900b2184c37182a91ac60b7c6bc96151313262477d4d79822237a26b1ce6909b2134c02c86131ac6044475b8ddd295a4694a314d6380b2021cb0a87d91d5e1b94a5648c780b2426408880870fb21b9427786e31b8a0aa416f94ad1d0919be22086791cd21aa409f80591ca61d643278613076a0eac33787c5118e03f404387db0fb2476437286e3055252b46c782e32532364c6f084d31ac6518c6bc4d63887239a432786a90cf21f1422d8d629b2710e402c86131cd21d6409f88c701fa09a414d8e592c2a39226b1cd631df5363e16f8e4c918f06d40dd86cb01a11f1600c929e8cdf19e435486350c6e231a09fce6908821d6409f861582f2005c327867900321aa431c83b10b56185437f87170e26084c94d86cc8c2b005c327867900324c7209fc0590c2620e404387d90dca1f6c0bc84331ca611042d785a50b3a16ac6c98d8f00ea368c30686150cde36b490e8e3d295602643e2813f1c29368e02c80870fb249d422f8da30a9a38f26d1c4f50a9a36f26c9c0591072021c3ec92750dca05e4038806f1b26117c6d292ef0a9a38926c9c66f0cee3b0a6c7c45b2c525744a564d899cd64bbc7264d3f8b4a0eac1d885ab1e05268e3098e69036a06ec068826905363a243268869888a473c93747598eb221a42204759801211041da83ab1a7e19fc4d19621001205e43ac89a31b1206dc9534d898242363a4d1c4411a7e19fc0048179002239a432786a913464a6269fcd930eb200240bc800f002239a4220864f1b1200247598ec31a7e58926c9c759001205e402484410c2639a410b80572902364c69f95d11b461f6437292ef044a19dc78e4da3804e021c0828dc09b2700240bc800f0022193c6c4c6a90cf218e44d1c9a30d52003c00888c78746167436f92a31b5121b602b8217020a021c3ec86e525de5724b044759801205e42208e690eb221b402b8047008a012401386131abe231c0d68dfb1c1e0444551c0870fb64764a3149a3819a1b32463c1ad1c0d1d662208759118d23760ad815715011d662d580090cfa004473485a5260e39bc3ac91ec918f00240bc80451bc921b633e84a327291106220849b0882231c73484d91b451bce0fa80470049110673288c71cd21bcc220802f1bb9110646386f31b261bcc43688c70c2639a46c4844100a201cc2698edb11ba3ada220cd890de621b44638e6908822a8c75b805713452a8e1da83ab29662a8c17149a38cd6268a46ecdd9020a572c46e49a38c2639a41da83ab2966516c17144419b1218fc22086f3118e184c4d18dcd1db5268e6f995d11346014c6f68dff820a021a6f6c7d90fba1b9445b84e71bd9268e6e489a300ae464a6f9c07d01a6470c4d180fd0242199475b8057290d37a60828dd89b9b134c7344d89918e21b421d961d008a1bcc73481ad09a6383a4d1c5af0b4a16742d5921d15463cca379c8c70c26268c6c480090092011402386f31b9a37fc31f8699001206dc45988b723b2485c3ee8447010e01546f495e31be537a66f495de9bff06dc70381a72bc937a60ad82029b9b06dc07e8111020e4a9c6e646f39b12002437980fd0222041c8fc46f3918e362402289a30c261bcc04380571bcb06b46ff46f3918e362402380450092003c4d1886d0c261f7445b8de50de6015ca3846f38fba22dc3ed91d90876184c7348eaf1bda37fc35486830c924e2c76386670caa3b2c37986389bcb3a347428dbb8c7e525a6c4c9a310da10ec46386131cd206e40dd961d09b237a46dd8de5010e1f6c3ec91d90dca380c9348e8d1d5e07d446e802500e636226f2c1b90376014402b802503ea3a126ddc8c7134637a4436843b2c3a184c6f28dba9bd339a40da81bb01fa04440688de9239e380a6f2ce6909b2184c3ed87dd23b222dc934949f1d5d36ee0438beb80ae39324d1c8c71b6a39a2436c8c71cd2268c5f5886d1b6b00bc26c8e589b273774734486d8c2639a40da81bb1b6a36ec6c980fd09a603447088269053621b46f290989b2736ec3098e691b26016404387db23b238466cd8ddc9b77184c0888dbb0fb6021c02c8e5c9b77))) (q (ReplayFast.packedGroup 6 0x3bbc1268bcf03fa17d420882a1014a3bcc0894f198dba18e278ac30318513c463bb840f1e222dcc2df8dbd0386348c0a687251d953c4612d83db036a033c8c3834305493c1e17d922a9ba317346e84f0384be1aca77fc85f08353bee8bc814d0e02150a77bc31921853bce06991709ddf03540c181d49dd710341764ee7808e5072771c3dd1c053b7e0c585e303b13b6e2d384dc9daf05b47654ed38b7e5612767c44d0cc13b2e22585429d8f0a84152825b06313b0e1ee81cc9d770914a554eb78cd64a22759c771247937362e68dcc86d711e41b54ac389362b0a757c4af273d3aae335960c91e723cc9064ea7836a56a2751c24729493a7601d942c9d2b19a4a244e9189164bc2746c48b27253a2600592cc9b1f100c6c74ae380f22b8a742c66527bd39be31e95f290db192c4364e6b85f6589a734c5e522e939962f195ba9cbb04048f14e538bd253f2722c3c929e9234e12388d29c831944a30406380c650ba71ec24928f938de02b946c9c6b00e4a1a4e31828e4f823b9c05d276d146621b85188d4f1dcc3534dc58bd237126dac3f71b6936161ef8d849af30f446bc4e2d80e251ba557c06d155d38a601d94629c4b0194a564e218cba56da70ac5bb2a713846248930c8c9300e43244e0f8d06520a705c069257d381e1f094c69c071734a7747ad8b8a1eb214bc047052d37ee1209390919301144644df388064d4244fc1b5113d225e0db8896842b196410a4ded887658726f4c04f283d37962e995809bc301e491b4ddd809e4b1a6ecc3fd22d223c42f48dc503b21cbc0be85689bab17bc3024dd1839a073c04d91f69b9b35d432c82131b9305ac0e84dc587fa1e626dec5bb02ae0f440e14db58bc253826d4c5ed08161e926d2c3c10602105a6d1c5bd2b091e5e39285408b1f166c0e8435b91e21e6c3cb858f06b6212a6cfc1db296e04626c9c5e3030a07626c7c30f085d36262fa84110f49361638f878c9af316fc0e24d638a9640226afc5d1039d350e36587909a7f1d1498d4bed88224e725f5c3eb082d0856023829b0429135626384d50b610dae334863f259600bc45988b123b249d42238573264d0da61b5839306d12f962f3920903ad2b8e34591f10be608dc0f344e780ae139a561c63f10d64c32557c4a52c452a8e32c8299042129fe8ec921725e926362569348931301a4911490b921626241258243204d2626816823f2051242e7b58f6d04823dba484cf6b04723da2483d01f204e08ec7b646f3837206ec37948f380e658b2463c6a9115f1a0c36f486d8672080a410c44b09711d66335805d0cdf4db411245af80de0692220c06f01f503860708d4f088216bc0338ee28b5f39a42d7866f00d601a40368759099a18523acc5a50b56159c1d583b505c6184c3ac8f11115e38d42a68bec8eb339a423e84951baa3c546a184f11e3919be239898d02f24c8c26984d9242219bc78884891ded19be23b847d1df5185672c84771cb916be22086131cd216bc0bc84d3131a06e40dd8615004a10ec4364615875607dcad5898b1c9a37041578e528b5f0ed42d283ab0b5606dc036808900d601a4171856717d24eec30a4441931a184c73481b9036a06ec2d78473088205e426980d11312136413488c70eb207dc01292310cde241a3acc44102f206dc953844102f2263473489890b5e11cc26c88c7037606d4068826909a6184c1da81b907560b8c33787591c16242448580248eb3184c2d784731cd22634220817909a6262426c81bb036a034413488c70cde06e4479843b12460092337c82110d21d62220c5af08e626343098e690b4a16ac036806b00ce01a42b3866f107211044c484d911e645da337c3ab076a0b8c0db8aa5151e2abc0c28615954638a22d7ce69076a16941d585ab0b5e05e441c806d00d6019c03482e30ace18543378ac31dbe3b5c7148a7f0a9a2b8a561c5af02f220e41d5806b076a019c171866f0c2a01b42d285ab00d2159c73481b71d2229fca128aa39c4a0abc6de4a7fa97e133424a88ae8cdf01b42d285ab00d2159c55f8579158518562d781790c2639a46a1861500da19ba30ac17900ce0eac03583b505c6574430a45af931a39a42d285ab09a6262426c8a7f264601b4035806700d2159c8bb88f3297e19e42d748f3837606d406882690c2621a44794a7f931a29fc04748698c9a21a253fc98d1cd206ec0da80d10d86134c036806b00ce49ac2d749a3a3022afa4c6c009007a05e24c4c1b503760a6c06848f393123bda434c03b10d1231e7448ed30076268a457c8af1db521b67308a7f1cb9185641c8aa48b5f18542d785a50b3a16ac7998f1d09de487230ac3b507560b9430a48219df604246e84759a13204246e2466f9dae3b9c03395ee827f06e40dd898b131a0092070ce6901c204fca4084cd2b8918560db80f72bd6571c27a8f108883134c41c413f8882038409f817900ee19f423985a50b561d842b48468827f038473484d9088204fca2b8d5e827f39a421d87592c3a11041da83ab05c620840708e6909b237345f28e61091a13c46e840e19ca61d647348441076a0eac070813f08765874251945705c652ccae88c7881c3038409fc13f1cb9038607087590c2639a421d961d09b221b430a91c301fa2fac72c843b2c3a06ec0dc802503ea19bc01780870fb64764a2d860d0889185621d87592c3a) (q (ReplayFast.packedGroup 6 0x45a88ac5bd2c393c5678a8cfa849b0934882c71f233d44068809105222a3eea880d613048609248805629814a03f403e80952bba01b408d84ff096121ee2f2887aac4b0fd46cf5621917e22d2b0fc5bd078658760ab81c2ac2b1dd46c4925d0bea1a04a7755ef87b60d0caf756139f4608f47d555b787b6081cadb560d8d0a1b82b04c5f3032a07aab03c2f91909580e1e891848e2f14843a0871726893e2e39b81871f1552061fe85e929025572126c24d2bf30e1c67d55a987fa56a27a6c0691e99571605295c4abef23bc3c355ef85160eeaaf5c2391f1957a60c39078abcf079c0379170abcb0234aee803f0391578e2cf81e6abc3429480782b92179577e95c81e2abbb00f40464d639ac640127d9c069033537c617c8c288d371a6c7d9458f87b640a4147834f0b1d36e66f88d7d01fe36e2aecc5250b61574640588fb1b89572e2f183fd1b6a062ca4054c587a253148c255c990861fda305d30f0c15571e0f1936b80ce4daaae2c7ff1af1570e03481a0ab77211c1b455b7807a0a72ad4c25b05c646ec06986cf23625842ac2d5212ad61e8aa9cc06b26294e462398696a363459caae424d882a09346984ef78e923622126d3910f2a1efc77b824d07060fc41e2841b10aa45a466c8b47179e3a0c20681b507b646c29c8cef7049a06d41ed8d330eee103c8d8d187068a512277bd1b127223bdaa95cc29190a336488bc07f04323f047779116a3634e4407e83312622025418c91b118514c9e2069186a58f02547c8526b83060d9a8f5c3f11f513c962e68f249f53107442a8c1191e252fa5a3c5e924ad2c6eab591eb045e01d42b5482580fe0204608469b9f5208f47ec42d18a060462126cf150499093e1f5841a849b03f4a9c87950f7e39fc74190c3049a214418c424daa721e543df8e7f2a5634c4861838b10b6209442b88e70ff22154478916901fa0f1499390fd163601fc7d09585258e09345a38b0d0bd249aa126c6b5218603f403f8fa1012a11cc12d8e8307b635e48c2814f014a00c405382a503fa081c814824d049e023416881ef00a243e47428a670d35561604a84731d0609a4198840d230e40a41a290a320b6192c01b8205102a486432490d10086506c47081e2aa5754e477bc79501fa1efc77b52a3829a4a8aa7ec14d29f930062e4952a96372c6c60091851b7a36d40a68c1b184256062e4916eaa9b0aec1cc8362aa7334c419880fd2622344428980950102140c7cb517d8bea49746c481e722e21b3c397817d01a645f2a99c3c50f05547e04a8fa0a437471c90d54fd814a0702a7bc6810ea953d606b8590a9df463c92154e18d123ca2a63c3a9054952fe2f294f6a95b012429f54ab9dfe23f2a52c5470ad5527e20e949590aa521e8b48f32a9070fbc7995481a2ce0762a3ec5970b4e1392a38c7f90602576aa37c1fb263951b61f89198a41755749059610a8cf39fc7418850a8c746d46bc54618b2a54caa2fc77b04be0eea8f6c5e923d90d6e1ad82bca8bb105c3eac7d50231516e0338090a89b317c7698b72a893033c0e451978a0634422c8d1971011155e2f3818b09ef13dc22e85910aad13de281845d09ed50ee8b581d8a7834f0420b54358b7e1e12a17c3f903b550b64738784a84b06e41939186a83f16fc1e8941703854db6077936ca83b05a4ac45417a36a45e2a03c6eb0f954fe68b8809b23494f868b8809f23494f760b1816900494f362f39256a78345ac0ea53bba2d6076a9dcd5a303cd4ede26091a492a3254469f539fa4564e7642a9393a2d249529c8c2fb19094cc630e9330a677011499d538b8d923b3a9bbc3af07420ed4938537381e60bb29b6c0ed00494da625b84cd09694d7e0f3919103414d1619486fe8f971f2c324533794d2299431c53278e021c943c191790b762d8a91dc74724754c761938024a6370f6c8c391a9065218e2988ccb51dae34ca76dc5c908963b6c29e52f5a4aa0fe4aa652f1879e16fc76991b50f094b3605281d0a58f0f145d5841b10aa215c8b488e70f0a16142df926b168d4a8e38083569c0717441ee8e03113e073444b8e89253f058c01247d58faa217294dc2e5246e0ba2944d0df213208f4854500ba01a402c11e9014a50b012425c5271a3524fe41dd526ba4ae2c325d5c3ef07d62eaa91ec047287548de0389314a46346541c5521daa460da290dd00b202a092411e8f671dde4032906c10d1fd51f163e28639003e03d28fcc329077547b606a81daa3c70eec8d4825f0c71473e07b900f238f036406b8b98a38757b492b51a583ce45c48c0c06f01e945d68b58416a0530f6c1a1944c9edf17d42088d8903ce45c43a3806f26e53db600d81a09daf3b5c67d4f6b8ba2439c7b4c4d3039d3d460868fa09e9b019c5f64f4389724ddc2584eef80d608ba76bceef0d6a0f1478a838b10ae239c3c087850e0216fc2dd8b731dae348a79ec31b21853cce06b85e703b53cb61808c5e9e3b3624a83925c9e230d0c1dd4eef87063c4478e8f150716215441691690636317c6148cd9190a0fac12982191dde430c15e8bcf0ebe1b3c794c5f508221ea2792c16d03a13c7678a838b10ae216c3f487f918be3b4c5b983dd0ba2073c2078c2900fe029408980d301ae4f345e74f119e2a0e0c1e2838b10ae1fe478883191e2a0e2c42d88250fd221548b48c2919b2321403f83eb0432) (ReplayFast.packedGroup 6 0x5a3aa26d44d1a615c86b9095f6ae4707fc8515721ae465c8467d572783fe317ab90cc2918be09340ff96492e415c96a6495510f195c8e614824d16e6317c05681ff2e433fdc96990a2ac8f591c0ec571f83fe4252b8ec3d929d15c6e1df833eae2f1c04b8b5719878a1e12b8bc72f0ed55c5615583628df31a1c37c53b78b424eda935c807108e49aa66dc3f507fa336ab89c253078e1f029f9c3d727e549ae18f926a8f0f0f2c3c35711829a0cfab87d5712b4a05dab86c8e70f020a0641487c1066a0a02b85c38519b148c69188e44ae13211c1b157079a8634c259dc3bf07862cea74cc3e31d3156ae00e80172b5554965d5824d196a2f3c6958cd91e660c7c0c59524ae0b0f8c1dd56f78b921394b7b84e2ad531c84b54570381aa3702b80c01d002e03c2b7fd48d2dfb006c00a80f4adf71d1c97656f98e921ea2b7bc44b0a255bd635a82a0a3934724722565387920554b298e44ade71d4c97656ef87de5bba37ec6fd0a460cbab78c3fd29295aeeb5d8854addf525420d568b87fa5a2ab76c31f06795bae20391baacf70fc4b3d4cb7967635e465b56e98a26439ab3cc40d0c5a18cc36f9678adcf16fcb6d56e58eca467ab71cfa120b6069c83d56e18c5a18cc36f56df8c6a008c197520ba2d223c490556dd8e0e16ec0ad88eaadaf0f24b6b8d30ad3b0554b4e56738bc259cab5ec71d233d46168c29179029a5af26a1c3e31a852d8e0ad8b62a36b5a848da8e14adb758747224c1198221fdaa74c5cb29d15b6669986d7190905760c3815cadaf05548c2569d879216fcb4e9184adab0f5421756b3ad6621529cbc433272d5b4eb648d3e89ab135429e56c98b9e5b22b68c3a12d255b3e06b8bb4ad9b497416993cead971ad4ab156c98d8a1c6c3c553ff8b9e1e443c786bf0d8a4ffab63c67d0c715b1638e878aad871eac77b562d881258b29cbc065272e3892729c0d71ca55b0620587492d7f1ecc3d256bd8e0245bab5dd169179e599c66c56b987ea210c8b4836303aa085c06982e2a8f706dc3bb84110bea4f3c92e82eb03ce579c0d0814725670eec16cc2d928f505761fb8737256636d20a8c15102ba1f32b5bc3fd1e655ac632c96b0ad6b194c10952ab8e2a4aaab59d1691dad5ac60208212ad5f096c8d988f5100a482ab56c15529890b0e3678536857f0b0c1ca82bead5759f42d3925aad531154330519bab62466aab4c15f2ad15a9e39087151e315a962df8e44ad4719fc91b55b1ab62105ab50c3c90b7a057c0e1569f8b7e057ca9f51b387a216fc3fc88e72365482e1fe920aad3b1fec400884111de0cec3c281fd0d6a0a7a76fc3f51dbd46ce6bc91b30f0959761e5965d1da55a6e0279426acbb0554b29c7fb2c53210419d55238316178c1b3952303b1581e0068015011957de1268cb4a9db1c8431c54438b7e0f44afb8d789be3011ca214bef9be2581c5f753e78b42137a963c43f087214f2412c3df29d90b2e025925e849b209496391c1049a03f41c38f2d05954b1e1c392c7049a03f479688d518be02b45b952c7904a03f412685cf07be1c7c1c3878f0f263cb426984d919f60e2c42d87e90ed258a49f384b9258d235618d8fea8e23041c7c8470d968e34ca165c5d307be1df4198871f1bca1e4c6ba831b212a42fc3b4875f0c9642e486086eb0e16232c46a9275059659747c8802d2ca5183e388860f0e195a661e082809e331b6c78c411382263362b4bc00902e55a5606b8974ad270ba41728071254d58d600f801101a158462f483fd03b13b5e1fe9610904b34c407e9635070e3b5c4125635870e58d2b48c45702de47d2b47c5c909ca169c2a252c7a32e42da412d6350f2a0934796833101fa0c6c41292c6ac6b093407e831b2c695a368ca8da4ad17106c8b58b46822758dc08956359e5a58d2b44c461096d5a1e13080b927355a0e1388780ac6f01fc614411398522f3c1fa81832cce035c40381130fea0294b419636ad0b1794ab74f2d9e5a33eab41c5d1029a0742b40c6cf01a60b9a089c113296e0752b3fc51b2cfb112c8fa46558caa1b32b3dd4ab0f353e2e03f8f8aacf307e40fb82e4acef548c1b154fbaaba0ff42f494faab5703ccad556758cb21b32b39c7370f3959c628d966f8b92112c29e566d8c4e1b32b35c193031a0092b34d66100ea0b8ab33c3f51e650d761fb85e91b8a0d740ec51f98ef247e2b32cc292cc70bfc62f566185d20b8cb2fc68526294c462e78b1387be1c7c589521f8b92487a7c6cf991f1e08f47c64c2b801203d2412c0fd18564c44412565d812a5774239805100da4c0485a565b80160232a3dc09f28f55966aee803d00260342b0ac5cf0f221afcb0a4f4d9e9a023aa0ec5d107ba5072b2bc5230b6159561e0841ca53f3b8c1ee81b50ba2227c744929eaca70924101529fa53e3b0ab25c7250b9a592ab28c427201d473e07e91ceac9f01dc0d0564d8e3e3792b25c16d22dd592605291d2ac8f201c3fa81aeac8b23ec3ce4c2b80fe30aab21c1832a9b0864aa65641807e05ca1adc3fb105a0d6a3e4c3f10839087e10f821d0f9158fe037819aac7b1ecc77b563b80ce0232b1cc5f303d558de03f81aeac6b1efc8615633a30645e2b17c5c909b958b62f9819703d51ffe3ff88faa82f505c76955f7900257da415c5a90b3614fa13fc82b04fd58ae3f4811aac3b465420d561381b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5a618cc311fde042c7cb4c31821e04447af4bdb875e0e841ab4ab3a16e48347c84aa5954a2aca5c3d16924ad2af68d4931d07752ad615982af21592a5e5c38b9105ea2a5a559cabd156a2acc5ed4abd98622f9c17f8abc954b3c545524b85878a54ba549c0c51abd2a465498b8505f62a42549c2f306022a4a7b7c5dd07de3db62fd880303b53d0e1208e249e5b57b40ed436587e60d92559c2f105ea2aa2552d62715660bf45524f1586020bec1818bd89c9315f457047d58faa0e2a70ec0131ed92ad617c82f1156937de2e68e06856b0fe40d982b499a71c54a7642c988220b2265bc5cb2d892f461f883ef17a12ed61788bb4992b06dc1bd81ea98570a8c0259514976b094c15e4b6b82ea412a5b1d2d309c1293628a856e8f231674b6586128e1b0f443fc88e71af250d405296f4834b06949f942b5a2d2210c42581d5056a0d8a37dc51b1bb109fe380971082270934089417b863e5c4a089c27f02263c5467d8bcf2a5632d2089c70d080a05ec1eb842f05de0e140bd83d704fe044a305c3f524d516be037819c86f70dec1dd40f181e216ba143c0f12c7d09fe38684111dee1ddc0bd85f504fe4fcc0f395e7036a03f4149814707120f74a3d83bb230e4f8213fc70d082217d40bd877704fe579c0f382870527104477b82eb03410a1e1f081b5028e050414381c884ff0a4c38680fd04fd0dee1bd86fa8b1f0fac8cd42938e1a362492e8681082217d40bd81b501fa0f5c9e795e72d9a0694a26858f0c1506966c483d7082217d40f383792bce4f3c92e81b50eee1bec1dd82d9050e0724175922282f7293478a829316c61c340bd840f239d05ee5268f15052603f45b1817b0e1a0bac3c890c10f46473c12d86dd16d633645da90a505c60d84835806f250206925dacf15246a151c83590b50aaa34aa5b5c0fd18523c548e7824d00fe3e445b582e300ce596c0794b6b86ea08ac83591f1011a42d401f8555209632bc0aa8b6a8f231c3417587490e5e1e425d5cfeb1f2203fc8074b638e1a293477b824d07112cee0058c2a949b0a4c0bd870d080a5b524fbc00b001203ca4bad6072b851bde020808c81e3006c00a80f085270bbc126870d01fa1bdc18c840f2d9a25d43d182d313ee03f437b83190e1a103c4ba87a30dba1b6c16787a50b4a5b34175817b04b61ddc4e28293051a0eec19687e70ed6194c99b47e7a8ee1974b0d429382f6350c38680fd0dee0c6420782eb2d9a25d43d182cf138a1b7436d82d305261f9c196923e938b07ec0108017033a0dfa3f3cc29149a05ec4e2869f266d0a4e614870d01fa1bdc18c96cd149a103c4ba87a30dba1b6c16982cf0f4a16942d085950b3e0bac0bd825b0eee1d9c149832d050e0eec14a84e309ca12ac03f8f8c852703f418c825b05de09343f3829505265bdc272865b0e591f9e1dd91a90fcd293607e809500fe144c8cb8f96938b2714805938b2d2a18e23f3cc29049a1d9c4e2900b2d9e1f9c15286c90c721cb400888ad2cf91f9e380831d1852093405280cd115a59f4396865b1e8613fc52687e72b3529363fc883f196e2d8cb8d49f7a0365b3c59d8bab2d76105a4e2c0fd0a26465c94449758e1a03f437b8319081e0bac126872f0e925b3466c9525192a33d4b1b8bb48f23549467d46f782f61c3407e840506120bac37b83852b0a067c4ba82850f22471c07b9001201a40641b08cd88f2307d41c2840505d6067c1ea824d01fa1cbc39f87450ec21e444e28639042600348e380f7065e3704a2f49c587aa30a42029585049a1ddc07e820b138a03dc8e3900d202a090c7b349c5ac0e0cbc0b883bb1bee38724bac6f7070a1c3420282eb033e05ec184958501fa25d48e380f72002403480c83610a9e334a4bac17b061230a41c286f70ec203f407b921a92a30cbc1dd471b8d8e1c6c3c6479192ea277c4e289f7149a0fe4a9146f78e1a05ec18480fd1dee3dba13fd6cd062d05ee0bd80fd18520c6c796824d04fe5b2410790952cba317a164c1b70eee46a4b0a417b8e1a101413f83d9085e317c38680fd18520c541c2824d04fe0f64b9284050eee57dc0ff8e4923521e443d187a505921b7436d85950776558c3c796df0dee05ea3c8c70d0eee09fc1ec8405049a30a4b9295f703fe39248d496351fd202b43c886bf0d8a2542b1ac70d0eee09fc1ec8405049a5c9472491a901fa58d43c896638d7e5b4aa91c31f2a451bee0a386faacbb07fc65a46fb8df60cbab1bc31f07ea548aa26d6cd062909fe1268c292cc634c45b98cb518be5134b9383d12cba02b43fe839904fd571ea74970e961b06c40d98b0cab53172c29e53b98be64ee2386c70d1a6554ae1df944987de527a79ec3e1289137260c196b88e1b09343868cb498230f5420083092d5d1c3679e915f0e192fbe2e683e101923722386c70d1e2a3cf467d8b732e0e20c62df92308e1b3cf46a18d311e7a0f54418825b08020c241c28cd9063e0fdcb4e8b7327e62f3c38695a90306201c10b9708906358dc79e83d501fa2fbc60895c7179e20c41c2952aab8f100c7d095e500d2571a608cc8507f62dcc60896d6ace708f47e9564387ee59ca8f6c3fb23d92d8e0aa8b6290633cf41848c8507f647b440482ef238e201c42388311852590cb8556658be64bb279ed7212cca03f420a8f3cae4f5c9c61454c9a99255449698ddd2986) (ReplayFast.packedGroup 6 0x4bc72f855508f2396c6f484cd0545155630c94cb00ce01ac0348473012a04ac0978e5f076e00641d285551c7252c415184cd08ee38ba2aace5f0ef61de40fa85551d7a372c32986390cf215be27a8ec48aab397c1d683b705c61dec3bc85a3076616a40fa97a11bbe373c32986390cf619e41bf856f1bde15546f357a19cbe1dec3bc81f51cce194c31c867909ea39b2bcfcf0108ea3cbabcbd623024a028a9cbc1ef272d532e23994ca911f125423e8f168c3311cc44797970c315e760368092af370edc1d2820d04261964151579985622fc2bc7c4951db95e2eb6381f50cbe5a5475e8de91dc208fcbc548c18b5a166c6a3974509c5223e24d96c72f323c0423994752d360d447a085a90e020d3c9a54619af325b1c2398d6d1ac25a6ca3a86190c7a1c946bb4619ad8e35b4bc7888f0c325e646b0847328ea149cb4d83312f362304468870f06a235da447c1f52f32358432f96951ab207bcbb986831ae6168c21d859b0ef616b41dc86f91af6198c02796c71ada12546b484cd2f3635bc45f86a3111e1baca3b8d76af375dcc3418d731bd209a426693291add5e66247979885670acc6195799ad8e12446b684732f2f01b4a6556c783ea194cb6356958ef61de421d9694af2b14f4bc9c52b1a095c862db9720aceb1dec3ba96750536350401a8d9aaf234dd46b95479809651e2bc7c4951ad1524634994910c7618f47a584cd1e6d5e360178d9aa38b18fc3bc877506a219743968527088e4714a4b534f8d2a4d3c9a1578b84d25dcc02b8ee10d063cfcbc58da7099e3cbc0889286af175dcc3418f3f04d2015c770810b250d4e169c2929cad8f1dec3bc843b2d8d5e26014802b1b0d5e1e014810d010d5e161588c78abaf00a431d95d6aefb1dec3ba977caf071dec3bb88aeaefb0a44b3a455586c21554bbe578180ba3adabbfc48f092a3bf2bbec2b118d55dee3a58564aef35de423f848b1df15de678984791df95dde241848f1df120de182883710761b9445a8e250d2618f476457758d061ba2bb9c77b0ef207d421c865f0c715dc6321976f8a56110abb6cf4926aa3c12bb5c6690cd63ad2bb4ce4f1cae37ec6e157678c7e18f478557658a1651d2b07c6452c1e1422b97c3d92e5d5d8e12080650cdd5d8613b926ea5cf4b9c6fd575f80ba0904157866ea00301ac80052bd8c7e4af2baec3d703915d6e2a586730e795d6655c8ab105fa2b6ababc34f25a519be335866ea1273e34124824321255d561f783bf063e105c15a8854ac8b17a41fd92550dae202cb22575387de1774928575181ae14147b7489387be1714449574f90ae1fe447391af22f15afe20296beae9b17bc20181e6840b00dc32582049be30d446f855cd80d24d022aec55d29f11af63b995cd0fc6207230bc70f0c2e1af2ba5c0c509c15d2625f84e2ae8f1d340cd4221805a0882ba2c28f1bd14d0e02b823f010d48f6147923ca53b19dc94e48c3806a230c9a157438822079aba0d36322b155be1f885e12ade1f22b9fc5c329b15cf62e18604ae7717242725727ae4e32d2b9cc5a70b3214f2b9bc5eb2a215cd62cf8600ae67172429e423380d608cab4bc0152d2d5cc6609808115611e361ec878ca773100c9dc572f8f761e3ab96c5c122dd5caeb01929103b15ca672292911b25057618f815cad675acc1c557218bb60f141f885fb1dfe228ab8ec7b92ac5589e38f9626acc71eac65b96631b115c463dc971cae1f103c3d157098cfa11a2541d59915055c1e34e84b0adeb16e454446b38d7e1acab6fc6c50e4e1e4a919c071246523cea4c88f29d1b09047464e89836a3a2238dc3e30e3552fe1fd94be90db00dc4364d8f87aa363aad3c3c92b4d383e03b8e0eadaf0ed407086b507460a8aa50c2432941529e12194a69033019440c439b87e60e6a9e1c06f27854e06037938099c716042be8ce2ad770f0cb5d56d5848e08e488d56d38e9a1592637c3f107da0fac63756cf8b0215f460656cb8b6e16e44ac56c5879a07125c1c5db0bba2e0aa16c3c528595aeeb0e81c4ad733ee411d9112aa5f1944a974aa18bb6177455056af87de364a93bc3ef24ed50be06a942ead3b226c2fd56958d1618e27efc5dd0fee1fe48b4889b03b604242fd4bab97563d7e7af8f6702163f7a629c58118a539262c08e48a39f0df42b247118e22473c7b3811120255976124823b2235596e39182090cc158de2ed9250ac6b169c2cc8540ac4f0f7c3c94abb85fa0c0c55d524fa49e0e2ab0dc14502e5585611c82451f5954960fa9524abef174c3c955d9a2022a5c7708d5d04863ab204fc09f07753c961ee8f24ab373e4485c8243214956160cd8566a7bb4f740e6552f80921162a95c3c3038954960fc829e8f930f143e455238d6a0382a76c65108b151ee8b59654a89b15f45b454358afa15dc67653e187e22e1298ec57d0aee347a443c8870f0530c62be8a9a956730c45595281864e0ecc19495d8a4d7174426e521b8bba1f5c0eb40c181820092906c659295d478e0cf814aa39f1c4408281091f2d471e7948411269a079a8cdc3db23c52d9e2db85b90b6a2d9a8cbc39d0f513fbe20587a89ebf04140808f5e96530f0c1e083c516513c5678a91971fde03fc7cb51978206041c7af501580da400602080909e2b404c7ef810d1ecd1c468078711216d3c461f793ba952f0d247884a919522)) (q (ReplayFast.packedGroup 6 0x196423a877b0ef207d46fa8d650216382475a867f247218e428689269c13042c3bd8777047e015c9a187d90dca4bbcb0c8f1e9beb3b6423a83b7075a12bc75793471d6a49fc78f46f988ea1dec3bc81f508765b1c37c8f011e7635d432c977d1b4e5a5431c8ee1006a3af433186831e7e0ac43f38d6d1b2f010403684a501251f9e11f810b00ae51649a146f98ef61ddc45786f92efa3c147a48665111235bc01787e71e0a11d45f98f4b29124dbc7094bf3a78a49ea3f3d77d111235bc01784750ef61de40fa82431d821a2c2a392350fce0d641bb8e3b1e9643cc2a793fc9113129409790148df307d437c8bf32d2a196490284a511112fce72b87cb8482393a37cc6f90f95009e23a9557004e366a3e5c475076e0eb40fa8f051e123b5432c96951d620b94158915117d2015c2528d608df310ec23a877b0b5a0ee42d1859b03ea1f2cbb693551aea19646d796950df200d47628f53238a39bc7a747cb9166476423a87cb1e9235d46d7803510c249ec7ab47cb9166476431f84750cca304c25287cb2cea00bc22247cb9ade2184561923c8c2318fc32487cb23b218449ed499d89ea376a439c77b076e0eb43bb86df01f21a14171436b86d638e2435c375235518664ce86188f8b00d4222458389da3d222b7c4ed1b5d0dae3bc877510560daa1bec6d7185d0dae2b7866906fa1f1422d84750b361dd42d4853d2ece0dac785869711621b9493a935d1c5e21ac2978e090b0612d41a78bf290d716a42cd853d08ea303425a8041076e0eb4b30941b024a04bcbb4436b8ade0df41b585a90b3614f4334847510d614ac2968d771c32160c9328e431b2e22c2435c5a90b3614f41be8c1c8adf1f14733437d8ef21dd441587c506fa3c042b78d6d1e823844431927526323d143af8f4686fb19a42b7847510d63584121824b1d623b54a34977d1e123c1474288b124ea4c649ae8f0d06fa38ba435c7790eea21ac415c65d29120d44415872c90d715bc334863f08ea21cc32c977d009637d46bb886b1a9137d61258ac31dd921ce2b7866908ea21cc4458d7704963bb2445c52b2d6922266b7824b1dc921ce334856f10e63d2c5618d6e90e716a42cd853d0f8a15bc22d84b510e62224a588d76911311d4bc948738b52166c29e87c508b612d423a946910e65e4c6bb487388ea21cc7a78e8511664764aeb84f51b6638b46f548738cd22b0a2b7c0970f8a15bc733458380d201041d2859b0dee497c09581ce8adf16a42cd853d008211d41db83ad0cd25d9c2b78f0b0b064d74721966128363b2409782411dd9160e23a887123b238d470c855580960d3cbc286590aaa530a2b7d7670cd211d42b792f926b915be2c197a30b52166c29e804108ea1dec3bb88730ade389c120979f1c5604bcbc28df510c247644598e85237a38fa2b7c041076e0eb43bb941b024a04bc17180f9111215bc6e548898482395a439ce2f1d62506c120812f1da9160ebd185a90b3614f443985830a5614bc71794791c11160ebd188730b46116c2d485650b3614f402087c508ea3adc2a58d030ed6160c717979b2835160e2a584750b06222c44491d924ea49ec00093008b07168c22d85a90aca11d42c197a09d6f391c766941b048204bc7784dbf8a963b322c1c7750eee014403380691b7e391c7138eb70a9638ac2c1876b0bee10b43df4873aece19a423a935d10e221cc8ec88952ede3c3475886eb06c25d6abd1c6690b52166c29e87c508ea01ac43797a326ba21cc44a97a50a5614bc7868e090dd65d6c1ac95390c3a012abd2c54d0b46116c2d485652f43010423a97a0af47168c22d85a90b3614f4437856500d601043e28475076e0eb4b308e471c5e152c29597a19a061dac046979b825e01043ba87770a2204ac3df83872f355986035941b06ea049409796611ddd5e7e715977d1c7521ae435864897e73054606870717e55e16020834f2c0e05dabbcc4750d215ad631f869111664764221560d8e62229aa34c77b0eee0b3cb06404b809651a2a65c12f012952c61218ec8a61b00d46e1c86b08891f166e1850d0f893d5e7a794891c2d1f166e187c50ca61dec3bc81f50d3a3d5c31c523d9c2652247a54f57924e01fc4ce4f0f9e1e4c347ab4dc38f8a48f423a923918261da4768823f1de928ee36b8d188f8b194c3e284af268e28ec0928e6d09ea370a51dc7c5095e02523e2ca3b2efa1dec3bb94b10a1a5864329877b076e1de41d681f51ae613d46a2869d0c721f14008929b07065ad2a58cd5d0ca611d41db83ad268e48e46b98d5924ff0b94bc24a3b947612bca5880950aab0edc1d2855494771d9c51d8d7b0eba35fa51dcd771ac2194c22d84750ef61de42d1859b0b5207d4397853d0aca14ac2a58d031476186634e863888eb11d430c8e5f090a354291ec5ad0b365df491e84e49c7316b42cd84df1aea13726e9c4831ac9373e93f8d69090e3c4a2aac12b025e0a8a23ad4cb00ce186423985551b9e38e446097790ca64d1c6e984751bb613d479a4dd39ba613d47845779aef25e7a71cc5550c3238e4329865f2ef23c5a71ccdcf28aa155402085ad0b36084414784e29b9f1864a658555075a0edc033806b05c61ddc07c8dcf1e26379e6eb84f11e3d373e1d683b705c61ddc07c8dcf1bb6377e2768de69b9f1ddc07c84f509de3cd22aac61908e60edc1d280950256) (q (ReplayFast.packedGroup 6 0x4aa43874553983a34741208dbf1d6914a601480030a5212b47334529800651d401483b98cbe16a41b5c097133500a637c80030cbe00a4025852907720dacb63978b1a8e3cea1b5c0032ee6198c23a8f1b1e2e38346ba8d470cf219fc0158da11db23c7c1b58eb4877314a4001865f00965a6c1a880290df25dcc3318de904d210e423a877b0ef20ee478d8f231c1a35d46a3863d0056368441b8ed904960ddc3498eb5116a4a6441d8f1f060a574c0d382a91bae38cc1ba955e877313fc00188c103ea000c32f96951c9e000cbb9969b0a5207d432f96950d1e0ee441b83510df2198c23a80570e16021c3ee88b7292114a600180290df237a413497730cbe11d40fa8d6f1aca35d46a396c72d2a1a0c6a08d5d1ada35646b9810f048202bc947402989fe000c460845b09fe000cbb9969b0cbe166c2d480290cfe12dca3a835110c900a60019773005214a477086790aa914a623a80032ee600a429486f90cc61ddc2b786791e763af46ba85531b4e4b8c3f3456f8d4e000c32f84750ef61de40fa823f09da3cfc30c8c128a5335b433c8db2805314a46d9868f00061be4b4d847500b20ee49e38837010e00a42b78d750b0520de37c8111021a3b946ba8d988d4f13b476245298d1e1be4001969b08ea14a402c83b90d4e3b047568d750222154ca3f46a780065a6c34783b90df21c2c72b847502221a9c9a1470b8006197c01585531aea012c70946a788ea4f1a2a9c0030cbe012cbc4452980065dcc34086cf08661be4331969b066237a4134865f08ea1db46b78d371aba35646bd8d7503de09046a0810f06a2012c6bb8d490dd639bc31e8837116622c415588cd114e49d4385870f253a16ec294855309d21a9c44646f980065dcc32f81f51116361c6f186f91bd622ec6b24deb9aba35b41db83ad2d2a1a0c6e5cd591ae60b9412097989177000c6f486b5076e0e946c382a308ea10e432f97731116378c37c8d6d0c7637ac04d8d5d08b637c46ac8dcb04825d8c34082a91af622ec6a680c7230137c644586f90006197c21c877b0ef24a646d94deb9aba35b43bd87791a8a5d7c6ac868b2532377c6b246f9800637a435a83b7074a361c15186f91bd621ca37cc0031bd21ad41db83a51b0e0a8c37c8ddf1bd7000c0278dea8df3000c6f486b5076e0e946c382a31be21be478f4df1800637a425080c720291be66c386b5000637a41db83a50546000c37c84a1009e13c46eb8deb80ce047404646f9800637a406390150df1378e0018de90d6a0edc1d28d870546222cbb996c70cf2372c25680c70129377e2778dde9b9735946d9c4ed1ae52b0e3ff94be911701f435a84ff000637a413497731116361cbc58db3096e2b0a6d9c6790cf619fc6d98de31b9613b476c4dcb80ae04446e54de389da3ad26e5c23f250d36ce2d185a90aca3ba478f8f531d8a08fc6cbc54b1845361e00184ff1181222e35a84ff0b46166c561860311152b0e001865f0b5a166c2d4947509c637c44cdc04b2695222e347807d09fe000cb4d865f1bd207d425b969511165d141dc8c290a0a031c558488b8b3616b427f86b509c521960258540877301f41db83b9075a092caec482b9e2e13b479f46119db215562768ee886ef090c3358111269d0dae15887e68007000c27f8e3880ab13c46f14027aee2476445993de8007000c1b580271e2e1da47954027ad8e399c001c36b00aa000c77c97831e11000e02a8e6306ee000c01397831ae5009e25292271cd9000e001863b06d611d46b2802723b222cc34886672ed621bc79343778d1e0dac23a807d06ee20ac791859b0b5212d4bca437780aa20acbc18f4f06ee3b143358ac286ef151c1bb8f530cce2b0a165c24300ae19ba02ace63059601543088665000618ec23a8865116622c48ec86e51cae20ac2aa888b1ac235dc3e286491a82266c6a4488b90564764001863b08ea222c71b8eb11d921f143248d951c02266e14797569117000c8ec8d87105618ec23a899b1b2e07bc121888b09cd365e7588dcb0f8a01cc9898d949b0f11d415484e72f1a3ac24cdc63b1d92266c15484e690571de43ba882a93373c2c6f587c500e64c4c6d9488b8552476433286a30e02222c3af8f0e9117476431d888b0dd6266c453488b9e1a37bc3e28073262636da432c0030c765de2308c0030c760dac23a86111df23a1445991d910c23834a44976f1e451be602086cf08ea0edc2d183ad2002516c0488eb51bae0bb403482b9157e07ac06b8b928c23222472b42cb9cc601546cb8e6300aa1994001863b08ea0b2c6b0824b0d2a22c437286110aaa3ac2308c2b109cd15562d185a90d16151c03c91d706ee57d2165ce63000618ec23a88c3059635046f88d770cca11d444542cb88ea18ec46182ef0cca1ad41259355116647641658df1158639ca165c475076e0e941518e211b6619246c3834f298502be15482b1289e356202ac36b1cbd009e1b58ef908ea166c2d480971e461924706853d0aa9000e1b584750df23be478d8d750cb2368401a8df51e2e000c6b2804104260cc404b834f1e46184470640039aea368401a8df51e2e5df476c84750ef61ddc125810b00064d5478f93751d6a366c4329342800718fc6ba8da1006a11d445988b723b21f843ee8027088e021c1348527000601540578e33037a055c1658e0c9beb5df476c8d751b42) (ReplayFast.packedGroup 6 0x24023d1c4050f45007e4db8f0f1c26004400f80d1087a10e493586310c463b22709c0a51c261854534843b0872551c4ab85b90bb25b143fc889b238a12cc8c0c11d2301471630a85fb14d14606315918109da13bc80b51ab8c5610ec86e84ed21f13b2636687b91d913c3e21e843909be3c3c27048c38c8a230a8ccc3fb0dae036443d4e8f80063a3c2958ea0a32b000c84c82771db93c8e1db8f22a30318ac21d90d3202213c486c5151818e137a866d0992c2a5ae27d7c2450472091c7d7500180060a727abc12322ed3d5630a8a68944715f45114f5381d658b27a7d1752d5d3d2e3fc889b083d3d1e13b88689e8b18fc01d824728111d8e07587629e831ebc8f04e73887a10e47394f0f8c62188c7874f2b8a6229c2792c43d08725cea791c003053d3c861e6827903893c2e53d853112b526162ed85dd130916462c881da8c5718c43158f0b0dbd37ae1848dea9e1f173c3664e738ba239ca786c5cd258d3c2e30a891f14d13c2607593ce9e0b5abc780d16b2b81247e48f8a5492f7455c4bd4a558aee2952521c57d14853bfe2dc83c32ea5272e2db83c52ea524ee49d8531139525262dc85b5129124b6298892c9df71eac6a14ef985265d0a774c41105d53b968ea95a6922714144894ed583fe0c7cb294ec987ca008cb2695c69d83000ca1448eb91d623bc1c98efe9d6f0cbc9594eaf84a63a1606f92f49ce7031426f4e63818a3c9272cc183207d390e21d8023003210fc5fa95849c7f174406281d09c770f940e84e398ba255b271bc47b1f3138ce21e84390d96031c8e647eb87961fac70a4e2fa32a070a518c3c5049d250e51885311285389e7d0823b216138860be872f0ad5249e28289269bdb176ca9d46159bda55cc30a8a709c370c248e54e198a16182270bc5eb0ac9384e6d98a2c9c23100ca474deb880249f26d9cdb31bd538362f78e098b8e18126f8c6472ec137ae6f8843b1bd638226f8c43908ee37c2704c43b087243126fac5f10b61366638e8439087e56a248fc5f1123d361e23b8f9297eb10ec21f96d2929f14c44ab4763881a45c230ac5310c2a171c4ab46159bda14c4304861517ea361c6cc8df50c6218ac21d84390c064ab425886df0bd61d743b1894f1c0313b487b47638c6218ac36f843b21b213c4808876312ad253e27784ed202e1d8c2a5894e9beb10ec21c90d30c0612c42f5875d2c2e43923b1c439087612c425980230032004400f80f3023a45fc3b192c69bdb142c6c3c61514592fd60da89430a163c8230ac43b08722fd46f686151b0d37b621d8e5f08f236cc7334d879b0e37b421d8db30b0537b621e843f0bfa17fc2d84d8797ea10ec23b90dc97eb2fd421d84391b0d14c6298843b087236cc6f690c51be3120c8644ded8a6211dc298843b1b6637ae24790d49b6710ec6d9876921b936ce23b84390ed243426c3c47d2189277e0f881f30f8114c629889df1b0e28b258ac40d03cd247e21d843f25d114c658a85bf083e247c21c889b0ff2239c29896031af245e4afe814d014a1c0435a968f1485247e58a8bf50b7e10e448f8db31136107c4ef491f948637b458a8bf5145a16fc8da850d123e17642fd889b0ff2239cb01852f22f12fd66f58bf5087217f42ff8e5b1cb2463a6f6cb151bd710e48634d878a16361a1e9c3d3085d378e1f8841a962b2c5427f89df1b0f170c6c349df8c6218ac3118635266d247e48f824d13bd36fe52a857114852c5627f857d162a290a6d9c7f911ce3becb0145318ff2239cb01853122f1369e380814d283d36663bb85ed231d361e21e84392b3e137c35a8d49814a518cafe4bf58872434258ac43d087210fc2e4853d2c5e137c38086b5014a510a4cdc03d25092306333848f26f922f61b8928a8c2f22cc45e88cd0c2d22ee0ad8155162d222e5fa8157162921960359340906f014c0838499010d1f163729275277a1ab23cec059005a4a4a385c3d71ba11be61508c4e8d4f19143e246898d1241bc2a790da8d1315342a590788c331864826852b20ad1866297852d2199184627790188b07160c86f848321a5160e24a847d21a915be32082471d2915562e2972e8053013c0018ded2915000e0148e6300065a6c1a880032d36197c025859b0b521504bb283870eea1ddc3df8e828aa75884742447588c215921dcc3d1233257f2014c47500520ee4001451789424e8223ac5a30006197c014856d0b525dcc23a86890aca1dec21c87792532013c28b8d1d0aa6025c0258f4f0a5e385a2a9c5a30006197c014856d09fe1ddcb4d859b0eea13b479583870a53180c3df45178b4616a42b2851709da13c47938dd70a9e38cc1ba91ab2835145e78f854b1ea511d627f80031182197c014856d0a521a3cbb983b7075a11d4172868d0a2e154c30845178e5e1d2c28b4553800614a423a865f005215b412086a71d69145e3b687750eee30746178c2d17e2308c2dd85e50dae0fec28b8f1f1a761e7427494ea88eb168c001865f005215b42d497730d02159427f88c10a5211d42b7804b0aa911d62d180030cbe00a42b685a92ee61a042b284ff118214a4b4d833108ea025c2a9456f8b46000c32f80290ada16a42b284ff118214a429780970add15567068e051c361554700456f9e463bb47aa8ec90aab152c1208c228aa715542a98eec8aab18f42a98ed91d5a3bc403286eb2602)))) (q (q (ReplayFast.packedGroup 6 0x1372294d1d711811376216852888ff3b8476e847f1db101563bd877505de1374434887300a911beb00866b28290ace0018e4b1cda399c4698d8c80ab137437480430126015450d86e914760bbc1db85a3075a1ddc035806900ce07ac171897f048e08e475e4055943613743748055147601b4035846f04720edc17783ad00ce0b8c2d1806910d216a4159856717b226fc1578dd680ab3a0c50d84dd00aa1ba2237cebd1d6a11fc75c405580aa160a159c2ef111e28b202aca3b00860bbc43483b70b460eb42d4943d1cce21bc159881305c60154237875f0ad121be2d185a910de23062b48de08567125475c40558566230461989d104ee0152460c5ad0b46166c2d482af2b9d0ace1778a2d1e6a0acc6ed4813948628da374c2ef09ba21a450d800310261ba44608a5521323a5c5118d5494ab29546e7824717b929567978f3b1ada3c5c0888647048a12043ce482b90563cba374c2ef10d21dec3ba88730dd1292e0888e3c8dd30bbc0018a2d14aa04443748e9b1e7638f478d46e9802229540888a170092000c13b8e971d261264125863b1d2a19a402c949d116213b401589d109de37f46e3809b0dd23a1c4c987c522e6388a374c77b0eee1a1416f86e89027137450d8e83000623044098a5514963a5c13b8f3a94ab000c6aa82771add292e7418a1b09ba230440982ef145a12641258c12945b465479848138006204c52590991ad2091c320802d1156485c45986930cce28b2525c81300060bbc4348a231aaa091c5f148139182000c3bd87771d2e3cbc79d8d6d0c8e0444122802d24de204c45f883b060a0aa499497751e7d28de2d6859b09c5285e0018a37142e3a6a51bc27704ea36aa460c2ef10d21dec3ba88738cae1b32434c003076e0e9414e84d91e45137650d8e6709ba0bbc74180031182426477e824710d23cd4332977f1e8921a677e800321321dec3ba88731ad2124c43482690caa3cdc71491d9116639bc516c75f1e7121a6249800310d24262439c8730b5a166c26f48c185de3a0c2d6859b1cb628b446084df10e728dc439803d148704740474a3780ce21ca460ce6d000628dc52182411d0e21944378dfd11823a92521c48b0b3616a43b28e8f0a7a303251bc66509163d12516ce5b09161dec3bb8a2d146e5e440018d550cca3d1251bce5b146e28ee0018e4a946f04445168e3d240a397a516c48b000628b47438247182528b624582411825288e24c8c4e89bb166c2d684dc943f191401d82772855286e3b48e82942f09e46c84a0f847209146ac4a0b80063ab4745823b1ab9280e64086d71a5d27ae51d8c7893a3000c74f82771e9126fe5ee845d17c126de3b0854b1eb52616080892692ff305c5f4843916f9256e459949692af0e740e6441f8a0a107a4a0c3ef078616e40e287f91fbe576a49dcf0722d647b2496c04f1bd250fca134927848e09d4acb491f8cae137a060c011016a030245dc011017a4d6a445c8bb1115244e4898c1b0aee3062489c57d0ae6308221fd435087d1bce00886592bf518d600886f302f1188e00692de887f33bc2b98cf48877566c21d8f99047e42aa21dc24b04823e3a21cd4bf22ce4952011c3030715006612d893a80233d544ad895700223c34521401180221c9452140118e02188c01180110c6a00640bb95710e5900666cc891f003210ec21f8577087227ac53d8a5b077e176c1f8841b10aa23c44a1953b12fe1cbc95a4439923e00642db953311da23bc43e885f146210e42ea85db125a2fd450144398872249c2fd401992b600644a085770afa247c5078a0b143e592c6cc8f0d0bb6274450d8701079616dc3c188ed10fa17ec21c8019122525ee1e2841a92b7290c6cc8f2a92930efc20d4943a2d223c48ab8e212a7524ee20694d08c63217cae0462b8be61d8a21ccdb308723d5221ec5ed0f4110e650b862b145a247c4c286311b3224ec21c84ff1b7e10f42fd44398c62366448f89851b7e390c2ca8439087b22648b488f11286252221cc439087612cc49d843d0bf6460426f4943887654ec397856b02fa25ea318c6310b2a390c52a462b8c5616542f989431459252648f8d991496226c3fc8e3314e226dc4ad49438c6236646df46318c62188c21e84390a1a137426f80c70d9924ee53889488c5706dc48f862b0ec624ec51b89bf156a250c36b8e6d231e17345114ab58eea463c2e58a2292771d8c0db893b0eea173c8c7493b923e2ad444c88f114e224ec7854ab5923e00642ec85f714e25b2c2fd87bf235529c62868e7294d30f0c6f14a178032285a4dcc40b0f4d24060698900927752fc49d45318bea007a00cc01922be00644ab853114e21ee46a14959a026438427a90d2929f100418491ba92032ad4af0461581860a7200cc61514d20064b888a42803f1ebc9234019803e006430a8a69129e24044ac95911371007e00f84ff0c2a29a48e291cb2e2216e431886230d9a14c44dc8f4b2d8a029479251cb8032255a8e2c61514d2007c2868a22936f44541e689b6a2430f3488a4a239b66288a00cc0190ba20f5c0118011039a0e1c0bb50f187fa364a764c07f05fe367a00cc0192a8e0044046801f0b9a185421d84390a263b2425a4f0f8d3608ec12491209d931d9c9634e279c4e428a718ce310775384e7f9909f04fa43c2530cfed212e09f486b492d8bb6175c5304901925a) (q (ReplayFast.packedGroup 6 0x1b0414142b38d02476c35482b2934b1d246d4499d84b646ec1ce829e932b19e49ca497f80a637fa4adc07308d51bd63548683050514ce37a85330e59041e8729019020e3e7a48fc5eb271123a62e1850f0c0d235e1ec93d091a74a54a6a48c58d0a0b3c45e8230802300448b9470b80221c2a460c0112cc5229e00893b8911f00449ee487b8022466a439c01128dd21be0088abc905700446694813802259aa3e5c01127fd1db60088f188eb30044b5346e980224a7a36cc0111c051b4e008936c8d4b004498d4667802249c231cc01126ed16b60088dd08a53004469f44dd802257ea23fc0112b4511be00891f6876700449c0435f80224a82159c01124850a0e0088638804b0044012425980ae529c0284223824a516a110c06d26f507b60f68d871f2907b62488485218903c61598e56815f050401f8a7e80bf217c12740558cfe54e2002c86f000a126c02f80550f96304a028c0570441001602f8055000a286c74180512f0603c405782592f060aca078c2ef076e0eb46e540afaf061f2c00187650ebe204c057825901e236dc766846f1d4903c6bc1881305de0edc1d682e50f96000c3338693116603c490b82231d0d03c633383b705de0e94001829d00da204cbc188b31162485c3728dfb03da285c07882832c0249bc6d7800125dd0a0e0f780031d3e3a8415886a30dd6269445341ed876e0bbc1d28003053a1dec3ba84cd03da1b34a22861d25b6371a12cc06d2c4507b62478d9c81e3000c74d96012c4636aa057c2ef076e0eb417287cb1ae602bc5f8405180aa017c0028e8300a21d9440997772ed61f2c00184831d261a4c45992172c02133c6d0405180aa017c0028e832ed61f2c00185a3075a16a43b2875f1026159437488b31162485c372927500a235ec7668ea51e4e37ec7a193092c024d746f782a906b236dc723812527f203c2028c5a90b4615943e581ed00061ba445988b1242e1b940288e931d6a58046fd8da11bae04ac01e945a80a349d4001854b26024a740288e872c46088eb008d9483db09646b2854b181d017e02a800509fe3a0c001875f0446096490282831aaa35ec6b281ed0c82199c2198dd30eca4b2c6bb88b311621bac2a5927511ae229c39e873b08be0fdc02f86d1097a21ea141d205093601547418005044609643af80031c9639ec72f864126324bccaf942598006091c1258d5484471d7c00188650446392c73d8df91cb6091c333936e80ab015472b42238022219403581f7076e16b41d683b30b52010ca1096612f2e4fda02ace83000a28ec02a842d0446096424d94cb047a19ac2478d610506485c4599245099a35ba141c23d099a35bc10084cf1a81096611e866b0d2e22cc45888b7242e1b943ee8259047a015c01684e7044222ac15480fd2449088e74180050ebe28ec1118c1304920966a658d508447168c2d48483091e126c11194cb0a523592111ceb51d6235640368043043b04bc04840059d0621bc00280558eca204a002c0051d0611fc26e886f0446087472780030eda0154a4b88b31162485c37284e707e61d7c7528d3d005a080c455831f2e2621140d5836680ab21bc23f84dd000a088c727895b05060964437847f1c9e19ac0f7921700aa229a141c47f09ba21bc00282231329096623f84dd10de0014111821d0eee1cc460b40559d06015423f8a1b1056137443780050446393c3bb8d190cd6000c3b68697116222dc37287dd09ce1b4c12c8f351d3e34ec0168203115620dc1e394a08447000c12182491d0d0876002886f09ba3a0c50d805508fe20ac001821d1d3e3b143208057044d0876002886f09ba3a0c001828300ae088c10e875f1d490a0e23f8e4e8447199400180570d5a1b944588e6f043a1d94750421d8c82089a002c87310de13747418a1b00aa11fc41580030eda35746b48d591ae6355469b842d0cd6190411e940509da22cc4588d65242e1b9446287591a8a223c052811f11820004030820311563534134934d1af6001411182a9062d00161e3800503de08741af831f0506583436c42838d4a1a8c14148c18006355411e866b280a22cc90b888f00e619049b0866e911f000c6aa877b0b5a166c3ba8d41006608044558d6f04d2247c366487390de13747418a1b00aa11fc4158003076e168c1d6877710e60bb47278e4b22e208f44bf475985721d62439c003111e21cc72b842d1c3e393c72580610632190411e82a90cdd223e92088738246395a437ca1b1ccd13767418a1b00aa21bc26e8ee090df3a0c02a84dd2f1d21b6b898856905713747708edd092a137476e8ee100063a2c3208ead047a19ac36787650ebe1a5c7768ef1116622c490b86e510da4b747028e2b2b9a22dc3ee88b10dca22cc90b8ee100063a2c3208ead047a34e43b687751aba00b42738c15106e22ac1018253079e5282409c0030c8218f475046e9a92e1a5c3338ecc88ff015423f94691cad11fe50d920510563a0c50d80551cae481423f8003102642647898f3510de09246b486e9133921be3bb8c170dae13d45f482cd1bb5204e7418a1b00aa395c902847f102621bc4398e2d1bbd21ce00184ed1d3e35cc6d7810d1c7921be00185ad0b46166c3bb85a91aca4e6478f8249182e1b5c2788be9059a375a409c6e91bbe379a374c06b11d2048c166920288ff1374902847e89bb168c2cd87750eee) (ReplayFast.packedGroup 6 0x5bea46ac1b50eea0f948d446678a164e32199c9a702aa24da188c0fd0622261c1c289ab06060cca188cde701fa0c446c68d8b0cce0bfc6ed8ddf0635199e6f3831101fa0e144c8830111a90c4607e800f003a03441c28311038e199c4c8830101fa003c00b808d13160c6c7c8498b81fa06b418d904a8ccf03f46f043338636376a188c0fd001e00740688385036a18b431281f7002e18dc0fd81f506660bfc6ed8311080e199c7258e4f0476238c6a8433381fa0e140da83330c5a189431b81fb1322262c18084070cce0c6c72b4333870a03f4007801d1bce0aa417a8def01a206d412981f903f60c446ed8e511cae39544c883c107da369442a916910960ccc1dd840b081226848f6895c866707d484a81c707ba412c199898e9bdf36346c58feb1bbe0c426f3c0fd0c6618940fa80a51bce26d470189351bde47041eb83110d9a37e2701ce05080e03f4319862d03ee07e400b801d1c0603cc75f4e039bce03f470196791c0b101c4da80fd0c4a07dc0fc81f51c0a37e417295ab2d8646fa702cde701fa380e18d893507ae37ba6ffcf11071537f627690109bf309e484e8275217509e613e8279212937be0528d5f1269379e07e89b51bc30bfc6ed80fd001e005c0468de107fe10a403f8d511a9e46a26f0c0fd0635377e1ff84292351376e0fb90a503ea42540078017047602347c84dd7880e0bb249ac987015a24d23a8c7511835374e2808ae69ba30ba426e82e2823304643f6c7ed0bf52b961268ae49b9f482c44c4dcbabda07626e3c5c10896479c2d3853e9b7f1dbc2dd884c9b6f0fbc17d9175285d36ce20693509b57177c2818da988ba13ea6d0d3930fed305e1f783c311ea23ec47e87f91016217c0e28ed702021072359c2630d652f661f883ed19be3c24636470b982e1c2c6678bd92b724cca385c70b0afa33626cec3dd15253666799850529e9365617d96129843103407581e2982f03145ec8cc322be310c6ca870b19b2305c5d685d9014a2b442828d9919be0fc4b2a885d10fa30826ccc5050bb24f3c069958b184136565ec8cc3018a2b44180915f1885305e8af8c17018a2b4260bcc4317b2330c53fc30107825122385cbd91986171c6b98cdf182e337453f8ad107e227e438582fb060231b462183e122ba02dc06481cd1b0e2eb46c8cd771e65361e2068be88e17305c66e8bd9198635cc66f8a7f15a20fc43e4885522d23ccc5d685ef0e1535de1e28f00956b0bcc93c4a7f8b8e29fcaa18cde94ff171c5ec8cc3156a35dc66a8a7f175a35ee287938c9aef171c69c4ab58c0a17bc2f58ab49ae71ec452d4d6d8bd635a63db86049a7317ac69c4d418b6a200eb5b8803083d2f665ec85c70b9a33642be8cce97b335b46b98cd90a0a35a45d68d7319b217748e880a51842226444e916911e21fa46a08d69175a1ecc66f8c0317b256746214d738f7a35066b483d71a8233642e394bd039a35cc5688bad13f2035c80d92a700e2286c0338073216241ec7d090dd030a020403f93849ae735a45d683d7267e539c66f843918d935066a085051ad935066b48bad0bba0f5c610889922d249546368d4129ce2b426a0cd69175a4954636840101ae5adc7328d4119bd35be15987a49adb551c5684d6993f235746b441a5870e06926aec3d70b8e52ec6ae81cc9ad3336420183d713f215f46678d650be615dc66a4d65a2e2579c2d64c218bf615f46108cce9ac3148c0c785688e9f1d443a782829abb5d3450d8df28f0f0a043c34d59878a54b26a6c3c3015a51c4b624d4587ca174c0b59588984316e45a485b719ba0f942bb8cd52e2253a46108cc28de7096c17191a70de60a726a0c2eb19a934fe2f6973c99a717b43da84050f49308628d8cd319ba1edc2e5871d19b214f42c08c209a6f0f0c7178a6899a7334c69b8b489a7b1fe447391849a6f300c1e284150a361d941c485c90a8205341a296030ff2215c53495c108360e2c66f8bad07d20fb417e8777036e31b48c38c4299df1504aff853c99a71734669470b8b8e181469b85c70c06142c665808122be310c30284ff0bca39a46368d3f191e34f43858bad07fa035c6cf830119dd1c2e2e386030a16332c040915f188613fc4fc840d112e4d4438580d319860c043ea4d3f9dc615fc6674d3d999e171c3028c4319de0c043db8cdd0b761c1c9f04d3b8dae3aca69cc50f0c0534de3d88cde99df1ef46614cd38a3606d44fc87650ebe45bc29e8cd319be1ddc2f885b10ad2159403b846f23fa02849e74cd38a3606d41e2877d082a27e43ca83f10f7e106c2f5891f10aa15a46ec8077175a11bc9c68ea7093a285c00293589843112c6654c1b8be21e8255acbad19aa061455a4c178f6e55148e084d30c1130561f88bf5877e5b9a5f4c5ef26a200440f34bd99dae47b4a79955c956b17a41fe81d9100a1fe455a8ccf0ae6587c66a8b49157b17ac7044ab58bd20ff40ec916910aa2ad44bd8cdc956b17a41fe81d922d22154a7483bd07c6310c20b82fd180529fe3de8cc30f6e337453dc3c51e0929c63fc88e72c0646343c14a5b8b8e556a52ac5110c111b9e1ba8eee8d5b00b411d80570dce1ab214cc28b05320eea521c5ed01f128ee3c785950b3a1e948d48528946f08fc9774a2d805e123402b95bc944709e40584a1b813601140084a17a2e227461ce81ce937f0f8c74c871b23b6))) (q (ReplayFast.packedGroup 6 0x24624b2c96f010a254c4b28a6c934317ac6a84965882a02441c183c3001e00844cf817306961c041a687651c263d647ad83e923510d2e20a809103f607d41ab839d12ca10541a58090933f105404885bf0bd60f0c00b85c10a361c948b78d3d0ad205348fe88571a6e273c12789fe93031c045d5496f810a254c20a80910e8e1d6c536834b94e60fc44818e0306965cb451f49658f620baa042d565010924be3678e84925352fc4e3490f8a1e390a042c415012218b431b808507061d52042c4150122008400b83830342254c48783db010a27ec52b8a770e6e57a2042c415012224a4481808514b9240e1f8896e810b17bc4ff89a1030e2464a62807f010a15cc4978a331206291a48cc1fb03ea2462494c1fb03ea38144b78a5d13fe26040c385e32e5624660a6815706ae1c94523490f882a02440108017070606844a983c31232243c72d8e0512ca26ec4d089291301259620d885511e236d4782896492530bf47a7490f801e005c04689b1121e27ec4cf8f8b1251243e1f883c30b7e106c42a88f11b6a26a46a6890e936329dc4ff89bb125e0facb468ed292df0f0c0fd81f50b7e384c9518d3692331054048838312a60f0c52b89f314ba26c42df83eb2d1635344b78e5b1231397e2e192ac9cb717bca9b4e598b6e107a72bc96d083939562ee8dca9c974b3c2e094da9c8f1fe4ad34df99bf23fc413cc2791fd209dc7f54a25944a0e4cb6e4e3b863e5b72716c2751d39388e2ee92569c4316dca994e13ac66106a4ebc1b713ad380e1e1961d2c3d376e76b96812ab92eae0a6972c82db07ec0fa816d06ad296e2ed879a940f569c4a949f1815a07024edc5b71709275e3bb8411235125b642e887d083d252e2e98e3a928b284c7158922922b1774a17490d830641ea482c8f5297d240e28892ce91ff122ca04472d83f207ec1ea95252a460eea383c6cb07c6549237dc40307b246a22cdc6330c5a189431b933681e7024407985258f7a543a0f6c511256d03ce04887bd01e617bcb9e40f3812207b4214801701221c1c007801d03da0f5c068808d0a4a1bec0798baa8a4b0244199c7bd2e7d07b6383809103ee003c0fc8017004207ec0fa801d070a07b406883330b2e16542cd859d0776100c200819b2e021cb42b484230ec249cc29289048e5b02440fc83330b3a07ec2cd83bb08061004b808707001e00740f680d1002e1bec2118525811a2eaa199c707001e00740f680d1004205c4319862512961b3404887bd070a18b40fc80170c6e07ec0fa94d92a8618140d087550b4616941dd91f12dc2100439690551c260cca0f6c0910f7a18241c2862d001e07e400b80210c6e07ec0da85c7297a149452d94d9099e168c2f78755034238641dd91f12dc2023c200872d03da331c83b472d8d12280a383c0910f7a0f540fc81fb03ea18242e186050b4616941dd84232a4a134c14e46fb81221ef44a5890d11fe240a048ca13001e008438386fb02ee38e400780210df605dc312863712961cb44f18707012224544eb815b03a6376a37dce2d0e0e171caa183c5012229cc4eb8f052b82294442a85eb0df51c1e716894b0c4a003c010863702e2281c39689e30e0e056c0aa89448e0f005c01090570e0e276c3d889a51c8e066c4f88e5912d9281e2e095431c5a254c5398c1513c5275e4f183bf0b8e550c4918e2112ee29cca6b89c705e647aa49dc3a50399024649d80fd0122266249dc93b1383170c2f791fa92c3142c96b493b9426252c50387b101fa18b40fb800f03f2005c010801d1276170c96b80f32dc2142c90889c102ee275c0e6915f073a0bb4711493b92762582503ca070a4a17bc2f685c729b2252c07e8a131276278a292c5c729b206d400780210c6e5354303817722fe14940e683a5098a16c2503d565129629b44a989e31c06284a4ebc021001e05c44a586250c6e1cb44eb86190a1611624ebca0713b6275a6a8c6330c5a3542723c017004217bc77c4d518f4a35443d040918c5a18940fb800f002e07d404886a11c65390e2e1950a9c7b1da4719d0931f1a42ac11d909a9c5f152c86e4e2d929629b2715c3011369388e4da8a731cd2271a710d519136929161e295c093cf1704aa148ff9252246447f85bf2e520ff41fa892f134a243a4edca45128a305452349cf8f623ba24e0c5eb002e0084a889747123d24ee0108017033a07dc1df8e05083621548b488f1139e25bc52e955d1dae5a2c6e286cf01a627cc3978a57235a246449d89c0939f0efc782897692c3273c4b089e714f6276a70fc701067d38161f783f11301380e60a8a729bdf0c7cb4f4de183ee07ec20481970e9a0dfa6edca6d0e0e376c6f089811bcf0fc45124de183ee417c00b80210f6226940cd8965208a061c1b0896f0e8e41926edc3ef1449354620786e2944b38548c18948934f1704300494b8f6e17144a583e52a8a3da4304494b93c6003c01081711aa2252c51289a7147d28961e48a25222a15cc3fb91690f6e1714a6c954312325adc52e4a258f6e17142bf857329b218242888a24934f1edc2e2871d0a82376cb9a494b8f6e17144d389450ae653644a54ddb8f6e376a6efc50b0c01376e65b871d099a150a6a8c5c50f6e37544bb49a78f6e171400780210e3a560c0b888d293231edca86498f8e3a45ba4c5c3c92db5261e2b285670e5e05f495849378be2) (q (ReplayFast.packedGroup 6 0x1be47fa9447023a218c7149411219d1be611c84ed21ee19dc03282ef03fa02949108275219e12b44ca880f0dca089415493f10df126560198df1132a43ca095c677047204ac0928ff5203209d401986bc9cff13b427a90e5024a4062739d34924da08e4737c56b0d12303a736c06d1cd312840474a37822221c60289297146d0a9e3478473219e0a9c86d84b1025e21c485793a321ee19a4a09803f20b22184431927526ba13d483c9019059a1b9a438c669047a42840209455283643cc83c935d10e206a48ec90590d4e0d3c7fa828f28310a9e23984a521ca0a9c857866b047a4284733d455012e43cc01390fa854f4e8c34590f7054e13c480c4e658cd24af49b788b120b249d46aa935d20f139560d681ab20b2286c83c4e4f8b42167c92d94fd2cf9393628d95b29c570f94afb49d183ca078c2ca89d09c0b003400481a086db0dd41b6814a9bff091c8114de18786215442b91690ff2455c0d481c28533000c14c4dd7877e3c126e0c003291536660db93269b2b18ec9944d6f89125dc26b0c5c12a7928de02b8a36931f172c4c74d55807e506a5d5c5f31ac10ce62e796de840b0ce410243b787520eda479c07311e52d263858b48934b1ec44d24a97874a3c8a53bc6c31e0529ae252922694bb000c7434a5780063552523c0031d1528ce0018ea894230fcc8be4281878e0a0210fc3d1230907be0f7821e940f579c9af49ff8eea53ba1adc77106b513de2ef84f6911f0f7444743b187624a022c7c3bf0b1d27ee1e8956893e7000caf749e3800640a24eec0331d7527360019452938717d48e3463980062a5a1dbc3b70c7125be2f8874f0f49257e4e1895f12de457c6048c2317c627161e08f04938716d460e896f0a3624e42d983e51377470438e89a9a496136429e496f8b722c724afc5b512be3072196c32d0dfd25962838c1292bf5c4449c401f8f5e35bc00f495d87ca467c36580cf1e7a522476349458f5653a249fc3e51ed6551249ec3ef1b4922962a184d9129521fe42a894885d710143d982ea906b0fb42c2858709f220d443f838f114924e62db8c2c926b0dd4176492983ee271248cc3e30d965412480c7752e092356a1688568f23103c1dd461587c21852396c6d721f11c1e019926724dd1bee177838a8dc32404af09017056240320fdc64b0d5900860fb81f5004242c48518239218500860fa81f70ed249ca00bc7b907b21dd40fc81fb002e39fc1dd401787fe1bec00b802112ee27e40cd890c8b37265c99b413f924604fc396416d863e5c6a09fc59b027e05b48af8e2a82db04fc8e080a511aa265c37083c10e0e04fc46a841102da2592383c13f2382029446a83e91b32457c4af46e187d2107442a91690dc20fa44b746e190b61fa442a88f1081a104449489a8827f254c09f81f90eea1b843c8840d03f606dc1dd83e3062203f41de859b0e0e16e449f8919038a24ce3fc889b083d24662dc893d0a0a0fac2ec92508f23254c396859b0f2225044bb47918e5a166c07e813f0e0e07e40fa80a5015a1e44481c3c307de177477f841d02064eea396c13f14251b8609f8a13138e0fb42cd86e10eea265c09f80fd0e0e271c39689330b7207e40fa89031a9a02943c8c95f07c62462396c0fd2e0207e40fd85dd01aa36dc6e0900f20360ef41dd8703062d1b8607e813f132e1c1c319862d002e00744a980f50dc64f3c3968d43233e4dfc38f86e08e5b03f4007801d062e034449c46e1827e166c07e87071426278c51f83c3128a057cba0459b932e166a09fc13f11aa10044e386fb027e235407e84012e0218cc31684050dc207dc4bb80d5201a405c1589651203504fe09f87750e5a03f4007801d01a20f6420091a91b1624d43dc87908e5b1004184872c827f265c319862d0c4a18dc99b86fb12ee1bec09f8405138e18cc31686e101fa5c040fb891501aa201480690170ff2254c15895952ca2350c4da413f8f721dd41ec91a901fa1becb80800f002e1e4409f970312b926c61e1974093571414b0949a994d627342828d94927f24fcac889aa927b24f405689a893430fc4b1b494587e20fb44e6470785de1c1c4a2499f880e0dfa4cbc89301e525ce0fb81f91bad25be79989768df706dc3ba86fa927307dc7f595e1127105b646a840302da284c17d8a730bb6141446a840913f217ec451885f22a505b646a8403142623541f285b5147e102438e816d0b1616241f482fb071627e44f18857233e0c7cb8989b492cb10344e349198d960a92381c4270e060bbc48c8923142625dc2ee891d81ae37fa48cc3e905de25cc508891d049a27741df949e92070f0c20e885510ae45a43fc81c50b0a16e44b989c3285e2472381c7030616109c1f482ef22be254c50983c3083a21548b489c724aa25da381c30b084e0bbc8af89531426104453983c307d23ea44e3461b83ee07d471e434d83ee07e40fd8e4d2162393ca49434b8e0a1c0c30d409192a616e44f181f7001e00840fa809102aa262c9188171208e41241f7823912b905ce1f78e548123278c4a98de1012230542bb8a5c8123378420489e312a610540fb81fb0e92275c1bf83e702fa024442b87f9140d02462dc83c303ea106c1c5839305de1c343f981550aee594c0d78245132d02164b2872f010a254c536841501220e0c0078021133e05cc1a58701069a1d94a0f89031342) (ReplayFast.packedGroup 6 0xb72095c02b214200a480c803700ce013c0494053806e00ac850865f094215b49d0851b06d500de1588f9e805700a480c822321da416401b802b034e43cc02988b3242e580426c8ff480a73e7c87682470256014c86d412b806642bc87682470d1604c4095868b05be4c3a0d3cf9f006642bc8768247006e37c490b88b300a6436c3458131280a069c332907921ee0dd4a00413188e64b6a029c487290900ae01990af21da091c01592171166014c24090da80a701c4a1c402b848e0892014c02b00523e7c25084ab04f500a601584730052428411190ed00a63a8c1bb813082574d4c87b402b8052428401990af044643b41239059006e04ac8798df1242e22cc11190ed0056120632086690d250dde11190ed005242841239059006e37c440a87dd093625fa095c0292142088c87682470c8213640958ff48057481486d402981a641641bb803100563fd47cf8029215e0abc24090db09de133c87240298cbe013c73b802886ef197c0278e7705623e7c24c802980d600a41bb8ec089330ac47cf80d3044643b485782af1bf6206c3f0848121b613bc87284cd099e43cc7fa81010132288a240c22321da42bc12082ef04421a0c1738bf086ef436c34282ca8447088c80c865105623e7c4c684ad268e0dda182d019131a436c32884ad06090dde87b84f521b50c169a382cb89ea43da158c1ad20b109ee86d827589de4392111c2232142416412c804f095a516c4c690db095a194473f934721ed088e82c827521ca12a40d68f9f0086088a13ad05904ea42bc0d68f9f131a498470090da84eb00cc13a90c0821b00cc86081251f3e08ec086848101fa047c02884ed1fea1f6c87b921705a64fc410090f2821b00cc860810521da04947cf823b00ae125c086849f21b609ec2a4929d10ee208c3ef8e252f0e0aa49898ff484f700cc860810521da04947cf823b035641e424b827b20b2050402b8e771cf60ac43ec97871fea395446492bf034210248d442b18066430408290ed024a3e7c11d810d093e436c0d593c320f109ee01990c1020a43b413ac12504b306b47cf410d820a43b401990c1024a3e7c11d84971556264c0868e551fe904960338123282104160828ff5024a3e7c24a80670066430408f8049047a19ac32086951162511c73490da824b04147fa80332182047c26c90f3047a19040698e751cf200b424c8eab059622cc45882a9242e1b94455820304f609c4a5084ed21b601cc95c410581a600cc73a8e79020a3e7c02b8499021a51cc12c41058066430402188e0806700cc86d81051f3e09d4867898d21da049480c89bd21ee0ac418280fd023a249c7fa430584ea433c0828f9f0066436c13cc0431cd904960828f9f0066436c13a90cf131a43b409290e504720abc6fd8985021220747fa883b09b20c1413b90f2824b04147cf803321b609d4867898d21da19ac3208239024a4b9c80c4125820a3e7c01990db04ea433c02184a100da0494047427584f209d4872427984f240640828f9f0066436c11c837721ee526423984a7286243b21bbc279203204147cf803321b608e4338837724423fd401e811d281643b42538e7286ef00cc86d81051f3e01b4239848b242643b213ac279203200ec0828f9f0066436c11c945714d643b487b82751156485c459848f26a909d613b827521e6134c7fa4279820a3e7c01d803321b601b413c90e51d1a4ce48764279820a3e7c13c8ff500ba00cc86d823914d643dc977881b242e37c426990f284f3193411c812b84ea040404c8706821729ac87b41058216433c248827921da042c867864d005a015c01990db047227747fa81052032515c872811114590416082812a84f3042c867864d00ae00cc86d866b0926287c13c919321e60aa4a5990f6821700b402b803321b608e408590ed0c82128c9778dfb21ee4064a4c8473093a0ddc87244a3805a206c90b8225ac0237c4098cff509b243ca085c02d00ae00cc86d8239093e042c0989019055e25fc3ed87d9242e1b946f8822521e6183426c94451fe904c601990db28ae52648728a3721ed042e24b810b21c904ae11c864d025637c409890f284f308e4335849309ce1b94743413189a628b4872412b902a1f74248897e821700cc86d9457094619f4177898d0ca2133c098921500121da428984692a961162019c10b006612147cf4033821600cc23b90ce8067042c019812b04f100ce085803304f311f48724033821611cc33b806504720bbc0fe84cd099e43cc7fa8279040200cc35e880f20321b94977822521ee0aa407b80f90a261ec46c4410b8f8a042c7cf86f921ca12bc095809482171f1433b8065005a236c87287731fea277408587e70c8e21c415490f327e243da46dc02d0f8a19dc032823909da044487b80510cf21f6c3ec92170dca37c411290f305524c3a3b9c239099e433c3b988631c511dce33b80650dca4bbc112877321ee0aa480c80f90242026c07b940300de4bf23e2c06521da190474288db1f3e00b41bb89dd0f8a439246dd0ed1d0a19dc37c90e51bfe236a742c48321d9236e87684830f8b3fd433b806504723a147cf8e870dca236c27390190552048404d80f500de1f1483c4e878c824bfa742c64104724f244cac6e5288e37ec80c46f98cee08e427790190df243b43208e951bfe22c4a238ff48df308e4277901900ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c11e8f9f28aa428201bc027218201448768e771cf604f49d190a104923e7a013c05121da39dc73d824b0482091c7cf90af214201045518234802701448768029219e004c860824b0482091c7cf90af2142009c7fa8e5d1186406493090f6804f025c87d805121da00a48678e771cf60a5c11a90f70cca009a009c02b005201448768013215e090c01b4013805600a402890ed002642841248037854e3e7a009c029219e0144876863f1cee004c94690f70cca2734023930d1fe9004e73b8e7b0026002403880792032436ca288053050a00da029d451041a08441a1861d0c3e0b141188267117900ae01490cf00a243b431f805d1f3e00bc029824b218200ac6e1413d8cb20a44b18820f001600241a4834326ca0b143138267117a08ba029c0530052433c02e8f9f005e04360288db121d9014e01490cf00a243b431f92cb0d2e436c02890ed0cd6014a015c051005643b202ec05d00a243b408690db0cd200a48678e6f2b9a4dbc82c405d80ba42bc02890ed027a42844329059048e43049d190f7021a436c3348029219e2184431927526ba13d483c9387203104f6086805d215e00a40208097287a219434485430c3215ac681412580a243b401490cf007a00fc0208ff520b242842968e2c821b017402941078656559a02ec05121da00a4867866b020e428402e82411cce430202ec10d21e601448768029219e18fc08390a128aa430402e90db0216439433584d31fea00d4a04410b80a243b43358029219e18fc74a88b11d2226547fa405d820e428408690f328aa430402e81252031017601490cf00a243b431f8e8d00ba43948c9810a824b041c850810d21e65154860805121da19ac01490cf0c7e526487b919300025022086c10721420144876866b0052433c31f8695116647643538ff5021a436c02890ed0052433c80a8aaf0252047487290c11d1a4062086c029219e0144876866b0c7e1a5445991d90d4e3fd445886e51c4a511c4ca9019218203640948aaa820f0144876823d020e22cc08641078052433c01d8051020e43b2086c0291b76433a083d1d91b350416b89884522f5027e037809f050d03fe9d190f680a31da487f4029805201447cf80ff21da12b409e80ff21da01447cf8105218204941824105805203fc8768033020903fe0d380ff21b60874850810710ea22dc32084730cd21a42083c21d214201447cf81a70956439423980ff21b619a4014935d09de41e480c8d55024604748608dff1fe903fe0288f9f131a12840d390ec80a300a402890ed01fe0416a3590a081ff014487680ff262e436a07fc05121da03fc122823b218242bc992867f2032390413a40ff837e03fc8578051260e43b207fc02900a243b42428651009a39dc73d81ab0cee41e408290e5099e12a426684c31fea116487985390c8e080413e880f0d5a1e74372835901fa03fc712901905520784143410580a243b40d5907909de4064037810c80a304148728051043a4282028c051215e077c86d84ef203201c41018a4b218104160d38107005101460d3844d0052014402590a080a301443ee88b7048619ac0d38473280901460d3847300fa00a410e90a100a20414083c1ab20f20504026844b099e132c8bf925e820b4394082810683bf01e40ef421d826200a2101c203251a43da101c1df21b606fc0fb8029009a0504aaa8375045e1b4c27a901883bf069c2398e77093a43940ef90f70cca080c8608dc1214209240169405116e1f7441b9019059a513a101c1df0d160bbc0fb8029009a06ac83c81412aaa0dd4012823724021b4cad041df8d1600a40d590792aaa0dd47078237280245c20d3c029034e04c485041bf835641e20d3c1a7215e06fc7cf8029009a06ac83c91d72aaa48d403a83750c3a488c22c85f30a6a5dea0d3c033218206fc7cf8057005a069c014853b21f618f4347849b292e089c45983590ed6485c21693eb040506fe0148865268242bc033806d0066406486d90c1299609d20d3c02902624284124823d1f3e04f643290ae8263197c025402b8cd200ac86d4037918a0b2a015c66b0cca42bc87b8079251900a682c82590056428409590db044643b433480370c824be411190ed0cd2010c01490c126ba41e4a1e941b0956048c30890e48257010c250979c80a748148574037808600a4860822321da11cc241849521b64394036821c805700a4860822321da00ac241849521b62224872402b8052430401b90db11121284015403780524304a2a90f30cbe010c1098331042209a411190ed0c764164334809721f614bc30b9370805700a486094550086197c1098ee728ea172427187252c6900a611190ed0052406401b805321b600ac2a4812b0956439409890af24c23802098c48304824ebc94e402b80a600dc01590a1009e00a480c8223025612ac872813121da436c241866920b204f483c806310ea22dc9b88161812e43ea09ed0ed027a506a04fc0f503be027a09ec09710d643ec857852f04823072098c22321da00dc09584ab21ca014c86d84830cd200a480c80670056428432f804f20b2149c04b8211042643ec13483310c7a1a4445988b1116a1fbc46692751076183c38780630dde1bb483c941b01fa04747fa803110d642bc1208819026204f40df8160826339d473c928f060e0aa41f683c50dce42bc15584eb09d2) (ReplayFast.packedGroup 6 0x806007875883f3003c37441f7801e1b620fac00f0da5078600789fe827f003c2d6413d801e14a2097c00f08fd0436007846e8217003c1d940ff801e0a0a012c00f004903ce14c821080430184985400f9332003c01040af8dae3aba042c909047e091480e4053835206b47c14051877e268200bc7471e51003e0798017001e01444cc830d138e18cc31686e3015e03fc36b87a314e5005e0078051061e189431980170d9a26d418689c70c5a1b8c0fa812f024604a4029808501e6042c278914f04fa443a085d03d04fa4092079c42d00a102160078129024601440428fe31b063604215842723510216319862d001e014418686e3138e0c3c4da8625002e1b3409781230252014c06f84f112ee3ffc6d78dad080610ac8d4405383ee07d484c805304fa3f847fe82b91ff1014e8a6911d057240ea00bc01700a318cc31686250c6e01442cd8a1305de014c04289c707da03ca042c0530bb2014450982ef0c6618b40fb81f91332078404282ed0dbe03cc1f793cf12ed03ce4a985b907861764ba0841d24a2053442b84ff0a021fe451481c5014a5aacb0f8a3e810b254c1e183e9081e103420e8a7310aa215c8b488f10ff2042ca9d405380a255d4007405180a21da40428a6500a229b450982ef00a6254c2db85d9078a1d941c5885710ba5d3c3fc887d147e070c2fd814d0a023b2c5144053810a29944cc81e1027e29b4509800f05de18cc31281f703ea4f3c8af8053201625dc36689b5025e04a44e5974b09de0434530408580a21ec409f4051827e2664509800f0c6618b4312863701e61a840289337010a17b42e385110c0d0146509813f0c5a18944cc80f3027a1a8453683c5001e0bbc2ec85b700a2494435a84ff0402254c06285d12e96138c25685a101fe354209ec3e907d604f44fc42018b6e0f1420e8b852e825d3c380814d040504fe4cc8a1314da0f14177862d0c4a29cc1f8820114ca1efc2db813f12a65d0420e80f3170a0534ba786a10e02080e7658a3e827f08043df8a652dc226645368a13001e0bbc8af8313027e25dc4e581e121f213c480d4201942629ccb70899914da0f1400780852a320c4c09f89772d1607844b989f883c3003c0fb81f50246077e71e8e26837f0f944a241a7a4ae45ac8a941618e3a59c209fc1f703f203ac775413da4b21d2477b8928824b0eac2d287a6821b18b4110410b932e18cc31686250c6e25dc99b895322ae587c8ac854f147e05344c78a5081e707dc0fa80f281ff07d40fb80918ec20242079d0a321de08f485840af83ee07d4891910f04763f6a048cf0f0d36440c121910c80bb01fc3ea401d8bba36da007c13f14da003c1e883cf12a6457c4da400f827e003c532801d142602148af831b003b003c0578a64801f0244509800f036a0f5c00e8423235100762168e82801f0244509813f14da16dc49182ef03f207d44a980f3001e0c244cc89c7003a029415286b5069a1e1410c88e513f245a41ff891500ba25da00ecd790ffa1fa44d5400f92a6248c007801d01a226d40568d8b1b1a46a42138ff681e702442148a12812304fc53685b712460bbc72b84150bee29b4319862d0c4a0fa41f583ed07e20fbc4fc89c714e625dc1888777036e5b34352809107c206d43df877713ae1c0c8d4405d885a0172057c38701e501760fb800f036e46a42d18ed11466079c11d941b1afd014e0fb81f50c36389a028c5b71ab1011e2068900806f20ac01b403988761da48618fa1047e42c201bc5cd08de45ba019c547239d00ae3dc83d90f9500a62e78792804f5484ab587a08027081c439400180a243b401490cf091e00047cf8029219e00bc086801300a21a648764001802600ac02890ed004e430401b90af0066428400090e5094a436c01c88df02c100e6015800121ca129486d805121da00dc857866b004e43040098029219e22c40238995006a3fd2000c00121e6009c8608037215e00cc850804103ea0144876866b002600a48678e9102163a347fa90db2032047404d8215053601b496184db111d000602890ed006e42bc33580272182004c0158029219e18fc34a975f116622c480c91d900ce1a9c7fa9447023a026c86d84a521ca49a400093210cdd00de01390c1002600ac02890ed0052433c73b806b006e198c33490db094a4394092803921e63d1c8508ec10cba43ec9e98d6e80730144876802b006e19a486d84a521ca004c01490cf0d3222cc8ec93bf1fea35d471490a0806f00a4867801300a243b401c8036808f00a4867805121da18fc45991d9088e149c4589275002600ac25290db17e638d49ae90fb20b241e405781410f9e428201cc0130052433c02890ed0c7e00ec85086951166476401c905929125dbc87d4027802600a4867805121da18fc01390e5008e1a5447f8e91116600e401d8ff523b24164850828f08860d5429590fa808f0144876866b0cca03fc8574027802600ac02890ed0052009c86740378c7e5022013c12f094a399486d4013802643cc01b80271f3d00de01b90af00a243b473b8e7b04960924860813d2141009e015805121da00a401390a1048e0a9c8604027802643cc01b90af00d6009c87b8e771cf61964020920d04263b04551828b0d16436c4f988bd09ea3bbc16d9018806f01448768243047a09047cf90a128aa4302013c05121da009c8608037215e)) (q (ReplayFast.packedGroup 6 0x1cc21146478be604bc0f5444391aa25221c8c44314ce25541c886468eb315f42bb8a388e9f02e4065802487230e4453785770b020f94925871d0b9a47043a7967114a51d3e26c94f1144d1d26225850d2e72137a294c74f2ae112062e68195025e0434294439187221202338c57d0aee29241758a388903191c77185b70efa1dbc21b8435090216042bb86710e92260c4f68a3514be06cc2ee83cb110a239421387828e930bac3d989711cfa0e142ee836b13ea201492b46718ce21d22240c4810efa16042bb874914a617d404e87470a3618ce31985648e9328d404e8a5e89033b8c2db876f086e10d42408983143a27b40d985dd07de221443f4481890216dc3b78437086a1d640d985dd110a21543a447598aee25c23a4c577148a2832240c5b70ede24dc0be85d912f212041f78a148dd30f142db88eb1c410e461c8857714a519ae36b967a872316042be83911481191e2be8a408723176c2db876f086e10d41c881b307fa2214426889911ea201432385fa87231df41c883f707e21ba433589688dd3566404e89ee87230e4437489788723146c2e685db0b6e1df43b78437086a1d2442a885711e22214473879907221e0c39787010a8205ac3ac967112d51d6628d85f32cca0eb4753812e8e933b8c3a4809d13a62524502409d8be63b8c28d85cd036a1d3c8b781cd0a7e072c390839d074a114c29981e7013a04ba3a7c5f30a3605940b583ad1d4e04bc012846308450eb62f9851b0b9a06d40f29171142e04bc1d693588e93258c4a489688c8f191c3cd470787e22522381c12f2cc91be613d81e68deb29641758a188ddb1b3c17d838e8dd317cc2cd46d98a46063c0b193ac89ab1dd428d871d09aa492a369ca3914121af62f8801e8d5b1ee43d58a1c8d4f1eac53a46a593a21a6607380e300491a5ea438898869b10340fa81e2831b1a5420485cd03c645c40c685a1044a0d3431e469581ce564a348c701233d19c62fa859a8cdf16b49e7463d821a4cca316c7bf022516b6073862c8b370f5c201823089d7110c53344cb84320da224cd2fd238255c413d93ce888712642b984428933132c5294443888613ac24c8a1d13ce2822221c4991482166c2218a35099615e452f459b8bda537a24cc63d0b361ef424c85ef044e53544a344998b5a110c33792b709fe0ff424c850f124916b63de859b0996253411389710c120ff427f84992a1e246a2cdc63d0996110c2cd85ad1441166e26584430f7a5c44a6a85ef0b3619c2335c38512cd166e30484ff0b36543c33585bf1255166e1fe80fd0cd616fc2cd466b8362132c221866b0ce325c4337c57912d519ae3b884cb086e10d42f483fd109a2014b5b8d93123510ae3db8dd4872f10dc21984350932035c2f3839708551976aae864789e23b5a265c4eb09962852320c4bf01fd132e3de84ca8c7f580c2df93d8899717ac21890d10c0a132c304463d89d6285231bc5c50f761812319d3cf2932270a316c0e3021a38e2312c8e70ff2580c4c091788c3717ac97646178e52467a308c5ed0f6223a2275c4eb0b86143c96b8443145615e4529460f800a16c2306c7b71a8513ae492860d12f217bc0db85c3088628ac21a9543255a181453a857f0af213fc3db91991482294c0028a6f1392146c2758db3112e16c44aa80ed0986043429f460d888628ac1f78503093113ae2df84ea8b5b15fc2bc8a388b3712644be423787c2457405b81cd019208da2c7c5c51ad1126606b84988adb0f0c9b18e448887142c221452d830e163a294c4532af9110e2218e5f12f10d5622583550e023b6cb9c86b51a92496a27ac2fb24f113ae1f883c51a6e260470944e98e021e1435a8eda89b717bc2e3860689571eec2e28dd4893310cc21a85e72412076a221c4430f6e3862221c50b08861822240c1b3086e10d42c9880d03b1110e53785e70f7a1ec42408955142a0f140d98437086a12646df84ab09b6128c0c284470886112c2d0891b018a479a26dc5c7122e144454992d707ba28e46eb89d889572854254c3ef1b21128e1f78dca8933215c52244818ede06cc21b84350b7e0f44442884d0fee215447288052c064454722878324ae0534380848109320614ae08a092e5a283224cd61103b20fbc50e4481835258444f68381140111fe2e3860288df170c6ef44478b8647ea221c5c712c110aea60888c884f1c04b3844238be654421ffc0d901ae2e6a1c7c0d907da14142ec883524a2107c1c7954911310fa60fa81ea87671c744528e2a872b0c1c2c3919886ef3914ae4917a86d710d421b884c86ab1724a0f9179029a23b4ae293a6869b08949f180a2862317bc10a81e684db0e54139826d26c60712183c3fb0a0a34ea182c3c11341007e20283d90b9e007a16ec3872e2205d2165ce0528790ae6172812305d90ace5728ca08563467c3df42ab87c2073a153c31f2a7d0a6e12d82ec8533152c86c4297852e05540ad8b58852f2cd40ab8c9c851f1bac9fa428b8dfe0a1e2cb9528806f0474aee400f801e00da015c00f0055007e007801e8507003c4b7427b801e286a13ac00f0de9099e007874e84b3003c1594249801e26fa11bc00f1b0d08d60078be88463003c6b24227801e3572112c00f1175030600780c08023003c0084223801e2302110c00f114d0876007882a842b003c409420d801e1f2a101c00f0ed9) (q (ReplayFast.packedGroup 6 0x142ca8e46ad8e8233dc1838bcb0f7a1ab23c2c1ab20f51d6676b94b702291d461ee84ea8e830c1c1138cf6860f0c1c695472786021c669278e58860f34b41838af31cb2228c42f802318450c1e1838cf68e07000c1ab467187e645ea2cdd1d51cb1164ea12885103410d961818be0860f34ac2c98d2d060e0d940d28af30bea1ddc2db8403036e58f4b5f92530ec2166c1ea825b06120e1c1dd831d29520cbcb038b6d184632c403f81552ca63dcc1238f788b3714145b68c5b1da602b43fe87e92b3a308a1b2c30715e634b41b285b71a5e176c611807f0a0a166c2fd82ef23a62274052962a8b370c1c2c98af31a5a16dc9f983850eca0e1c2ed87ed07ae474c2e8889f014a02e40e686710b360434957859f01de0d34ae19733099e1c42338c17702824ec4069811500fe308a1b2c67106120f545b691b311363962183c593060e06941b246f597ee46d418f8c192ca6087422a81fd0cc11af6a2f8c952dfa0cba1b2c5f52d7e1cbcb1e8c8119aa0e1c35e8cb10fee0c7c421836518450c1e1838d2c8da7176c2fd889b0ff21af665895a716d90c1e57985b719020c1c697467198b619c42ed8d2e872b14141ca459395e6164c35e8cf5179209341f78caf292a252235ecaf31a5a16dc5e597510b2633da353c3eb175113a627487828c7f0f1400e460b9282240c080810f1edd164e695860b17961a9c579863f07ae0e142c9463f8c7e34b42db8c5b16da0e141c38c2319aa3b5465846a795e6182c5e584010d4e096c1848d2d1a5e373c72c46a795e6182c5e586a71a5a177462d8c230a0a16dc2fd889d0fd25924ace46ad95e6308c03f83d71f420e14af28069121a3352353c6a71a5a34bc6088b6c8d4f34b42ee8af318b619c65b6958f282e4bc427f85070e021ad42be8d0b1db6347231fc7b329c9182e5798d2d179618fc640915f15e6245440487e918b60bd430591d28c7f32042db891516da20143fc8e45070e32c2305c0a51355164e2ee8c2319aa01fc1fa818324ae141406b9647101215f40a687e91a3a04542e692cc834b1ecc0d2422faabe08bc03a93b08aeb171421544eb8b8e52ec0e6804506231024188809b26a110deab8827b238110d62028f408867201440387c1108e5c52057c2f3015d10c6305925684470f7c35a878904450e5e3db8e0c828f051c1cb43bd87e20f04a5f82f322c50e5e03a81a087230fbc179947b24a90d761fe8771036645a4478835d10950dae9058854850716fc3fb88e51e4257f2133c1652cf9054609283c9083a215c3fc85bf170a35646bc96030d4602640a8834a84470d5c0fe969883c3210c41683eb05ee55320ebc6870e8107161338702824b10c4092863f148104960e28a6f044604920e2c4eb0bb20e441e8876f09d616e40d88437086a22140f087f7113223940a68d790bf645e43c280a509fe1c0435a8c00824b25e427585dd072216e40d88437086a0714092876f07a2164c427880111da45e48d78a40838b07143b78125824a29ba0e2c12509d617741c885b9036210dc21a884f11da075c0e2870122f229ba12cc17d126d075e1c881b109d617742dc8435086e164c40081d7024a05340f091590aee1bd20e2c39109d616e42ee8435086e06c42c9880d024a07141e183c907a228644f4838124ae27f20e2c543072206c421a843709d616e42ee884f11da04940e286b52bfa112c9a58a2f0a3615d452c41c5872213ac2dc85dd086a10dc0d8859310020714052963506d6226c2fd84ff245d075e09284eb0bba1e4c1c885b9036210dc21a8a790ede0f440f08593109e0dac0a6880111da226c0e291790f0a17ec0528701235e1ad427f8c01149104961de81d70a36172c1cb84310be210ccada82830f1e1c6412c8c1b0ea2049212cc25904ea1592141c5f1073a0e8c3d395af050510ce2f8851b0b961dd43c591db0e4e0e741d182832b5a1e9a218c79314e90e5e3c986a683af0e440eb843308620f0c1cb443383ae0fbc1cb443183ae0e5c27585dd072216e40d88437086a106c42a8857110a1fe40e181d70f261eac3b28a490a5e39c21cbc7930d59075e21990dd086243441c881d7078628543c9867109d5075e27585dd072216e40d88e81086a10dc2c9885f2b820e4427585b90bba10d421b81b11d02164c40081c5014a070c35e84a106d6226c2fd84ff101a075c27585dd072216e40d88e8106d6226c2fd83bd1ea20e5a0ebc13309d6177406981a903ad0e5e1cb82eb12211af61c884eb0b72177421a843703623a042c9885f077a350c3ac83cd2b8215243c984eb0d7a15ec3698a488d7b1e4c51a86bd14091d6627589af0af626b21cbc793072e24c21dec4eb0eb213ac2ee8793072216e40d88437086a5c443d0859310be20041de927714390ef638e85cb072213ac2dc87ab128a32dc1ce83bd038605342a185410cae167c3d287a70d5204f23d0c79314ea1eac7404397872213ac2dc81b10a0a0e5a3c9c4eb0b0228ac1c884eb0b7215dc3c988011c8a15f452989e514821e7639296708f270e4427585b9036210dc21a87710bb6164a3a0d1f108e201cc5f646ab8e961d0407f463f8afa13aa0f0c391036210dc21a863e83170f0c0c585e31b9504963bb87a7024a0e740f085b10d56476a3b9c51b0bea15a237cc4030be61be4708476d87c2030c0e84423838e05ac1d6827b027e) (ReplayFast.packedGroup 6 0x21fe4358dec90eb13fc2fd487187e2176c1e28dca90df15f4577486b91fa217c432c3f112f5218e2cb944090c315f45784851864a0dfa427c6c90d8603fa415c82b00490a36a8a828c819302dc064484d8d3a1a7c07f43e9881a0fa2363d6650d8e492a41dd5af14ed20de28d821d0d5620d622a973290570d7c9cd481d88c203fa363c6c70d821aaa064c0c9025d206e2cc80a290334814a4c91ba902700fc4a5480d877e093a195c32b12011a5e2ee86970bf51ff61e289a08fdf0ea4af3835e8fdb17cc206917103ce063c0fa47e784320d8a3f0c4630965108e367801685570f842e682ab084607323ebc5dd0fae24523efc7d91a86029a3ecc0a70f72046a2e9c0a702365c442e9971d23a2134c3dc8af30f9a182408947d5802a00240bb47cf8afa34823e6c57d1a391f26116899e8237046c0538af319ee1f245e583ef0f9e45a442a83ef0f6e350c6d28c5a8f93046c2ba80a68f8b142c22584b28deb08ac8d6413d8e3604f2369c5b92ea1147609e970e87671eac38d925d0f42362219cc3e50f563794b64820d0e260ce2124c7ab0e36092474c833984061d14b87411b9a562bcc3698cf70f8a046c62d8d2f16da0c161f885b91a99046e579850515e61b4c37a8cf70f8a0c1405391c1014a1f7462d8d2f1796595442a885b22d21fa4b0881ab02350c16579850515e6029c3698cf70f8a0f9437a8c5b1a5e176c1f883052caa16d442a8d1d11e253a46a2937f24960ce43cd86bf0b020ecc685816508965ccc501859f0a3a10340fa81eb01fe5a1c10a869d1312593c25a47c599ee2bcc36987c518b629fc5e547c5814e4bf420885f52d861eac70e925d1b125b248d287a18e7e080a133c51f04cd1dfe1f794948da734ac579850522be029c36585cf0efe589c6978b6d0b721b4a3bfcefb014d1cf61c18cd48e1b1b1c36080fe8deb1bd462d47058b7e305c6e2470398460bfc62d46f5860233da36ad5bb11ed1a6e184825b07aa386c14e865900965a6c2a146618d6a51f22a9c44f09c10f4e27f84e286cb154c6ca428dad361392142c285051a0eea053c0a71a5902ae1f783c52de21072053c0a700f62bcc183836507a602ac57983010fba1f54b2a434b8e7a1c143ec40ab98ba0d2c42a916901550f4e62d83c506020f4c42a9169134a1a9c3e743d3883a26943534365860e029c3e2807b15e60d9462d83d30cc2215c3fc8ed316d9198618087c91a5d0f4e2f781b703ee225c6d980d301da0c041c5885b0fd20f4c052863d196234bc6f38d1c87a7045c27f938c86cb2bcc62d83010f990d2e3e4830106c902ae1e98b8a814f2bcc183807b0f8a029c1a5866115e61f7c1e287dd01561072330c1b722be2db43ef85bf246219841f88383196519862df9231078a10745c288570e021fe4b01814d19620f6c42883250e050ec62f2967a815702ac42a434b80f62bcc3ef83070f8a01ec053834b07e20fac66b434b860e1f1403d80a722be0f1420e885711ce1fe442a88f1149e34bc66a8b6d0bca54ec3cd86d50b7e262cb0f91792bfa1cc4368864304171c3c46887a0815745a43ee87ce814f029c57987b10e8226940cf907b198e0204a8f40a7a2be103c2f687770b86096c57987b1134a526cabb873f04061d8436487df014e0fac5a285bf246232341ed8d990412596c15284c908aa0ec2053c40f0f62526c39f85ed2aee080c36487610db61a040eb872f134a1d048af83c5083a029c89c80ab0b7e16ec3bf8b61040244ea055c3c515e6107442b86c9134a1d043d8915f170a1c04055820b04123d341a5807f1f810d2e58c86f517fd02ae364870d05421984267834a814f0aa457982d3059e02540f5817d01562c642df80a68157105403f869b04120e22053c8570ff221544218b19181e2ffca95960301020da405380ab029e4e5c7e847df8606308a3eec3f107de2f323edc73d0fb322543d046a787de1a9a3eac85522d21f3e7998bca846f171c11b47cd8f625b3486147cba97e3482168c08105a11f1603d830719021f145798f0710aa23c4a5f8d2e8f8b2bcc17d83ed078a1d0468580d90102140ca2e44db87b60c64151434b8f62136c5b64125824a0d2a0f7c12503dd1f0e09287cc800f049400347a1824a22423c9c1250f851e2e0928c988d5b0fbc1f68b968c0f0f84275407b8d5a01ec67b43d3ad6e317208ac59f269501ee1838b6d00f6170c57983d10f7a04541e9850b0e8218045e58d2f2d6e20143fc8dbd1c9e34721e9caf3022a1ef420085bf0c0e2f2c6978d0b07fa17a4b5b80d70102140c6cf880505de1fe41e98e451961181e57987bd179610042f68cd32d821cbc6858cd50bce035c04085030862589465882ef07a504563de85c30bde37cc06994d529ca181c27f850b1a3a342c62d8dbd010202b408a407b96da01ec18346b1a4aa320203dcaf30f4201ec07b80f914062f2c06b8385033e1e2c803407b95e61e843de85c30bda492466996c10e824b64340950729f24c3c35886af00f61e4c6bc407b81ee2bcc05280ad0146139462d96c1080a1ddc1ea82a5004e0254b4d804f00f64c0c43747a18f7a170c57985ef1be65d341c3955b00de535430380f501f2280c0ba850b00164154047829701023e723c9c7f722d22f2c2f3942f24ae31aa3c5c18319a910860aa81571951045621081148f13055cb9547418b86)))) (q (q (ReplayFast.packedGroup 6 0x1cac04f80470e2e48ec10182090e460ac434f938a8563011c04f923b0e2e080c39182090e8e1ddc207879504b60f6c13485490bee141428990990d920a7c16780011cc2438c85486eb0cea1cec46c9217040a4cac827409f813e057c56d409f813e081e02384db0979027e28285f722be011c10391050f7e2d9c2f8877705621c5c0af809f01ee1c340be8365243615f45d8409f8bee011c882809f0f7d0d9606b80d91721081e0af8ce282e712c402184b682bf011c88281730df655ec023871702be081c33d879d06ca1b0c364884f0d5611842b5817d186221bc438886086cb1e7438b90f505a61b3c5508c3110de21841f7886b0f350b4e239826921f229dc426836521dd081e02387170df605cc12d815f07b617cc20687ed22e2136c33d8207019a0a9414e86330d86213c16982cd109a1e2e230868c8df71bec395c0470bee44143df46fb8eee05cc023840f284a17c40af871724761d1c10187230412096c1ed86c9054a459406682d310560e3c3b48ecf1c9119ee2fb8dd32dd105ce0b98047220a457c0af85f70f7e19ec07b901b0afa16044d1879d10c22224618467b81f229dc88287172b32136c63786331c9221bc42683c50ed61c047098a8882e7011c3a385f102e6146c26d8725126e0e3c29c934a82e71d1c2f88777008e441438b815f0cf61bec07b870d02fa05ca386c8632b0e15ac2b4875708c61184415884f019a113ca3e46fb808e027e2f8877707b606dcacc93cf08224bf404f93f906320ebc1ed8343053919ee0af8e488c671c5c397874b0e8e18cc430887f10dd18ce3868d848c631a1c33d84b68c171cac41a438f8a36159403b92ec82bf0e3c0af84bd808e1c9428d85f72696441425e82b10f7e17c449b856500ee14e61c191fc89b717cc0db87250a3659c49a585c92e66228400285391076229a1c7c04702be5af42fb838f09b610342f9851b0eee4f3ca1281f50c66114ca19438f808e057cb5e85f7071e136e3df84bd808e1c942fb967108eb1414b74438f870617cc0db851b07b61ddc49b8747279e104479485650d06027c9fc930f075e136a0afc4bd071e057c2dc860b0786011c23a86310706106c339c3f107d62eba318c71704b616e41ed923b0406082436482a5014a24cca9544bd871e057c2dc860b078612f427a8b9a897b057c23ac5b912d90e3e0af85b9083e228c42f889b0ff254ac052838f04b6011c1ed87ed040e11d21c7c15f0b72107c451885f0786011c1c1838f18de1074243c2fb06062fc21c7c5b9083e228c42f889b0ff20f0c3a38f290d9e587c464841d071e0fac634415fa2be057c5b285b51185057e02383db02be096c8af910516ce107c451885f0fda081c06684758df60a720afc04722be44145b3841f1146217c5ba8f071659011e23a8adb08ea011c0af848711aa5af457b4487a2be11d4544415fa2be11d425e8673090e2a24b7a8aed02be3bec3c544879166121c1df8a871516385431888ee8ce719cc462915f08ea12f454496f515da057c3c5cd3715f119ce8af8475097a2a24243c48715d912f65668475897a19cc8af847516a512f664b84758a0a457c25e84750ce61e2a46ad6711b4e59fa3c5c78b07c6230c2da8b650d96492a461d751161d1e2e3c585b716e91e2e2ec97510bf6228c42f802315f911d625e84750ce716e42d9cee5083d11d62f981b7008e457c33985b30b6a11d41f184d516c911d62d985f3036e2d9c28d967110761b1c23a821c8ce712f420f88a310be2034acc8b48897b457c25e86730b72182c5d1467396025d442db85b5167e5af459b44bd897a13e6b728d42897b230c02385b9083e228c42f83c32b3212f41278c90897b16e420f889b0ff2239c44c887907861764a9997190e02190cb90967111aa12f488a8cac897b15243ca8747279e3ca400080d30d9e1bac27c84fb097a19cc3c548d5a22a2752461d15f1679011e8af80472dea230c56b8ac7150a14042ec85fb11361fe4b508ad907925af456e85c91a79230e0238dd322be011c46196f50bba17ec451885f11aa0efcae048d5a4ee2a02461d15f008e2b3446196f50bb23b942fd48c3adea2a0453e85d90bf6228c42f880d150522365d88ba12d422c12023c8c32d7a141446185f7008e2232468c5b70b722d52446c51b0a26439c3df85f10e8e24dc2b28077231648ec44648cd8b7216d45a748c38a0a457c2fb85131185223607b888c914f13040978837acca1b1e3a588368af733cc64d96a116ad011e28285f70a2617cc8af80470d8e439a023c8a71a86229c46285050bee144c0db9599233e0ac43898bab065e15ec12d80468af703e487089eb0af6349c36b8c7c91930bec63e48c58f563ba2453c5f70a26457c45388c382ea413c2c08296915705d4455905a8927124c57846c78a3618cc3df88c307c61b1a319c7470c65230e3df937f0b9633ba249ca8d159e46d457d4487a36a2bda23cc487092611e471b4493a1aa124c7ca4487a18a43242438f928eaf06e4b2b42b18e8e1d5c15848c18d1a213a45ec39d0539134626885b0917715f45e248b394fa2a5454d91b5153d20ae41580bb004922ae46e8a8702aa2b2a453c507194634146748a251a2d229612f82a28f231ddc12d879082e721bc61883c502e522461f081cc911f17747b6488d87fe404a0ccc19903220092444c4391581) (q (ReplayFast.packedGroup 6 0x103c3d5813c88371eacb618537125e2f3a124d16910aa49da09ec2490b2a55dc3d286db027907ceae0841b07da2e620f8c1f103e6212a4a0c51b0b8217bc44b8db301da1fb408694ad0c7924e62f794de92670c0c20b4925924a3b7a498c3d114e102ae18180aa866f0cdc42546c18d8211a2112c3dd1d86058c11281ce90db0fb418f886d0d4924aea55953a92530c2c8d3478da27e12447e946c192b61b02195c25b080e0caa360c683240a0b9a118c3e104611a563d8957a8d0305f430d44cb85ee56c426543b3a4ba362434085f507b21dd420181b71dee1b0409e83b3261e097ca2f878d2dfe3252298cd8f0a6108561eb94e6831b061c0c28ba4827f1a540c680e3027e18f4086839f017a089410a951a924b202c47d964292472e3417e8b808fcf0f8406187e6914b0fb44a44671830e19c2298c5f50822579c97e93cf036e1ddc1ec853105b238c2210c4211672056c5b047e7a5fa4f3c702810b03911c6e1f987e68d830f6c3bb87ab0e3e361438d86c11149246e41a8948922f0f6c12d90011b312456ad38b7684470bcc129822292230efc17e81ff2d320e6419d490da97e2b1239ad71119550d76ad292bb2ae104d6044813484171cd4105426d87e20a0c1e2946d06ba09b4afe428390aa0a0cb2a490987de470a409c8130835241e1f789038782470a412c7b91049046617f81188a2b1454442461584b6185247fc16b02ca23e607280e900491c8e20385cd22d223c49058ddb07420984115810d0e460742464c3c311925702470c3f304322ed23abc75700490ea61d488e091ef1b5c87048eb9bd2530c29f48e187ae030c30a8c2b2eb905ee1fd877102f512f623084bc91bf1b5c5ea48dd8b022e4a46dc58117851cee2c0873a91a715f4693463387c218ca0c5c3f503151d262e4874881e7196407948c98b723782042c085120d230e2828dd2840f0f24103413d8f5604f203dc77d00f519ce1f786728fbf011c3ef403780ce00da459c3f7130d22ae2088a108a67196c29948a787a234f2452c7ab147522261e18e1290ff176c4a148718b82234a437c769136d21ae120928683ef06d40fb483587da0fc41f78b9e90370fb41f78b9a90270fac5ec47fd9aee49523b9c3c32cf50aee0aa972a83df07bc15e84f105751d4e1df967a8e47041c11246fd8786093a37bc15719251a961e08ab4824317cc28d83ad1d4e039c090863c875b17342f983ad017a285a0f2c5f30db21a9405e80b30d3204bc0f246a58be61b6437b86a5025e1a6410e46f787ba05a40e4469b8b6e1ff210ed1710752206c50b40f1807a204a023c047043a5394023838701e10f560cb87530ee503c607880470a360874200825b07aa457c3b2869b269659c40668171000a1bf2078c0f10cf715f457642d38dee10ea10ec2d301e2011c175886b01f2087441a40278be2496401342d38e46011c175838501f22c6c078867b0fde457c4558717109e0b4a3aec75d213121ae1c28b1a8fdf118434e87ee906b03e42fb80951ba6144c8708f9713d6121424d849121a6437c98b90c68e47011c17580f115621c8c1c28b1b106a4dac01c483581e203e43708ac48fdf1d2c34646339e7a033c319475dadaa1d723c5d01f205a08f4813475da22608f489a46f78dee49ca395c7771be908862ca92f683234c3c110408f8a361bec0c8808e84bb097405146fb808600fc29f4221914a1b8a0c8c06900da5442083c191020d03c602380f129ca0882268c57d16c9003600d800d2dfa191a169c2d321e9087653b9671043a1b1c3b3878a897b165c2ca977a844303c411080f707fe406a10ed67114ee087223ad4650ac908860238221080638441c3915f08ea17cc0f3818f167605c4b3f4475808e17cc20181e71c2211d459d941a88eb011c8af80f1070e05d47d081ad20b5088607885f708e903c602382eb07aa03c412d838706121004110883513ee12f4b4992a7236e01cc03782130ad6581414f44bd8612096c1ea95171c35088602380f110d603b42f981b708020c241c3825b05d60f541c2875f097a15940f38221006603344a78e1b09b646e413a40f18e5603dc3958b3b2c761cac02386fb0e4611cc59d96fd05d603e420185f3036e0f541c283870ed208849fc87ef01422acc07884bd09a20a8a395c0470e560e14b038b1b10d63ecc3ae86f700da5502158c2b117351cae02387230f720e1458d8e1100721caa435ce11008d1d7602387b91c221cac37d886f0ad61d74435486f894e21ae1ff900a8e57141439548618b5612f241dc6210c521a8237dc0470df61004184838704b61ee417583d50bee025441a83850ebe1da441d85131566218401c82df2d252186002896512722e0c47c8e611f2e437c1dd849b063a2fec6e48b7c9077096c0db85f3097a20642b24835a49a37ac34283850ebe48d4a5246fb8bee144c39180950df6011c55980cd0176088407b4817a8fa159239dc57d1a091cae49c8b810fae2fc237dc5f7012a1bec391c42d008d1c3686f90c7215242dcbc090128dfb06e440b46fb8a261c42364cf6304823d82361cfb91f5a09047e94633853a012c26dc2a30cb20a7225ec5a90dfa0eea158c39517a9081e18f8155067d057e24d848f1f89011e0af8adb040e057c56d915f008e350c5b3815f083e226c3fc8b5319e236f467e409f8afa33c2023c15f15b6) (ReplayFast.packedGroup 6 0x29dc46986550aee34ba35dc9b102ae349a32ac5f30e4a20dc28d879d0d8e1dac0ca92130ac9189e392856d8a3e059c9a54537882a17dc3df892e80630ab46ce80310a6e0ef45bb45378b0215dc2be8b21164a1e745914031965200c40f78c6280630fb417989b1029e00c20f7c6d70a6d00c61de86a50aee0fb417989b102ae16e442b87f92a5602a40188855105a23c40a68253036215741c183071a5233443b78b851ab2176442586430dde1adc0f792508abb1f2c3928ecb0b02343a29bc5db2cf5135618b8aa5218510a672c8b7885931eac164440592da13d21f9cc352b222cba183c7252b010ab618383f3060e0ab4b61838318ce0e5465d42ad855a0c1c1c18cb8860f0ab41838af7159a2b142e7910516262ae41de8af8860f0ab41838cb9191e319c17d838b10aa20b442183950c4e32ea183c30707be10540db85cf220a2c4c55284050aee046c2f9857d09aa31f2202c42910ba21f420a8405086715dc08d44058b9e06dc2f984d5080910a68a986a5188510161ca8d270b6a107a183cc87072a34d42bb841502361bb400b42ad855a0c1c1c18c66860f0c1c1f9c38315990c1e1f6877d0bee0bec783885511e220b42bb94bf060e1f7c1c1962d0be630f465d80d30a6e1b3c96442ad8b6e0ab45688b4918da456c621837b8aee1f7a156c5b70efa17dc518857710ba0c1c43e837b002e1b3c156841f15890ab65188855105a15dc3ef82ad15722384558439b8afa31521bdc37b055a2b121bdc5f7082a1df43df85770fbe2a9418b8a3110aa23c4a5f8af9222e30ba157c5c9114d0ab62db896d146107560d981830866075415782ad2a9d0cde1f78f4e84fb17c491d87470dba0e3c00741f3836e1ddc208925d1b124f3c1bd92fc820b0c7c1f98104825b16fc2b6412787f2540a048c31f078e215c048883f2dd9047e364823f04963fea048c76f10aa215c42588e72d05016e65a805b01220c341cd4091996a016c187842904d6016c698954716e616fc0d8830d061e2f3c09681270246047c64283f905de1ecc0698c29190a5c9c62f840503e61ad43849461248e1e949308090825b016c5e7954716e606c4186830f05de09ac19b850d025a1ecc13e433780b60c3464280df00b60c3cb93833725a610b4812433780b60c3cb9382eb066d0e6eaa3830f05de09acb6c8c5f1a6232146148b73078e094c3b781b107365c2a13ec4ff18be34c45e78c85185234441e382530ede0fe406f85e704fa1b3c1cd92c919b220cc92c88531b5234aa13ecd112e4e1e8caac92470aba34ac2ca85a108ba09f481045ada61e18748df42c38726594a0f9c2530ede0f1c0f98827105e0c7c96482c319b1016e02d8cfa8b130f2c3b7970c866f1aec09941f387961dbc473878682a3112c0a8925a80b732d4135805b1a61054625f84e10caa1d2202dc05b02a20c2c17781f3077e32141f692790fd6215469188f10cde52fc699415180b60bbc135815103e638e478494c30f7e5c9c85141f390622dca0a8c2ef0716215c4738e1502a2317c6428d230cde16220a8c38b10ae239c3fc88550ede0efc62f8c8516e60fb412981b122f20cdcb01405b83e616b45e883bf05de107442b88e71c2a09ac3df805b0ba25c9c69187290a3623ac851405b97a20efc177841d10aa23c48b488570ede2c344ef8d33179e2dccb5996111b8a557402d866d02a107ce18581f28b5b16b41f78bce8b5b0efc177841d10ae239c70a83bf05de107442a9169179e348c2f381d902fa24dc39443ad8b5a0eb2320c4e1245e11543204955873e4ed2214d2fd082206dc3bb842d08524f3c6c4925d06f70b641bd478d82464f3a0afc95502be1e324aac489092a125c7e349539f3606b4829494580de48a422048bfa07e06ac7b848ab9fa6120c7e6483d80ee0672412c08b01120092394cbcf1bae34aa0f9c3bf190a07cc5e7426b89f209aa029c053208206ac7b947139c0a4b42384cddd16c51aeea0c8f5684d71aec13595f88d7709ac67d87b92e22348c62f8cb5078e1aec699815b18525c9c1c28cd9063e0cec41e882d29fe321436b88e08d7709ac67d82eb1a565c442b98d228723086485643418a3633ba137c5cf104909ae62f8391068209bc5e7957516e606dc66c8d3307e2173c1358cb507be1bf470188551a4623c46da8d2b083717cc26a426b99b255d45b98d33063e06c41f8877107821bf40ae826b1a5509be62f83910682106c66c426b90aa215c42587f92d42348c4c7814d038209ac137441b9a660f04b454341872234cc1f88c5f2aea2dcc61482fd2caa215c3fc8829107e44841c18c290bca317c1e0877d196a5c9c0aa833b12220d0419086430e12233cb3d88bf0da21aea140c3eb0782105c1408856872308341c88d33190a0ef462f439198be32144a2841b07222f3c1f683c10e26215420c471399b232144a2882d1086189e3d588aa8837317c642841b0b130ef4699441b990a251462f825308350a060d882808a3b1ca4b38433f84c646f2140c155063e09ba111c31d044509f66ee955109c909be41f87f90386070419d833f0b1209f41378280841b103c3d596c90a3a08341cf862704061acc07f46278f561c4c91f451d8c4e1b7428e494d91961c224a3d169279916362c68b86928b0bcc62f41f3a73a07ca4a1c3af06523742497c0f90e5914de20596f8827b))) (q (ReplayFast.packedGroup 6 0x428c82d90fd040a203c40a86e524321924868844f03ea0d34415897500ee051c71390dd1c4a42c201cc119066200a42c98387081a0c6c8618101057e0b4c219869f0d3a10342f987170fda079c2279307109a00e41db929b0d5200dc25784e085a703bc861840d036e43bc169824705aa18e485145938bee144c46190e6820345c40f1901b0be6387470280d11fee040433d4583881a59a40f142df86022f8a0cac0eb081a58e40ca818f0c8e03043e6411987060cc401481190eee17d41c38f09279e4bf444b85830ed20b7c18d82d3057d160e20681b7008e164a08cc331005217dc08c8c210ec6367400c862b1c0a165492f83870eca1da43df83df2c4e555c1ab8327028e570c719891282330cc401485f702320c2421bc38706350c2688283090f7d04661988029081a17dc1c387650ed21d7c3df919f0b9e589c08c81e303ce03bc2d085f303f21f6421b96592c76025402184df094a1a2221bc40d03ce17cc2fb858315c610ec4894119870e173cb1386c50d7e0f7c000919f06621c3406984370fde01f4b1d809512ea355402184730e2e03fc23084b109fe20bc30c811910620c0cbac4831a17e42cca03904a823323342ec8ad902323112417c57d155a307c5ef8b17060a30123f7c33100521c340778387081a160c41791d7118e0b941d787ef1c0a488caab83568fdf1c5c3f780fe905f481421d96ce8b0717dc9b485131186160c85b91a319c51c361988029081a17dc8b889430be638144ba86f32aae4da41ab8513118654c491180750e19209e85b824721bd1bce96286f305cd071628d81b70b921cac25f81c485bf0b7ca7092368ffb130432346f385c646e48db8683076d0066075840d036e0c2c12d83db0032031c8fc86f28faf0c2c12d83db2be11f36130939a8f97146cb48475595f22ddcac88c628db3103436c941d03ea5a1c32346218c4218743aa4729a0f610b4835471f8a0233a2014c57700511aaeaa385d28a7316043638d0a8a6f14143eb4029870e00a2178c2f11d5d0ef654f8b8f2b222c42111c1372a1204ea014c0310052046c67b8bcb044623245b642239cc61f32014c03108aa0ef411180290a6e10e492a88050ff21aac1838539029a45645bb4537a20a4c44464853716ed00a60188455077a088c014964b0d571ff432a4029ac960f7438b845500621c7c98880290d8a1afc07f86ab0e5203e439d850d08c221343f7856b0dce12da394d1051cd60c5c07b80df201d088e1de87cb161e088c5e985b90afa2f1428d85c90a7224c44828bd484470f0c0d883ed07be1c7c2e79105262200a43c78729171a2f54b2a89b104a61dc442b814d04461f023e5d64b11750ef65db882716a61f2c92a8cfd07a216e440287f911ce0ef48d78782904f592c04f47cba62210e467f45398be21d1c49b8307071e14e23d1c0c705411e1e2808bbe8e532edc1798b8c8e37141454e46bd89e62212298c5b7100511566338387006211545cd8c7311922cb222acee3057900c6018845518cd08be3d78530806308bc018845507230bac164422f88aa32ec36b803108aa03e41c2822f17f20e44647425f8eee06dc78e825f0d7900c622a8031192d1c262bb8af28df34aec3ea95de8ddb141456646e38aee33da335c5770b0219863a48ce48abb35e4afe80a50cc1141e0698646897b17449d986f9039d115601883870afa15dc2c08cf719d21e7467843bd99e233dc1578cfc83df141cac74031806207bc63341c588ae11540e241ef806207bc164c577196107be01881ef04ca0ab62be8caa84cb17d43bb81b70a36487c25f8747002e1b8c341856483df07bc01882ad04ca55d459e426584ca0b242bb8cb285930ef4a5f88fd10be10542be82c9097a457c09f8c3f049e30da25ec577167109961328b41075a15f465642658bb609941de857d05932cdc8af8c3a84cb0eb459f83c50cd507be01881ef197500c6156803104ca3674596426580620b2425e8725070609948ac814d1d9615dc2c08c76897b15dc2be8c7a859300c4acc826522b2053418382bd8afa31f2132c7f910ae1bf463642239052088a018c2ad006209941ef82c884cb099425e82bd0aba457c36ec57716d915760db87770bea005c3a3855d057a457c26842bd857a1b7417b857718451b761f689b113b605340ab87010aee347476585ac857b005c36781b70eee17d43a3855d057a0bdc15fc57d18390af61c183ed136248ac0ab8855199e20b44218c1d04320afc15e80d307322fb40be871a897b457c5ba84bd0d9315dc69644bd8bea1ddc0db8747002e15741f68e031a4909966ce82650d9212f436e8b292456215c42e88e710fa13442db85d90bf613fc27486ba8dbb15dc5b746c984ca06dc3bb85f5002e1d1c2ae81e509a112f61798b2684cb099425e85530d761b1e28683548d7715dc2d6c5811a15154e2bb87cc897b0fb425e89b1029a4c743928ecb0aee160468644bd85e63182132c5f50eee06dc3a380170aba16b439d80170e8e14345d5855317da065406084e1089e04bc260939b04ca138c25e86e28aa7143407386990182154a32ac57d1a49157690f879d071e462c9974031855a00c488286550aba55d45bb455d87da318c17986a513621aec42a814d02ae23c42bb898f0ab919560f795750a6f0ef459341ef878607ba018c537006210542fb87bf01f2) (q (ReplayFast.packedGroup 6 0xeca19cc6552aea003e8af83390bea0d940da801f0eee003c21b857d086a0e4438c4437801e0ce42fa8365036a007c3bb857d15da10d62bb811b0a36487c26081c4801f0ce42fa81b5003e1ddc21a8577001d10d624c8654801f046c3a3921f002e0e3c25f84c1265e1a0c007433986720d948af8437086a2a7438c84d786022e3221bc339037e2f4c21ac365003e177412cc3bf1bae128c12c811a867310d402383650672107445d839b8b6e0fbc1cd8a2515d9107657b8bd3083a1dfc21b4435803e046c1b283f39bae15c21d9cdd717a50d961b283f3076610ce3a385f1036a1ddc28d921f0aca12fc260838f001e043434191971c7d0546286815087e7007c37143bd8c162eda1b2c1b50eee0ecc1b285f10e8e146c90f838f0982043431e84d723e90d9600f843281ef03dc1b2880e8767007c04f4339803e1eac19c8efb09a90e46576830118a902e605280cb0172141c08b42d396922db42f896f2845f031427f878705a613041178bca862b0b4c260822facfe112c13388250fc204320e2c1b70be21ddc90f81c52e7247d40a687010dd107ce1f9801d0779007e0f9801f061a10d40f982eb2a8e1b242be857716da14e468e41f39062083400fc39103e600a400f85f1059107ce1c8801f0be207cc11795750db908be1c887af1a860c520f9c33107221ebc1ec82eb0d6208bc1d981f2872300a41c888312a8e15dc38982eb16d91c4e4189547005205543d982eb0d623bdc97e871320b51ac617595a70fee45a42bb86b1179520c61758577014d097e2fa825e90570f64415482f82b62d92415c33104d207fcb929046902b599ca418cc48487153c7bf9081048641f2407c317154a403a0cec06903390c561ec83152a011ff61c28ad0803b0efc00e47ef877e24ca3ebd2d32986072a3e7c40329450b1e0db8e1117560b1c4a847cd99d6058467947cb8032325a178cba3187a0bc45fc46f78e561bda3cec46b297201cc0f1472b82aa056c5a741d783ae3622093d713100a049a22ec45d22651c5e46f8b9a8e1b33c48da8c968de311548da8c7c8a03140468b46d989fe321c1aa850118f116ee63e94bf1a4d146636b8c7281bb037c79640db89e6037406d88850f86154437885188a5301cc259444f8e6e113a153c5bb054d0276294809c8dab0efc5f5428580060a12366c5ef0461191e1f78646817f02fc3eb44bd87ae12f2195c1b906551856185861480530cc4014455d89fe17ec44d87f911ce157235dc5dd0c662bea2aec55d12611a5e27f83548cd75c445ae45158a02145232ec8d5153d0c1e06b8daa80e301c418345718ae22f122d7c8e511da21f42d785fa883b1074ba84649873a5b42323c3fd07f231d2124c3ef0492076a31cc54f023514561fe87710b7206c475985fb111e226444d84f30a2a24c2319c7f70ff216bcb4e462785d208b41db460ba4aa31ca2d7d16911e219722d4d58d0385164e847854d2289154eb3d8d2e8a8b564462c451d883e2b6a26dcdb522c2203222bc8f108ad12ee00c8acc895f18bc75b4457a97e2cb2227c6d51b6910de49e8af683a31d3c0e8441d8b6e16d462b43df8ce610721cdc5050d2d0c1e2a393150cfe12da072c30b04b6246200cc0e5066200a400c837b01d31ddc207942507b60c2c06380e92dae1e42074c3db04b60c2c06380a30fae0a8c26d80e9004900660729105066200a41c385f70f7e519c2fb80e5070e44143df801907360c1c2a48185033e41ea183c39b01ca1f7c063830711920f7c77187250b021d245ad43df860e039419880290616096c1cd863311921342183c0e5066200a418583db04b6031c14e838707be1c94335834f060d0f7e1c3809e873700641cd8134868f15dc3e7422b880e08ac42842d5897e2132072c2d5070e3b8c1a381bd01ca0e0c1ef8b491c4645a42be8855146233c21efc5dd19fa33744838c60868f0d1c16ac38705aa0f7c36e88c90dc50f7e00c813505ab0e1c1ef843716a60e0c16a4437919215f46788725083759c418443df80320e6e2be8bc50e4a59c42c08bbe869b215453440e5870609bc0728ee3068e177404f83ef0e16470c1e0839a868f006477188ba81cb0e0c137931101ca0d1c16a834d19ee572c67f434d8aee33021a3c0e5070609bc16a809f0a3a0c262c08ce885ab177446483ef1692240c59340e58032039409ac5771795039600c8581117614745df40b58a1a04d2051c26101ca130405a80a285a7143492d40e981d2250a15fd1550dbd098e94185ae807317c42b485650e5605f422d84bb17c90066198802904c60e0c01c8725081a0afc16980190c4e07d200cc0190e4a10342fb93cf22e20c242cf966f0b250b4e198802904c600e4206872507060afc12d85830ada07d215fc5c908ae05bc8f285451c0a578a131c3310052103401c872504c60afc1c186bb0b92112cb9997390b3e16a450342bf8f960652131c0391dc610dc15f80390e4a0cc4014840d0bee0e0c2b688a1069a07d41698e1d22e2160c068859f0b42098c30586cd2ded0b4e392840d036e17cc3ce856d000a07d43fe921e857f00e4b8883df086608162e581b7083504663b484b68203483c9ab403987060cc401480390c56154a01cc119066200a42c9810100721b640a3c5770ba504062398e83066200a420681b7055209a412d9187284a011c31c932b068e) (ReplayFast.packedGroup 6 0x3742fb82c72aea1efc39642c781ba0fec00e80310dae296c47e885f0e0e2b6a149c75b058e280a06ec01d006203743be857d07960a4c07e82d30aee1f7c053834107360ece2cd95a6873716dc3be800f08522cac44d889d01b20bd447387e905a21e0c2138b5e8683003c2a28b6885a7007416984bd0aee1aaa169c293003a00c406e83cb0b6e003c2028cfe85270b4c149801d006203742be800f0662349c2e4857704fa0554a0f870106ca0d043e74365801e34ba18ac76519dd0b4e149801d006203742db800f04be0fb44c58b76852700a4007801d0aee03dc1d68d2e805315f401441f38fbe07ca06ec2d3062a03720f9d59118c9037606e80fd003a00c4169833106ca07cc20f800f0526226a1b2c4030ba20f5c8e993b3113e1be2169c0dd01fa003c16985770fbe1d52169c2d301ba03f4007801d0aee046c69a833987ca0812169c0dd003a00c40078d270b6a33fc1df840481bb0b4c06e8315801e5c4469a40dd85a6007406e8031066205d418a815520b6003c3dc8d34862b037413e42d3801e007401880dd04be229442b82938ff2245206ec00f01ee55d469a4029801e349a00ec00f003a0374014845505262bfcad387f910ae246c2be8b91172a2374b8886c717390a4e06e800f00522e7c2ed801d08aa551c5c883bf2cf6003c38b402981ba00a45d182d305260fec06e800f0e2e296c47a8e47161d0b6656195a685a700a406e8ba30526176c06e801d05a6551c5db42d38dae1d4a149c0dd04b3003c5ea40dd8526037422a85dd05a616e412c42d385a6037459642d3803a037414982bd08aa1774aa382d305b2099418a83bf2cf6003c2c089ea862b551c63942d9aa8e11540078c71077e280cb3d42d388aa375c6394293838a037621c802901ba0a4c158c00f19750a4e6d095a681bb037413ec00f16ed037621c801d2a8e00a400780dd04bd0996062850d0629097e0078cfe81bb32ec1fc85dd077e037212cc6332b4d07ce00785b90b6a2da200ec00f003a0ac40f9420d877e13d20f9ca9d003b00640f9801d041a097c3ef8c3304fa099453f825884fb00740f9820d1a8231f212fcd4118fa097c132c531190d097e22a8dd704b35c44639420d838a00760f9839503e6003c65d85370b6a16dc6938d35003a5c4467f41f3958a10e407b41c5801e322207bc00f15f1007e5a48bad15a21b4c661400f8032003c00f81c501ee3c245d140f7801e03dc00fc01f001e07cc65c85b7159a083461e8301249e107a106c7df0bae003c56681f3197216dc00f86ed0bf6228c42f820180462fe20fed23b0db606d43bb921f098209f20f9c20d0389007e007801f192d0716007803100522e8c0e28029001e03de07b88c9167a15dc658843305590716007803100322e8c00f800f0032115407b85dd038a2a9418b90c30f5630fc6db8acc838b3bec07b800f08aa2b34369863f22be2cfa07bc00f003e1f2a007c0f703e616e42bb95a7100223bc00788c9131648c41c982ef2ca607f4100857d2bfa1ad413b825901461e8c5c68c5b038a315212cc201001e07cc2dc898b07da569c3fc8857101a23242bb86f1173632041ea8c6c8403003c0f985b913160fb4ad387f910ae2034464857701ee08041068d2d17a63d4c66e4201973632044628c86801f07cc0aa8577001e0cc400f8201041a33f4a0f87010e1a172467b851b19de24da100c1f30aee007c12c820104be099467b425f86621c3212cc577003e080467b88c519f908060f995a70fee45a400f83bc83e703dc007825f0402096405181f30afa2d9436e81c58a3607120f9c1f304b30804007857d16ca099436e4201801e2c3c007825f077e15f45b285dd1bae2424251817d05a507ce106833881ef003c198801f01ee07cc20892fd279e08042dc857702aa569c4c5923102361f7c3fd83930afa005c462959907ce0b64420971b0722218438082588403003c00f81f3279e4bf420881b706621ddc100820d0aee046c3ef80172b32063c1f382d910c20eeca4684d104b317246774201801e007c0f985f50822579c9e792fd036e0cc43bb96fd05261eac2bb811b0fbe005cacc836483e703dc0f985b9119215dc91887df09ae2a720f9c1f3041a03dc00f800f06620ecc08d923b04b2172428d8937040233ba12cc3b30fbe10742be839b161107ce07b801f03e616e4464857724621f7c54841f381ee003c00f83b30fbe13543d58a89161e07cc2ee825907350ece6eb8b0e81ef003c00f83b301ee10442fa81b7001e007c1988777276e097c2bb815502361f7c90f8aa5062e2daa07bc01f001e03dc1d9c20d11a2097cad387f91136147207bc01f0aee1f7c07b8ada86cb0f9c2574339801e2dd212fc01f001e2d4a09ec4110f565b0c1f1813d1b121cfc12f41bf8bf6230c34b8aec801f003c0628365066206fc2db857d067217d4337876325fa31f471c92bb07da01344a4844310ba1ad42ec887d10ea138219cc365037e1df400780c506620ecc219857707a60ce40a885ac87a717642db80c5077e1ab44a4885710ba1604473887d0f0617ec380822f0e923cb406f8c76876715f41b283f3178a06fc2be8365001e17440628d1d0e8e16dc1df85dd07de5704251844310ba05f435a887d2b0e0f4c2fd4339818a0f845f786152a2a24a20dfc00f067206fc2198d2d06ca0ce40df800f0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x45a43b883fd1dae5844aae8dc503e2036a05cc71d11e237b439793fb003a176cb3d86cf0d660fc40728f2d0946034c0be94c9235a08b407f96c90d8a1da4b54407b801e2b7c4068ad4808f007c544402b84fa007e00c801f0056011c2bb858119620994651402b803a00ac075801f0032011c2bb85810ba617cc651967f04ce12040b583e880a301fc5fc402b80a216dc00f801900560ac44018019003e2e8a028c047003e006465c857704be174a023c019003e0ab2015c4bb003f007c015841500a2011c03d80b901ba176c383885d10fa03dc2a48265045e17ec2db8581178103de015841500a2011c05c801f02690376007802b082a014402380b9003e2f5205cc13f2b7238e203dd575008f014400f802b003a051c023807b0bb61c1c42a885d11e221f4a9d872f01720374075858101ee230c68b91a30d3503de2f9848125d903ae076968681bb176c38d85fb0b6e2f4a05cc14700a20f9410283e5005601440a3851b001e007c20a85f70e36470449f937f01b901ee0a38047001e00ac03d80f71a6a1c9c631407b828e01441f28205003e0962028c01f003a01ec2be80510c562f12028c02b00a2176c1df967b0d9e01ec00c801d0172103407581e3152638e40a083a10faa24d40d040b98afa007c5e2405180f6007c007801d00a218ac5ea407b805600a4383885d10fa15f403d8aed1cb2349203dc0290bb600ac383857d028e011c1c883bf2cf62154478953b0cda216c3f48857107e007c00c801d0efa2f1420681c515da28f4385831f0e62141436880b9129605340b6833b0c961e4c4a64051801e0d1a00fc02b077e1774484870b003e031401583bf2b82215447885dd00f654ec397967b0d9e0fbc028801d1e5a034cb4384a302fa1bd431e401f80560efcae0885511e2177403d953b0e5e59ec367805107de3cb406984a302fa24246eb81d3082a00743ef85d3003e5a1c0e986f5020e0c6c324863c80f7014401583bf0bba128c0be89091bae003c03d836519be099406285d10e9a4cd49028955039d01ee028802b077e570442e887d10aa45a42ee84a302fa24246eb8415001e1f7c2e9807b0bf606ac086881515a9043628d8415001e174499a831b12be2aec7c886fb27d901ee007850515f101462ee802b077e24243858051018a00ac1df95c110aa23c42ee80292a761cbcb3d86cf0afa00741f78f2d01a6128c0be8dd70ba246b468e887f2b0e481428684df094204ca028c02b077e570442a85dd00520fbc2be89091bae074c20a85d1003200743ef8391003e1dc40d9840706361f5c90590c3212a09443b2884b066a42fa015c07b00a2176c13f802b0b6e0f2c2bb85810d5612f408688bb0a0a17ec44d88e70f061c04b388bbe821b00ac2db827f10060142015c27f00f6551c028802b0aee1aac3ef84bd0bb65c445e98c6107fa141406b8ec9185902d641f80b4820f23c48b485d11dae5844aae8dc501a605f4367872f2d0e1bd4086810703a100ae03d80190aee1aac32a873b00561d2c230835d0ad509fe03d95470aee1aac25e8a9d00f615dc35580512a8e15f413f8aed079616dc2c085db15ce59c438085af0f0509fe03d954704fe01ecaa3867a84ff5c4457b40b5acfe09fcb38407b80f60f2c028857d0b6e1df42ed80b501fa15dc2c080a719e214142fd889b11ce1e0c2138ce8816b01ec3be858115b6031404f80b502a233a205ac0c5003a028c2e8830b0eda23fc08680b519d101ee03d80fd013e15dc2e98cfd04bf0f9428d85d113750716b1680ef032e17442fb874d2b664cd45d595870a421d3c4a5922d28fa137c36286bf103a144a03dc09f0aee01ec67e80c5038a099418441c58b021c74330407b8ba22b7457983e50e3a470428d89a880a301442db800f04be551c14981c50aee01ec25e85050bb217ec44c916917aa599c66f41c5838a097a149c38504bd0716aa380f680a3014412f850501fa003c1c281c519c20a4c5eb84bd028d0a4e18f80fd001e1744711857d100a34a441f85811a3615dc22587df0ba655f46329671029a0f1c70f41c58f7224fa06ed24b09b25cca028c00f15f2003caa380c523823402018c0cf12ba1b2c70d401d838a176c02880dd003a00c414985b92b4e1fe444d85fb190e1b643784293857a0b4a028c00f00a203e42e783d90eea0074201803106621ee4015971d0f1e15dc314838511ae0a4c87c42bd80a2551c00e84bd0ba600c40e2815d01ba31b41c28051803a00c415e82c70e0e215c3fc95a700a2115c42a42bd80a2037400e8031001e15dc63a8c83166216e44c58c6f032e15f43a6966518fd014600780dd003a17dc07c857700a255d43df90f914060eb415e4051838a15dc00780dd003a06dc2fb87df02362a9418b8ac50be61414028851b06721efc77a9137243e144cb3e84c12ce204343ad838e80a30374282801d006231f42da805118e50b4e06e8b2c838b03740e242c798e6037606e8395001e037400e803101f20b1c1de82d307a60b642ed94bf11ea23ec473887d07aa16dc2c085f90cd6143447b43d58bf6160427f971116ea2d6c1e584e887a7003c00e803109a2569c3fb88f10afa16ea169c2d3077b007416384bd2a8e1c22163c0dd003a00c416382d9297e23f442f870716a50e6e0b08b4c85a703741fd801d00622a2436b95a70ffe296a163c00f01f2) (q (ReplayFast.packedGroup 6 0x130c29940d5801e32d4b018cb90f76350c61e83cd13e100e60078259196a171ca6c8cb1007232ecae58c8f01aa0e1464b40d5807232ec1fe8d9322d2215406a8201159909660078cb501aa2b3412c8c970f6e12a465c40d5801e32d406a8c970f7a003c65a80d5192e171c70380391976074c10a8c670dae0bc213cc00f157a32d206ac00f196a171c06a8d39196103560078cb50b8e381c4e28c3c8073003c65a87ad001e32d42f687b1007223a45664039801e32d4ab08c97134a323c0c18cb9078a0fbc01c8cb10d2a319c17d80d5278100e601c82678ae632aa01cc00f196a558464b8cb9078a00e4658833706062fe201cc00f196a17b43d885c70c0213fc0da86950e8e146c63380d5007109961fe85e90c4a23d44028dc503b21cbc34040ab801e32d464b87b70f6232e465d8265159a02ac5fc4265801e32d412fc5eb2a6d096600787bd196909363de8c96845f1894655420f8f6e5352102c5e907de060cb459257071a59da0f9c7851f4107be2f5844683c70edc17441d18bde4d447538234839f1de43bd80fe838b0f0c9b1961e837f1ec40df81c3881e526a0dfc7a12af106861ce9422832b003c5b941718bc20fc43b881b10b7e0a0c8b488f12c223b5c6e2955d0aa21af20b6d5d12c2105863db950e828f01cc9eb41358b864542089c00f0c5904360fa8db2820f1d0c19640f7801e044a072c00f18bd02461e58419170a162c04840dd801e34c205cc00f196902d6007824c813f003c614407b801e2f3a023c00f15e900ae0078c848053003c691401f801e34ca00ec00f19f5006612d83db122e004c14e400f8032003c014801d003e18ac164401f80522e8c01585db003e00a42bb80470afa32c465585c911aa145465140478056176c023801f0b72003c014801d1972039461e83cd0c66445439a404780522e8c00f80291192325a007c029008e003c01585db003e01ec1bd8c3d03de02e4651400f805232e40239711003e011c014800f00f6027c1bd8c3c813f0c1464b400f801e32f42c08577194e0584659407b80522b32023c0290559007e014801f167900ae158802980f600ac2dc8047003a15dc2c095a702aa1fe4a0f889b0e0200a42e486c71a16146c2a0853d009a06542ec85fb0f0e18cc0078d18805301ec01580470b7246d4ad3809f0052176c00e862b0c662f1204fc577236a347203dc02b008e01ec2dc85772b4e1fe444d8655016a176c2fd85012b4e1fe442b80b50e0e1fdc00e850d089634b4b388cfd08020c3431580f70e421c541db920b17a500ae023807b0b0215f42bb809f003e041c0158b5b079616dc00f801d0a1a112c27488e511de217c38380dd2ce203dc5a987210e2a1004186862b076e482c58740f788c25c1a023c07b008e04341d980f6817317242dc80b881ef011c03d80f7021a176c8da85b92b4e1fe444d81be821b16e42d985b9001e15dc2be85812b4e029c5778ae90ff6146cb3888410e021aec103865d2b662b4a023c0f70bb601ec04f83cb008e15dc053801f0afa041c086858116b504362db96710e0214148f78782820f007c5b240f780f6007c00780f7020e46d408685770fbe029c1a088d52b22314a086c07b01ee041c00f800f092615dc2c080a711aa2baa083c00f15f615dc0f940f7803e003ca268a8d16f215dc2c085b70796029c5af96710e02221c21440b9889615741aa40b5801e34d204fc01f16e901ee00f801d00f60f6404f80e5061a173c3dc9711070a1e3cb9281750ece1c042be84d12b4e05543fd905d20c2418c4208247040e2ff204fc07b0f720f64b88809f0aee1f7c1c2801f02ea173c3c787012b4e05542be87fb1082081c620882b17f9027e03d87b92e22007c2bb96c90fbe083c2be8b232e462c5a03dc07b013e04d42bb801f021a1c742c080dd2ce22d6a04fc01d01ee039405c807b0bb6007c05a85b9079215dc04f871d020e263cb38814d0e3e16a2083c5b91982311c76a8c0681ef01ec07b83f1020e16e44c5410781ee01ec1df8de310aa23c46f6872f10ba21f42ed801f0aee046c2e787df0bee043438e851b131e59c429e8cef009a4bb42b581710f8e09e400d8513118603442fd8f152de903de04f871d0aee106c08d40b58aee02d205cc07b017216e408380f6826b16e408340f781ee02e41e485b900f6176c09a871d0aee569c3fc889b0bf633dcb38871e826b16e42ed801f003a17dc21f86f71ea6070c3198bb681ef02e42dc807b01ee041e1f8898a81ef0074203801f013e172c38e857702361d3428d8107131d02e603d801f003a03dc2bb810d0e3a02d41df85810e0e215405c80dd1ea659c458340b5816a2d42086c01f09a103de00e8407003e15dc3ef811b2b32173c3a680b501ee146c4c7871d020f59c4b998cef009a4cd40b8920527a903de00f857d150e2c8c53f8b08816b15f42c0839b169d01ee007807b01ee02d42dc83c90aee569c2be85810ff2041c42b898b102619ca05ac01f001e2d2c5ab944d063e20341df85770b02215c5b880b516bd03de00e80e501ee16e42bb857d0b02041c464923112463d4c1b24107801e33cc675816119f101ee083802b0b72569c3fc88571136107c03d4107801e03dc2bb857d0b02046cacc810711b605845e34107801e23243e640f7803e003ca2685770b022dc40b08b5e81bb007c5b640db91e2) (ReplayFast.packedGroup 6 0x2bcc573831b08b9023e0238027153a17bc04781f7037d064614f824f10aa23c40138a9d008e0644544808f046e06fe4868af88323086456d83eb07b6093c42b88e70ff221544788047004e2a742f783b91af21ad40528ec70412587c57685c1043e2bcc6da8af90f6210440df87a50f4e0c643a28190849f086456d83c5008e0a9c57c89a5049e2b42153c21910ca2b6a10cc047004e2a7449c8aed0f7a15ccb9f8af2804f009c10c8af3054e375c56d42a784322bcc2f18027008e0a9c57c8cd30e5e10c415f42a784322bcc013815d0ff9086610c8af7004e011c2f582b515b60c1456883071512538c0a682a729be2bb2183c30515a2060c1fa82b515b6086457b8027008e16fc0aa83772e561cbc2f48cd315f10c1615a838515b50ad602385eb04322bdc01383ef056a2b444a48a2510aa2bb428d8dd9134a2be215ac02704322bdc0c1831f07961dbc023968b049e2be442a8695056a2b1210cc30504322bca182c991008d086610c8adb1bae009a10cc21915e65c442b98aec8433011c2f587bb043238245444219808e544c57c85e9004e5c4457696a10fee45a492b87fc804f01441c181d3008e2b441838af90f62009c0cf8304804f011c1838af90d2a2b143d8838715b62ac418c82f70432009c8524307808e224c57b838715b60f14b45430595e6061483d42bf934a2b4214fc38315a1083e8da820b841600743dc80dc84171ef43db8cfc821b1ec4a6a408f8bda1044af381f880bb039462d8039171a023c72d80e5021a312402e8751164e2694631889318c20cc44d98ab917c60f141f885e10606380c1dc967b1112082cab7405d81ca043462484090bde0a7c9c6917109fe034c2b98c55027e2ae45f1830300b904360c58387041e0142047cc4300722e3462d80e5021a2c9c0c58e0d072e31243d88c61011e318a02fcdb500be23f2086c1bd021a0c14624429f857e0142086cc4300722e3462d80e5021a1fdc478829f0f6236d4631429f81ca17bca6a829e821b039401c8b8d0bde04342c78c60821b310c62d80e5021a01446f78c550b82550c26d8c62821b580c6218039171a316c0ab8c550e4a15b445080e50b86105472d954318c61cdcab7810d154900e662d85e300722c9c1838c4907860afc02883831212310a183c039060b0afc1c380508073316c2f180e5060a3124ab0838518c6310c2b9873718aa10c47718038860b316c1f783051572364c8b4885500462f8a182c0e518b60c1430485110af2313a182c0e50f6e29ec63042bf964e055410780e5171a0afc2e0954318c60ff42f4830518b60614b958c610f6e1c7465b8609099a5372182c5c12a86318c6b6826518c10afe59380e5041e2e340aa833102ea3154b5085730afe1fdc3fd8c5b189e45a442082bf18860c7c5a389fb18c61eb463042bf934a1d34631961102fa4cd445f8863094a4b5a107c0e51cb617bc5938305057e170410742bf860a2c9c14f811b2b32264415f43058bde2c9c31b94df053e029cacc82bf98aa31846f78c42853f15cc62a420f841e550c6318c49182a318213cc1830daa5d542c68854824304840154267829a0a9a126c7b3003d0486186812084831874b364227a40e0afa0e6c185030e2eb2070c1790c6a0ed41d180e10d6a0a7cb0541a5ab7e35ac6ab82411ab5062e25e818a824310b4090418b870e0e14aa385d3044e06f40d2801f00a205745a4412181ee011a06ac07b032a0af4149818b0039032692a802a817312b4021845881571234182409d89de4362028c0b900a232e42e280ab08562e8a047cdb522c228c2028c0b9011e014465880ab174617bc96a85791945023e02882671961014605c808f0612027459e81570192325c05c80ab17465d340be808f2a1e2b3402894c48193027459e80ab1746566464783eb1c05027613c808f81721ec405c80ab174617bc06a8b3d0b8e089c96b80c91956027415589410242328c0478317154a2b340408f90819303541268b3c816f0f8411b915d039a032405b87d501ea4e0a126c0b901562e8c333857f1945035665d80ab174602e4acc8c8f07ee0354126422f8b8233ba06ac0b90dfa380c1178856815700e459e80b901aa325c1f78307015632c43db8cb9065a32ac2f181850f110cb605c830701aa1edc65c87b1197600e40558cb10bc6325c1f78b3d13c2149c0c28d932902201440588e711f657f48bc953b04171a8c375864304150c26aa58caa860f02e4183973f19610c1e1848acd01aa325ca4183071976035464b8039167a45a41a6430786122b3405c85ed065a4a9440387d110121f4c05c85ed0a16328c06b83070d9e10f44dc872f0aae323a196c309159a0354a418c96860f20243e983068613543c05c40d5817203542928acc801f003cb6c405b801e016a135c00f04d50ace00782b2860b003cb0742f1801e5c9a174c00f19b50b6600791de85a7003c53142d1801e1422164c00f19910b1e0078d08857b003c69542b1801e2ef2156c00f19cd0a4e0078cd884ff003c689427d801e344212cc00f1a2908060078ca081ab003c65a80d519761ed469f40d5801e32d43de83fd00722cf406b8f33100a202440387f90fd21f4c3e880d5029a055c655873519723b4c6bc8c3d014a371c65182d105de0e1441c8c8f03060804658873709ed08062e085eb1ac2146cb96853f10d2))) (q (ReplayFast.packedGroup 6 0x1c179825305520efc00f86a510aa003c1ad400780a20e1c003405f80fe0a4c0be8183030e01ec3e782bc800f014400382bd016a009c047805f032a01fc149801d07d628c47018857055e00a202fc01d016a009c0f2809900be215204cc08f00fe28c4149405f80fe0a4c4a3807a800f014400380b51b3a009a003c09f00fe0a4c0c38051016a009c047801d078a06542b985bf00be1ddc2a483eb05a628c41dc88892d76035442a88570c86210c3fc960302a6053c00387330e721c3c46588cf0f261f8c35b80b101ca026407481e10055001e02880b5004e023c1e2807f05260fac169836909960d9c10d802b063a0c8c6cc870f01ca232c054800680bf01fc149801d00be007a09fd48300f5030e0ca808f00fe0a4c0618df707c20724133802881e3009c10580f68193179c0ec407f8326007c1c2801d07e2032409f802701ee1d7c1c18051013e1fbc03f88590fea03c40ca81552b32000431c81ae81e30e1400e813f004e064c00f83f1013e0e0c02887ef10ae20fc41480f70eca044c3be80c91c561ad40788e4d0052056c48882d881e30e140c9813f004e044c07b87651c560f9400e801f013e0e0c028807f077e1d7c3ba80c9036e046c2f085732cf600a43678dcd050a03c412d8bef065607d4a5a40f1803a009c04f830306360bc48838fa320fe03c4a0d4285827e0e1400e8193003e0e0c028811b077e1784007967a827f03241c2801d0326007c047838300a230540ca813f2b3200a42b982bc81930e1400e8193050a009c047807b148a21548b483c5003e3c1415e838300a2016c60a8de7032a032401442858326007c03d85e9070a007404f83031239064e0c983850039064e14c8027016a01441df81932dde01ea0c9d2fd0532009c05a805106ea0dbc1bc817d01ee102c3d587690eca037404f8a2500fe0c0c01180292d5a215442c92ab032a45a43fa85cd035e05348b785430a82029cb4d859f2d5e15e4142807b04fa064c2288453011a080c9f491008533023c1e2829900f60a940be82b58bce128a152c38300a20a6403d808f078a3c1451282bd126e00a214cd2fd011e0f140be8197057a0e0c0288573013e00a409f81950b7e5a945fa923102aa5ab43fd8393048a58a2064c7230191040608086f2852b483c9084291833e0a5c663903e85130b8c19f82e684e72974523823f14ad09769df88b905a108be7f281a91fcd082637b872b166506460288155032106260c2948081b717a406d40e78d5e138a071d0992cba59cc7d640b98172125c24a847d1f9d02e6455849b090a450a009c30b061e02e41358013001e08ba009c209036e02e402d830b279e104407180e70026027c97e878d0312077a117c0f90f7e43e2104c0b906160c3c177820883f70e0c028413590360f0c20b885510ae45a43fc961f178a495463e410b86fa2fc205cc0b92a6e16842878134813b027480b40b9aa6e02e4026850f1cb65464185830f05de168c2d285ed0bd6290c0fd88ad0216087c38b8a030c8e364c8b488550716146467f421f9f3a06ac83b410b833e042c1b9933c83f7143c304875f0252243c14a82890bd6145c1858a430bda16942d180b9009a143c08a86091cb6546418787650ed222b41dd86ff08260dc434682a4822b165ca1b40b983f609cc10f865101720454a9b421f84e60c2c28786090f620a44b4d81fb0252093c091825d008601f472d9519061e0bbc1c4875f043e08bca1e86e703321284412814905310a96427890e853305f407c80012512402c2e18cef05321fc43f987f511e21fe442c838b0af6223428c955c853306bc21084f1053108be2e180430c06167c2a093ab104a54c4487421f8c121ec43db875f00860c1c41a838b10b21fd4117821f0a2e1d7caa08689056a30940968bf6845f01f40be943d035e20944458149045d0a460fd81290a1e093c091825d0c120c2c3b287b10ed21d7c1c180f91dde0a941488e42854b0f6c0218bdb06ae0a94194887300da23020fdc50f0c12396ca8c830b061e09a40ee81fb07b61d943d88d4b0ebe0e0c96b85eb0826165c2ce89e30aca0d5c03b91fe83f70774304969b07121d943d8876906b20dd407c8e3303f6222c2e0953483f7415482b904920a23dc4823866503f50c1e5bd8be70872302a182c3052292153c84643058a96153484842bf873a531a15acb19163e2bf4153c3c5066d0a163d4875f0f4d004e009828483bb22fc0d681a91ef9037e5db8cff07f2179c06f81dd0dae46c214fd44f246612da139c50f2581093e2cc93a4843f218c96b42198b864f9ca9b420980f6023c00e939f0055075e3928870837f0fac4994191905e0142047c26b01b9011e1f8892a804f023c57b80470f6e011c0478af70b8a009c6ea8a9c811f086456d876f004e2a74023824f10ae239c04780511c2a2bb40c88a89037e2bccacc894105562b445628aa5062e2ae4728886c837f086456d8047004e2a742f7824f10ae239c04780511c2a2bb40c88a89021a2be42e084db15a210243668ab915621f5cbac831b2e3d06461278857011e01443fc96a4811f093c42b88e70ff22154478821915b60f143b789210662064455c808f151206c42df8d792c0645e4afe82730c863c8435b81bf15f20fc42f287c10f321e6c377866d0f26232c0ab870e837f08640138a9d008e1ec44e7874103ae) (q (ReplayFast.packedGroup 6 0x2d205bc0ad1a2e001c04083f1082a02dc08d84db1996181c06140b7866202041f8800701922fd45ad85c7016d03261f882ab01872fd45ad409987e2252442a88f1082a17a46eb8dc50132128a05ac081004d02b605683c316b6001c05a8397177d02d605683c316b6074c05a40b1858a46b2056c0b1016a2d6c00385c501020fc43db860d189e2b9c8d18bbf015a17a4a4180d7100a16443fc84ff0382368c03d814d2baa341205ac08122be2b9c6278a7f177d02c62ba800681530c6411b831a8103001c28780811a2e55cc003409f9cb6001a040c09f177e02a40408c128153027c5df83f1000e17ac23f8b5b04ca380c682409f87e2001c2f792cf1a0a379c02885731a1607947018b5a813305f4397861b023502460a694e3052d02061fe809f0132024404087b711262d6c1e192771c063c1442b8d03193e20a441f8cb72a4e055435a89111899027e2f483c512123c1466582c701022d6c60a8383193d0266686827f1e0a02048c4409184d60b1c6eb82b281031054048811b01020efc8d083368123546462783c105fa0cdc685408f878a1054782811b1b3a327a040c3fd1b2645a442a8a4501020ff46c9916910aa29146d28c4f0c1a345a040cae911262b2203fc9a51a3101ee2cb973480eb3ec42a78f8080633d942a78f5c80534b5c003401780524c1c01884b7002e001c2af8446806300a49838031240a02e2018d2050062001a02fc1bd052e580c65240318062170c00b85f30c0500c602f837500ea007c00b821702fa00c4397856100fe01ec5d3816d199901ee1b4884510921fe4405807b07ea032203dc6030b8a17045e08dbd1771017e1ba8075003e005c10b817d00be00c4397856100fe02045838b5f00f62d0a040c5c70ebe180203fc2b104b20b2403dc5e9243a495a02fc007271a2d6a02dc115000d00ce3018006806305f40cd81490aca17542f582b104b20b241749257100e211c1b1831f04020e1c10282ac8053005c1ba8029006600ae2f5800680530dd403a80170dce05240cd802906ea01d40a4819b002e1b9c8eb930702e604bc0519412805318ac04a4017a58a005c00fd2eb000d005e983801f096e005c1ba821702fa342c665844f1a31007e1ba95c30dce067cb03801da9ae001a00bd30706ea11cc16580b8801f17a40d3400da392081a003c00d082a001c04780f0800f005c072807f0526003c03d818307ea06cc0068007063e1dbc00e80f7004e179c15d8195042a049c015401d8ede001c00b80e5078e01fc149800f00f6060c1fa81b3001a0c7c00e81d52e261ca4402819f168e0bac00f401d8ede001c00b80e5078e01fc149800f00f6060c1fa81b3001a0c7c015812108021ecc00f94812c221b3c4028807108e0d8ca6687c0802f005c006824d002e01fc149800f00f6060c1fa81b3001a1054003831f0ee25204b0886cf100a201c105884707960d8c3e08217056e253c015401780fe0a4c007807b03060fd40068007066203dc013808f00b6179c15d8195075247a2007c00d001e03dc00b80271b1e0392007c00f0f66003200bc00f001a062c0ca81b100fe0a4c00380f71b12009c397808f00be3c243b781050055003e03f8293003e001c006818b032a06c4007802b297e23d43fc883f02f6081c0728701000e5a948cf80dc801f007c006800700fe0a4c0ae82bd0c56009c07b82a9024217942f983f70ee2062c0ca83c90362100c20a831f0416083cb5280290fee146c478884b11661e6c128920f0d9e4a6a006c00700fe0a4c006802b001e009c00b801d003e057431582bc803b0034015800f004e3c2400bc007003a0efc03f829300f6060c15a400f800e007403f829307d6252442a9169027e01fc1498007003a003c07283010502065401880f707d6252442b883f077e0c7c19887ab003e057415e83390052056c00b403180fe0a4c003801d001e03941808281032a03dc1f5800d005603743df80911c7617d4380802903fa0af40188ecb0af209f2018c07f0526001c00e800f07d6252442b883f077e0c7c198814d002f0bc419d400f801a00ac206801d000e01fc14983eb01fa0cc400782bd02ba007c2fa813d01ba2fd471d8195046200a2007c00d005601fc149801d07d6001c2f9800f002e03745fa8e3b032a07f40144017918a003e00e800700fe0a4c1f5894910ae20fc07e800d0056044c00780310329003e3488206801b001c00e83bf0552005c03d800d003e003c1d84017800e0efc03f829307d60c7c13c82fb03aa009c3b7808e801b026400e800d05f6009c047807f05260fac0038bf50185003604c807f052600741f58007001a009c047812d0185003600e8099010210440db87770552001c07e80d9001a083442a882d002e0aa403f829307d6001c19886cf0c5e0b04197825112020eec06e83e1013d020600383bf00fe0a4c1f58331057a02a4013820d0a5a215442b885910f2239c3fa813d01ba04b40ca857300521cbc79486cf00fe0a4c0c38f3d029a152c0d785df01b213ec27e808109fe161c274827c815301fc14983eb000e023c3f3809f825a065204cc01d00fe0a4c00380e505e609e403d8099082217d41f586a510aa20b442180a9057a19c43978f290d9e027a054c855105a007403f8293000e0394179827900f6026420885f507d6108c04fcef32591026600e807f0526) (ReplayFast.packedGroup 6 0xf6c4398791052e024200cc01907110a5ea6796a32375083614980fd2a3a4b5c08d819f04de0c0c041820d1ef90a4e07e809485232edc1818b80851f0bbc388428585de160a141cfd903aa3f2a140c1d51f2509fe12982a1125a07da13ec0fd04de046c2b5872f181230bc58e8c2d0e0a2e0213cc30301062edc3ac8cfe84df30bc60195cb170109b63b4809084d73f640e08fd081af09ac06b8bb684d70c0c06b8b8084cf3e540d78f9284cb3d9c08882ef03ee099401181c9035240c481a9317207109962678023039206a481790330a8e1d841738251299d07de07e848703ed097612e8c3305fe2fc212ec2f505f22f8a12ccdf900b9094e129830305fe3122129c2df181109463d881c2846f33c41818c1c807708dcb848237212a0944129867d24220024a768fb50c9a00ec9028fab28ca3e0c3b08fbf04b21d9c7de42598a560d8433a828f11b2476422442538cfa484400494ed240a51940118761210a4444895823b06c219d4010881f112a0a3c3b3912884a308dca328761049b186c0034239800e17ac9524237846e07243b48fc0846f1da4899423184623ee40e4912c846306fc0e98fb684571e7c457421b9102078210cc09b254e1fb407a41ef83de001a10bc447000d08562f5921e841f4e844ad8138841b330c0c18bb6817f0c941ed80132dae096c05f943f080e03cc14e420b9bd24f2c6ba91dc840f0f441e78b26840b1b94458939084031d0400341fda24e06bc89741fb838244920fbcc0901ef03dc01341e58eba066c09a9119224e08e4884408788e6021a0f0c47305a10766239844483af11cc22f40238922008a0eac48f0045020e041802283a7125c01141d18af2008a0e4c485004507062418022837f11f401141bd88f6008a0d7c477004506a624d80228337125401141958a1e08620c9c16b03a102ae245825c805f00bc055417b9126001a0b8c1cf10f505b62e392e5007e45fa0b0cb6d2c0634b20afc11b2e22029a006cbcb01d22db466a800d19ed04d6244802281d303a4003410da5da146c23a40e98f625cfa01cc31300260c62006c0070bda1ec409a82a92af6070c397876102be003402880e9021a00e2006c18307ea00320afc3c3000e17b420a80270236043419b830302bd04d600385ed0f62074c0b6961f026a058460e413582da587c00385ed026a043463e4135800e17b43d881d305ee04d40b0c161134d05b64a387f682c3001c4f38135090e009c28880230afe03c460e400d801a1614218403987ea00e46198c7d17e20bf40e240398786001c3d883f52af600e40af82fd066e071468e415f984605762b98c1c82b715fc01141558fb2046cab180a6829f01bcabf41498c12001a09fc54d0a96422209ec50b000d04be843854f226104b62e182a12eca138a093c503004501e60038079240a127434591f10243170c96b41178b86001a089c007020b1a2c03c85eb23e103de18182f918e503c617b8c7c81d7058413540e58b56169c2ac855b06fd036606c81a9035a3e1a06fc01b002a03ea068cc7301a2037a06ec26b0f76295206cd04303563dda06ac15f0972008a068cbb7030a33da064c00328ea130c90f40b9881a483c14a86c125b6582204cd17103ce281c04c827b1275026670e8e0501a10036006971706ed024625b80b9004501fe03b93d680bf11e4011c023000e0324255807f01322d6c1c3893900be0244b5096031a0d03260038099019203543dd85c52e2205d41c294d905210356064805100fe02645ad96a51a2d032613780d500fe02645ad80c91a2d035600387bd01322d6c03f80d5029a580c4548d1681ab001c3de81d680ff1fdc8b4800701aa1ef406c80dd00fe543c053407f9dbe43c403f40dd800e03545df89391a1615cc682407f80fe332a06cc0d50fee45a400384ab2e2203645dd85731771036600395131a3212acb088385198d0356199800681875cfc00340b5aa1e001a056c7bd000d02660038099004655841c285d10f7a53640c58d1919961aac39b80010c420f5ca7180ad13d61004217876100960e1caa98e090046551c04a83d7036a168c1628e330ae63032056c925177d02660119561070a17443de94d91a32332c3558737000252f4a6f859f0c12133c3ad97328047008c674408f8a4a001a011c0072aca008a040c9e7000d008e68c8081004e008c72980d5004602d41f88b892d0a3692011c0d9177e023c53f808f016a5adc8b4885500462f72047c0d90e5e030c05a808107e21dc40038415156e2a642f280af03662afc0478b5b0b7e0a0c0b8826d22d223c408d8ccb1dae58443cd85eb01a613cc0be86cf235a22149028a4c811f020454c8099159202b405a8c5101865a2c665941d1dc607e4744808f033208aa04cc081016a030c0568c51000e379c04c8ae081b3020401380d5816a313c2f2800701860fc46d288570ff23b4c5ad84150102216c3f488e710aa23c418085ef0f2a1e6c06a811b1b6a332c20487512bce4d4406980511c2a341496784ff022e27ac05280eb0c7903561f880c30f36001c2f7879513d607dc4a08ca30fd6341205ac0ad1a2e02d48af8b5a816f13ac1c440b5816a02dc66583c501aa06fc60940d590ae001c0408415016e332c42a88f11b6a046c31287f9019336f468240b7816e07ea061c0ad1a2d02de05b8bbf07e2252442a91692d6e)))) (q (q (ReplayFast.packedGroup 6 0x35cc697800f1a3a01446f395751a59003e2e38e0718b635cc697800d2b0634b42928cf7018a52ec0e5839d074205940b5800f179602bc640836b1489003ea5d839d0b8e072c2f78699043a08d2006c00d0102004c069800f0222027c02e8119001a149c17787dd082e215442b91690ff22db46978bcb036258440bf80eb1a5a05842df815301b5003e08c805d0026316c0068081001a3b8c0288119013e034c02e87dd0062003c5e5403182320174697400f83660bbc069838b10ae20fc42a88f122d2004c0068ee302f6068c02e87710bd2003c02396112aba07c40bf81810cda02c405e86a30d7200c442583210fb500c61cc825504e20cf4018833a817b239c2c4878104ae1bac1a540b182320174696400d80ba02f404f805d0232023c0588007020a2694006410580ba046468e8119013e01743ee80b105de07145b640d380ba02f6047811919ed02c608c805d011e33dc003805d002604642e39543029e1444304847f0f6e175405e8129260a068c05886cf0aa502f6009809f00ba046400385c72a862f2c047814f0072144423f85d50c121edc17780bd0fae068c05886cf059e59ec0ef8c26817b069c39e40b1800e053c288847f011e00e40a881050baa168c30487b70232027c2e3954300ba1f740da801305de1f5c0d1838b10aa45a40698133017a2f2c251817d03ba1d7c1c48177038e050c05840d381a60b340ed81df16fd04160038511024604a4a5d839d07420ae40828959037b13c46fe4151829e001c288847f0baa18243db805d002604642e39543013e054409493050346154a0a8c21f1f3a188c6a581ad257641520a7c05d0232056c68e410d8ec2043208cc25f000d02962e3822480bb017405287250232112c0e84119800e143c725405d814a367400980d100ba027c0478118829b47c4b4b807703b9046617781850bc60e0c0fa83ef029d03463088006814b01740c285e30a92023c00982ef01d60294153811901a205440478647041a023c0a682bb16ad054604f808f000e2694040819f02ea082481f40d182320bbc02e80070026023c07580a5054e152404f85c70a1e5474068411985de0174009808f01d6029415381850a9207fc0de820702320204009824103fa2a4c0628e3902a2481c091839d074205aca2582ec8233001c2a4809f21ea41d40e88511023204a470592e48233254c0b2883d0231081e00386b5018a243a0fec0070026090428780c502a207f20dec573037907fe1778013011e017407580a5040e07fc19b82190ae62d3a10cc08f041206142f180072e560ff41fa857319e6269465f41ff85de004c047805d01d60294103833705de004c047805d01d602940c285e30102023c009820d029a302c6258b5703fe16fc16182ba841b0ff45a982bb00a107d62b98cf0837b023c678414d811e004c0038b331872326c1e689a50102322c649925725224452052ccfd03460cda02ec0a500ba053404f8bd302f7001c3db94d32381053604f8b0e80bb029404f8b0f02f6001c2e3809f0a1e54745ea80071c72053406280130efa06f40d18549013e0bbc1f8805d00a2106442b890f105220fc35a8911170105ee052809f1b3a2c3a052c09f000e07d40bd81bd041a05340ab8bc50b8202043cb83830ce62f4c177838b10ae1fe400385bf1af2356405286b50a1e0a1a106c09f05de0e2c42b87f92c062f4a0fac09f011e2edc04f81f5178a01442de82ef246107d60fa81d083fb4e54234809083eb001c28881f503f74b0400341f58896001c2888e4a829f04440a741bd813e023c5db41b7800e143c9f7416fa1023e2411d908282cf1da406a41599f4243440de90dc829f50ec1ef412599e215cc67b4115a5ae0172088c3c307822c9a080c1c11f2903be1408f9881b309cc5078a0a81af07240d78fb4817307f40ea81fa80e3152c85a4031824a05643e1402f822200ba00cc167000e03f4177803100e20234aee800b01724dac4fb801904a502e601880fd00e25774931407b80f604242c9854f0a96422a03dc16f0a9e152c8024071806201ac036806701fa581c03895c302364bac177825303ee0b9c12d93e5050a035c14881851ac501c62f5803101fa0bbc1c4825303ee096cadb808d283601b4aa0807b0acd00c605c80fd05de0a3c01885eb0c12045455980710ed2053c4cd821880e31d7c2374031851e02e407e811b04a606dc03880d9021e0444018857301de08da06cc6310ec24d5c048407185de02e41478071071204040db90cd069e0362080c0b9071203f408d92eb05de07dc12d81b701b20d14137840d1b320404789886f012106de4e0819e82df40dc2a6900882cf001c28580b881df13fc147809b0172001c177838904a607dc12d80ef069e05bc0b39165004a136429440ef8e4a17043cb85430a3e01ec22987690fca009205cc00701de02e412981f704b60bbc1c483db287e0a742668351069e150c30c823681df06dc07780fd01724a0cb1f80d709fe094c30681f70526029406784cf254e01cc02f876104a209e413e41b781de035c14982651ebd03be12981f704b60bbc2f781f501da03bc0db80cd003107d6206966903d506de0fb82ef04a603b4077801903ee07d405c82ef04a610342f785c3098a134c54b91908173094c0fb825b0b860a4c177828f041a06dc076840d01de02e400c80cd0712) (q (ReplayFast.packedGroup 6 0x96c26988bc80eb008c0a980ca809f082400a846d01dd005698b8153002a013c341822b00ea0214071811709c6462c03b81f1271d038e0958005099248146a9938f0056045c02d85b0810b197ca3a8ee70c8101d68c58009271e01d40d394770262560203ad7830986462c004938f025648146a981df08b203a48db404f802a04ac9028117010a133402780e329f252e40aa816f035201d411e82431f4d038e902812b1aa6133c26684c3022e00ac07a82bf01da3b1c1cf83a50b620394071838881eb0c6c076c42d02f5038e1ed83871d8d013e04284c30006069c32f804f042229dc07f868701c600ac0ef838f2645038e26680e1822e07440aa40d982ca07ca042c015010a036432f8ee703850366042812b240a038c08b81210211021609592051a8e049c07140158256481406c80150d6a133426384d90cae184c042804f2d360844a3a8617109e077c34380e101da52e4053818701e90216902812b2202038c08f810f004d00560959205002a021401380830d8606948808faf01da3e920d2c12b022e013ca3a947702625604084d4f92972061c0aa4085810a04ac90284cf0212069c027821128ee04c449681a1269656042cf895b2972242c0f581f48213021426784c30256481406c81171aa60a8408486c105ce00ac90f85b108b2156c58a89f68213440412e8026810b481409580d90c3a197c32d92db1aa6440404282e70212017407b80ad0ed5042688080e30212009a00ac0150c3e4e3c34180e90dbd00568c58009002a4e3c01592050256036422c820f034a487a115c65704e903d688d823f0d8503b6070819b04961b0a070c0f501d903060dc817901820382049c4a10086024a040c4b30101089e0d5906a844b04f406a407180e2000210fc117031d05be0b7854f1fae447c11d910a82a343742a6907a816f02dc0a8400f801e174a10cc21916da33dc10ec7dd1c0508660078bc51a422d84676824909e21dca10ac1d1023507de10a81f70032094c20396eb015e08b49ca805e842b008c6b880d682db045c0b694cb01dd07360e381d683474cac0ba418d842a06a40b7418783a6068c0cd854f1f110616110803281671d7c0a44013830a004c35380b31c060ee468f4185830e06340c28b030ce6380c5e24183839a33540c18bca83833de40e08f74842b3e140ea8f88841f12fc26080ff08ce0092086c02b0219083605681b084170c6c14d8038810f0914016c02d1be220440434145809a05148bf961a84131da4103c0c32e11017608b84c300b9068e0cd81d31fad054e0d18119274206dc069815282230444b3d40b381662d120e4c407051106fe0e48fd1037e3f520e4c1d30392451a0d1c0d3022e068c0ffc1ed0121068e069800d006600ac107405381ae519402940afa40a02ba082c1a3039204120d1cfb703823eea05cc0b9050505b63b481a282a33e640e490d48167061c0c18b0a8037006c059816c8203188c936402382a2449c0118fba81df03bc0d48023219102de0d48100810302dc040400b84b6133c33f8679099a53b4a3a800b00120afc9b941fd805607e6056817a83eb0ffc01341f18056169c2cc95870d5e159c1158176824f049c013406180c221aa0f6c76902910286006831a800f028400340318062001a023c047000d045608a8006801f003c00340a5814a001a0f4d737000d079e105800683bf0854003416d82da001a096c12d000d076e8ee800683af4f2c0034195832a001a090c121000d071e1278006838b54dc00341c39c86001a0dac1ed000d06ce48f80068363386400341af8aaa001a0d3d765000d068ea6c800683274de4003418fa55a001a0c5d2b7000d06068f3800682ff17b4003417d8bde001a0bdc605000d05de300800682d717fc00341658bfa001a0a9c15321a6066c86a4153837e070486f4151835207547da4147828e04e2073c0070d0a170c26e80e701fd053e27794fa8283001c2e18679044d04fe70b8006826b01b49eb407b80f6009a099caa9151e375c553405f896a017a094c7c5000d035e09480d7224904be97d81d68253035c0118fb682470b8409b4049801a010c0244105835244ba050c0a10136479a07ac1a903363ee2076cfbb03a644d205cc1a90046450205bc1d3037e04d47e14049809204ea057c25b10320b8a054c13b09b2035204cc13f025d019e00385d1255a35ec05481f90ba20264a5d80670a16133c2f78605016e4e0c03980ae816f17bc3028077015f1da402f40a9831602dc04ccd7b22be17bc2e8839d2bce079c0548099255902a62f7839d03ce0f741f281e9074a35ec8af85d1031606d49d48141020a4e3428580a901ea3a2407680a1015e2a9490f8241272a02e207ad15f1af6019c1ce83a103d217441ee87d7275217bc0f38141020a4e3428595e701ea17bcaf3829500be00c417296a30cfe56649ca82588153062c05440cb84a6009a04cc5c70bde032c3a784c5062205040c78957013102e63ce80b8820b48b429a819280cf019c0348d552bba4b92033c5ef2706079c033839d2bc9036e00c8026806319e435094cf26f21d8401840d38a1e001a05ec00d0275021e0168245010d02c6133802303924312057c0a101361392040c0811f8a072489e4081804606bc7e6405d8ab253e2023c5ff0c1d00c621e81c32661004e5d981831981003e6ce852519ee) (ReplayFast.packedGroup 6 0x522002c06b000a06fc00c801d2296074c7ec401d8352066c7ea401984725c22002c0190172001483d96e30a7606ac1358d7d00ba1daa00cc1530032116c0ac96e30a760134a7681e9001f07440074019a0f600640d58fd080330064004921480330064a768117099a054c00e81e902a2055200ed4ed0986133c0a9800528ae5c240ef8db9004d00661038158802b043c055400f823606bc053400b801e0054005813d00f20242005c03d02a6007410a800b004600c400e800f022e00a4266816d03ed002e00780230ec2005400580370101002e00a800f00461d840d9801d0016028412980d7034e00ea005c015001e008c3b0813f0a464cbc2b581b3005600740a9800b102e033499d80bb02da014c0cc801880171d840d98651099e069c09686a11d8e00e400583db032e0e22011c02302a6007400780150122017c26684cf09860104025803d0106353c0e8811b0056077c06483a51d8d010602f815301420102025c05f0122069c0a98ec707b605d401e80830322070201ec153004d008e027800f002a008c02f84cf099a054c00e80550081008e027806702a600740078015022e1d840188023021a057c02a80750cfe00f407b809901ae067c31184cf09860e0c146803a807b0b9c025826301b60262011c01d00aa00c40078761009e019c0a9801d002a01a408d80750cfe008c01e809880eb1a8432880b080d3003c3b0804f00ce054c00e8015005615ac01186a1272a194440b80d7004e033c129402380461da40ac40238c3a00c40a981a729da27dc970803b004603da027c067003a013c02ad15f0141013e00780150122020432886a10cfe00c43b08153003a08c401ec0db009603da01bc1b3027e54bc143401d841a045c0fe815303a2056c0af8d1c803705fc7f7400f80aa00f4035801500ea01a4258844b003a00dc007801b010a25140068137018e013c03d917680370034062801b0445021600a801d007a01ac03a80690962112c01b800d001e021404c872f0ae62f1463e82012c8a349a042c44b16da34745e58c8102ae495440287f901d60582007c01d007a01ac00a807500d212c42258037010a003c5b68d1d179632040ab925505ee201467b87f901ba0582042c4b1089606d4092857301e100de01e806b002a01d403484b1089605cc00e960726d6504c01381f5033a00dc042808d09f20be4053857318f900de01b8038811b400c815878b03061534b4d8381023502166f4825d0f1501ee0068827201e13bc85a406980ea07b202ac075043d007603a8117031e007401ec0750241007600e800d2c0e067403a8037023600f400a80438ebe1a2201ec075029100de216814880470b9c2038626803b01a40a980690146007404280550086005401e807508961134412807b03de007c0468037026e008c93980170d12003c67b808f1a3900de0348055038a175403a81ef011a005401e807b003e112c00e8085006e031c06282e71bd2005c8bb86890432209a047c21d16d9008e011800305b61a32046c075016501ee046805500d2028c41284070006113403a80890182112c01e92730d0a039c0e780c500f5023602a80690146209403a80892cbe00f49398de90006031c091400380065a6ca128de880f701d4b2f82d700b6068c1b64069810a0154021801500ea0254a09808d2c76113417380690406048408d807b011e026203dc2e7023601ec047c1c929ed021602a8043002a00f403a8401010a023c04a9413011a58ec2268deb05ce01a41088203051215ac8bb8247060a1c0c5794085811e100402a8043002a00f403a8117012a581ca09808d2c76112c2268deb05ce01a410882030eba1e2c144856b01322bcc0aa800f02061364b20822e80ab005401e8075096201aa01ec07500aa00f203ac0d3027a025202ac4ad00d500f601e8075010a0b9c02a867f080e078a042c03703b6168410b806b82a6025201ec1170c9e08842708037007a01ac173869f032605da01ec03d038a023203ac2030281001e003916c80970b9c20382e5075e09848ce87c88083041413f8026802b0054057844d089604ac0258085008204f406a807501c6085c05e81130195038e8e982170056053206ac01500960214057812b0d16010471940af802a012c09e81c70301021624f82d50301012e00a80850082012c05780d481970284065910081ab028410b811324e502be1068014810b005403cc13d03d9012e00a804b00f219f442780ae80f3031c03c806d2bb901e602582250029012e0958041002a127c08b813d019a02ec22684c900964b14719404b80565a2423181cf0ead0106020804b2e8a0054042812b00f210ea03ac11701fe213cba4404b80820054042812b00f204f40e18d470875010600a8085027a01d430e846108ca012c05786b51aea184c0c085a709820354020808d295e2094b58809f064e052c4f98373033d02be09e81cc80eb005409e8075022e03fc32c818480eb045c03a4085827a045c33e849f0ca603fc03ac4bf22aa35d40ed404f838e079a011c0ff14ee084200ac1530046082400a901501dd008e1048015240a054c01193a129f252e402780a7001e046c16e81dc809f06340b7854f03aa06a47e4402382a6082400a8095004605b406a402382a6025402786830056082400a811703f248140f28153004603dc03a899d015e))) (q (ReplayFast.packedGroup 6 0x1d9c29e4003800200ac0be800f00060044311803f000d000e001817d0016003c0068001022600ac08d80051a96001cb4b834f23e21a74719815c801b0004015817d281e05a40b1883d002203641ee8d5f0002503c0b181690022457c3a7800d014201cc388401180064fb2007c00b000200ac0be8d4b001e0d4c0ee400b801600143b281b0801f00ac9d084a503f5002e000802b02fa004c00787d523e218a4005803300a1003e00085950b3e2244a0681cb073e003c0ee814b00da1d3a007c003000200ac08d817d0b3e067c13194b9020e04f4005800f01420042009c0030002044c015811b02fa05d40038623033e098c03b847100fe52e48f8800f0c3a1a74109876b06e638cc0b2820b00231c4409940078006044c015817d0b4207749d081350a2e129403681db0c32238c00382e70dc231f2000c01100060004015811b00860522008c13d00090006015817d033e004427f8379000100460098011029200ac0be85950b3e352c18a40138026052400a826c802704f40094015805605f40074011805605f40078011002604f4001802b02fa098c8af80a10e220032009c003005605f43118101016253b405b4011800600ac10a817d0056167c0948e0b2cf90006001802b023600042a580030056046c86981651c5d003e00196070339002610b80058012001403580b68013001403580ef00060044007846b001254c40e8815e8023000c070800f8006030c090875f012a00140778003240a05ac0568095099e130c00880772316003a008c02b0ad209340a281dc801f000c01580770ab6011c1d588f3041605e2002c0030ece0014086800e800b1da441d800b00d61d9c001800528ca0564a76804d2e623f747bd852f18390036013800381a6000c00681b721be43ac00884ed21a9004600d800d02320082006c119001a004c36780030022027c068931f21aa481c0148b81029e30ba001c0d3003e00443478017002a000c3678119013e481c0148c2317020624617401581a60242001c01d002e00b415481190022027c0a980fd0116009408e88f9002a008c0178fed124e425c9069515000609a405f82db033e429c030906e805f005c27680128047034c0a98025002a016c045802d11f2047400e82a90232004404f80fd1fe6249c84f951500060d3c0114025802e004c0de809c802b005c347801d0026047401784ed219600547f940178232003400b40218a2e0082006c0d3001a04d40a340178d1e00440a980170942009200bc011002e00860168119258a0034173811d032900760168119003a054c069800d01fa42dc7c880890042145c96284a727ae42cc85c82e7015604747f54021801a02d4010876921710086006803520d642d405a80d3216e00443348063003e21dc41180310d52581436f80010d0a00a401090a4806300340184035813e04640cf8359001a42d401682a902a60dd41bc90a500e2019433b812f045100c685e8013001a13b485a402f9fda435400a90c4805b00b404f80d3003e2e04617843917e100b6016801d0022054c069800d027204ec7c8829f1aea57ac7c7402d82a6022c069805b0292004400687650ed21d7c014823324e600c4a8a40298c52002a012c0d3001a02a200ec07d0037004400bc00d01a604ec0a484d902cd0046014801102a6034c07e801703ba006c0d59075003a0244837946b00b2021c833401d802e00a400d81ab002200d483a802f20da0034069813b0272026c04f815300e6127c07d9073055218ec1258119258a4d5c8348663040a139a00dc00d01a600a409d801703ba011409c809b013e054c7be801b00e603ec012814303de01cc04f935723e61f240c1401b8052006a00bc029003a005c00d401d81a6073200bc02901a6005c006813b027209ec4a9802d035a3e3c04f801d000219d401a815301fa127c21d8f990c761a4c10d88b4805b00340698029027204ec04d809f0882005c037827b006a004402d815301fa3dc4824802f047e015c826802d0092411c01281210046000a01ac00d01a600a409d81391f2e06ac0d6907104f6413a019cb811812375c611402982a6022406981c7005200dc009402982a600340698029026e00440e380fd03c2045c0f781d7018e079c44184ad022a45dc45b827721d215bc28b90d68053034c014401181a6054c00680fd216e42ec00890b9006612b425390b30c8a00e4807811d1fd600d40ec821b10cd00e600690b501a613bc85b4033801a034c09c813b1f22089c0d6827b20950046006815301a61a3c019813902763e4404d899b044e06b4008904a8067003406981c702a6022401990b5006f024c0eb4033801a034c85b84ef201e00a608e81c280470e9c20391e28037034c0ff4013804606dc06980290026426402d813f01a6003400088271b2d004e068802902a6034c0db8091016a02240b984b1006600dcb4d8131012e37a41a180a5022e03ac0c780c7003603cc212838300b61ad40698117031e04fc2a0819f002641c200dd69b068637a432f834901a6003449681a105160a8c07c817106be1a3406f801a806f054c06981bb037220946b3403381a601f40db809080634d1400540298ebe02d2011c0d321a5006e0a981b5001a034c09c8233022e00cc2ea93671dde006c3148137001603140638c2f02160444604401d8ac64cb200cc005094a) (q (ReplayFast.packedGroup 1 0x40018005000e01dc95f967c800f00040018007001603644108004801700ac2ca859f0a2e005429e87650031001e0018001005616542cf9709093e) (ReplayFast.packedGroup 0 0x48005027a062c015817d0b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38761 : (runProg 6 (evenMask 217) (s38761,get4 s38761 0) p38761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h44 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R (R Z7053 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z906,Z4511,Z906,Z906⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u108 108),Z6184,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u12 Z159 12),Z3691,Z7314,(R u12 Z159 12)⟩,⟨Z1117,Z4755,Z1117,Z1117⟩,⟨Z1825,(R (R Z5573 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,Z3980,Z7489,Z356⟩,⟨Z1215,Z5060,Z1215,Z1215⟩,⟨(R u39 Z2035 39),Z5752,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z517 12),Z4250,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u92 Z1440 92),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6030,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3180 u64 64),Z6766,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7086,(R u65 Z31 65)⟩,⟨Z957,Z4563,Z957,Z957⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5403 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R (R Z7409 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1144,Z4783,Z1144,Z1144⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R (R Z2677 u84 84) u120 120),Z6392,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z383,(R (R Z4033 u56 56) u120 120),(R Z7622 u64 64),Z383⟩,⟨(R u29 Z1261 29),Z5092,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z5842,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),Z6590,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4310 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5236,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,Z7176,(R u65 Z64 65)⟩,⟨Z996,(R (R Z4659 u56 56) u120 120),Z996,Z996⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6282,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3814,(R (R Z7432 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1172,Z4819,Z1172,Z1172⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5657,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2769,Z6432,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R Z7758 u64 64),(R u65 Z434 65)⟩,⟨(R Z1333 u28 28),Z5126,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2185 u108 108),Z5956,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3028 124),Z6664,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4398,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5275,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R Z6828 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R Z7237 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,(R (R Z5504 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2574,(R (R Z6318 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z321,Z3866,(R (R Z7464 u16 16) u80 80),Z321⟩,⟨Z1194,Z4861,Z1194,Z1194⟩,⟨(R u102 Z1973 102),Z5707,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2835 u120 120),Z6472,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z484,Z4202,Z484,Z484⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨Z2234,Z5992,Z2234,Z2234⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6718,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z768,(R (R Z4453 u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1534 93),(R Z5321 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,Z6893,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7066,(R u65 Z19 65)⟩,⟨Z927,Z4527,Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6196,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z174,Z3725,Z7341,Z174⟩,⟨Z1125,(R (R Z4764 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u44 Z1829 44),(R (R Z5583 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z6354,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3994,Z7525,Z363⟩,⟨Z1229,Z5066,Z1229,Z1229⟩,⟨(R (R Z2056 u38 38) u56 56),Z5774,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R Z2967 u60 60),Z6556,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z524,(R Z4256 u84 84),Z524,Z524⟩,⟨(R u92 (R (R Z1460 u76 76) u84 84) 92),Z5212,(R u92 (R (R Z1460 u76 76) u84 84) 92),(R u92 (R (R Z1460 u76 76) u84 84) 92)⟩,⟨(R u45 Z2300 45),Z6038,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3195,Z6773,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7101,(R u1 Z36 1)⟩,⟨Z962,(R (R Z4574 u56 56) u120 120),Z962,Z962⟩,⟨(R u92 Z1643 92),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2512 113),Z6246,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3769,(R (R Z7415 u16 16) u80 80),Z255⟩,⟨Z1148,(R Z4788 u84 84),Z1148,Z1148⟩,⟨Z1856,Z5632,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6400 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z4042,Z7649,Z391⟩,⟨(R u93 Z1287 93),Z5100,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z5852,Z2146,Z2146⟩,⟨Z2991,(R Z6598 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4322,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1490 93),Z5252,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z6805 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z7189 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1005,Z4671,Z1005,Z1005⟩,⟨(R Z1737 u38 38),(R (R Z5460 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2530 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3830,(R (R Z7447 u16 16) u80 80),Z290⟩,⟨Z1178,Z4828,Z1178,Z1178⟩,⟨(R u102 Z1957 102),Z5667,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2779 102),Z6440,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,Z7785,(R u65 Z447 65)⟩,⟨(R u92 Z1344 92),(R (R Z5134 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨(R u124 Z3032 124),Z6676,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4407 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5298,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6118,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3325,Z6846,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R (R Z7294 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4696 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z5525,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,Z3875,(R (R Z7474 u16 16) u80 80),Z332⟩,⟨Z1198,Z4866,Z1198,Z1198⟩,⟨(R u39 Z1978 39),(R (R Z5713 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2839 u103 103),Z6480,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨(R Z1384 u28 28),Z5177,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6734,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4463,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R Z5330 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6158,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3395,(R (R Z6932 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z7073 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z4534,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5377 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6210,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3738,Z7386,(R Z190 u84 84)⟩,⟨Z1134,Z4769,Z1134,Z1134⟩,⟨(R u44 Z1833 44),Z5596,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6366,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z372,Z4007,Z7568,Z372⟩,⟨(R Z1248 u84 84),Z5071,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2074,(R (R Z5779 u56 56) u120 120),Z2074,Z2074⟩,⟨(R Z2972 u60 60),Z6570,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z554,(R Z4270 u84 84),Z554,Z554⟩,⟨(R u29 Z1471 29),Z5224,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z6048,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R (R Z6781 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7129,(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4584,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6258,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3793,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z270 u38 38)⟩,⟨Z1155,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1155,Z1155⟩,⟨(R Z1865 u108 108),(R (R Z5639 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),Z6412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4047,Z7658,(R Z400 u80 80)⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨Z2156,(R (R Z5864 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3012,Z6612,Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4346,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5261,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),Z6816,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R (R Z7196 u16 16) u80 80),Z88⟩,⟨Z1042,(R (R Z4678 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1752,Z5471,Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R (R Z6301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z294,Z3847,(R (R (R Z7452 u16 16) u64 64) u80 80),Z294⟩,⟨Z1183,(R (R Z4845 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u102 Z1964 102),Z5692,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u39 Z2801 39),(R Z6448 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z465,Z4172,Z465,Z465⟩,⟨(R u92 Z1348 92),Z5142,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2205,(R (R Z5972 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3042,Z6694,Z3042,Z3042⟩⟩,⟨⟨Z722,Z4428,Z722,Z722⟩,⟨(R u29 Z1510 29),Z5306,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6130,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3333,(R Z6855 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R (R Z7299 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z4716 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5536,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6339 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z347,Z3880,(R (R Z7479 u16 16) u80 80),Z347⟩,⟨Z1202,Z4888,Z1202,Z1202⟩,⟨(R u39 Z1987 39),(R (R Z5734 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2907 49),Z6488,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z506 u76 76),Z4231,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u92 Z1391 92),Z5182,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u44 Z2243 44),Z6014,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4486,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6166 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3432,(R (R Z6941 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7080 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z941,Z4547,Z941,Z941⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5397 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2502 49),Z6224,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R (R Z7403 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1139,Z4774,Z1139,Z1139⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R (R Z2653 u56 56) u60 60),Z6382,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4026,Z7591,(R Z378 u16 16)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5082 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2107,(R (R Z5785 u56 56) u120 120),Z2107,Z2107⟩,⟨Z2978,Z6582,Z2978,Z2978⟩⟩,⟨⟨Z558,(R (R (R Z4298 u56 56) u84 84) u120 120),Z558,Z558⟩,⟨(R u29 Z1477 29),Z5230,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6056,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z6787 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,Z7146,(R u1 Z44 1)⟩,⟨Z990,Z4651,Z990,Z990⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3800,(R (R Z7428 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1167,(R (R Z4809 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1870 u108 108),(R (R Z5648 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2752,Z6420,Z2752,Z2752⟩⟩,⟨⟨(R Z404 u80 80),Z4134,(R Z7681 u64 64),(R Z404 u80 80)⟩,⟨Z1327,Z5121,Z1327,Z1327⟩,⟨Z2180,Z5906,Z2180,Z2180⟩,⟨Z3019,Z6624,Z3019,Z3019⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4364,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R Z6098 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3303 124),Z6821,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R (R Z7200 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z4687,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3852,(R (R Z7457 u16 16) u80 80),(R u39 Z310 39)⟩,⟨Z1190,Z4852,Z1190,Z1190⟩,⟨(R u102 Z1969 102),(R (R Z5698 u56 56) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2809 u56 56),Z6460,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u12 Z473 12),Z4184,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1360,Z5150,Z1360,Z1360⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨(R u124 Z3080 124),(R Z6710 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4443,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5313 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6138,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3351,(R Z6873 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z7305 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1111,Z4731,Z1111,Z1111⟩,⟨Z1821,(R (R Z5547 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3884,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z351 u103 103)⟩,⟨Z1207,(R (R Z4900 u56 56) u120 120),Z1207,Z1207⟩,⟨(R u39 Z2001 39),Z5742,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),Z6536,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z510,(R (R Z4239 u56 56) u120 120),Z510,Z510⟩,⟨(R u92 Z1396 92),Z5192,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6022,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6758,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u44 Z2446 44),(R (R Z6176 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3452,Z6963,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7056,(R u1 Z8 1)⟩,⟨Z907,Z4512,Z907,Z907⟩,⟨(R u93 Z1582 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6186,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z160,Z3694,Z7326,Z160⟩,⟨Z1119,Z4756,Z1119,Z1119⟩,⟨(R u44 Z1826 44),Z5576,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2613 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3982,(R Z7500 u64 64),Z357⟩,⟨Z1218,Z5061,Z1218,Z1218⟩,⟨(R u39 Z2037 39),Z5768,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2953,Z6550,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z518 12),Z4251,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5207 u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6032,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R Z3181 u64 64),Z6767,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7091,(R u65 Z32 65)⟩,⟨Z958,Z4564,Z958,Z958⟩,⟨(R u92 Z1637 92),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2509 113),Z6240,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3764,(R (R (R Z7410 u16 16) u64 64) u80 80),Z244⟩,⟨Z1145,(R Z4784 u84 84),Z1145,Z1145⟩,⟨Z1850,(R (R Z5613 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6394,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,(R (R Z4034 u56 56) u120 120),(R Z7629 u64 64),Z385⟩,⟨(R u29 Z1267 29),Z5095,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z6592,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4314,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,Z6794,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7180,(R u65 Z65 65)⟩,⟨Z999,(R (R Z4660 u56 56) u120 120),Z999,Z999⟩,⟨(R Z1733 u38 38),(R (R Z5450 u56 56) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2527 49),Z6284,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z287,Z3816,(R (R (R Z7433 u16 16) u64 64) u80 80),Z287⟩,⟨Z1173,Z4820,Z1173,Z1173⟩,⟨(R u102 Z1951 102),(R (R Z5659 u56 56) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2770 102),Z6434,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,Z7770,(R u65 Z440 65)⟩,⟨(R u92 Z1335 92),Z5128,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2186 u108 108),Z5958,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3029 124),Z6666,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4402,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5276,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3318,Z6839,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R Z7282 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z4693 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R (R Z5505 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2575,(R (R Z6320 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3868,(R (R Z7465 u16 16) u80 80),Z328⟩,⟨Z1195,Z4862,Z1195,Z1195⟩,⟨(R u102 Z1974 102),Z5710,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6474,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4203,Z491,Z491⟩,⟨(R Z1381 u28 28),Z5173,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨(R u124 Z3089 124),Z6725,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4454 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R Z6900 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z7068 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z928,Z4528,Z928,Z928⟩,⟨(R u93 Z1592 93),(R Z5372 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6198,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z180,Z3726,Z7362,Z180⟩,⟨Z1128,Z4766,Z1128,Z1128⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6356,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z3996,Z7555,Z365⟩,⟨Z1230,Z5067,Z1230,Z1230⟩,⟨(R u102 Z2067 102),(R (R Z5775 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2968 u60 60),Z6560,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z531,(R Z4258 u84 84),Z531,Z531⟩,⟨(R u29 Z1468 29),Z5216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3205,Z6777,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7109,(R u1 Z37 1)⟩,⟨Z979,(R (R Z4575 u56 56) u120 120),Z979,Z979⟩,⟨Z1647,(R Z5410 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2513 113),Z6248,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3771,(R (R Z7417 u16 16) u80 80),Z258⟩,⟨Z1149,(R Z4789 u84 84),Z1149,Z1149⟩,⟨Z1857,(R (R Z5634 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6402,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z4043,Z7650,Z392⟩,⟨(R u93 Z1292 93),Z5101,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4326,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3291 124),Z6806,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R (R Z7190 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1008,Z4672,Z1008,Z1008⟩,⟨(R u102 Z1749 102),Z5463,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2531 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3842,(R (R Z7449 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1179,Z4831,Z1179,Z1179⟩,⟨(R u102 Z1961 102),(R (R Z5668 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2780 102),Z6442,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z455,Z4166,(R Z7807 u64 64),Z455⟩,⟨(R u92 Z1345 92),Z5137,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u44 Z2197 44),Z5966,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3033 124),Z6680,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4416,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6120,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R Z6847 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7295 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨(R Z1813 u103 103),Z5526,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3876,(R (R Z7475 u16 16) u80 80),Z334⟩,⟨Z1199,Z4867,Z1199,Z1199⟩,⟨(R u39 Z1982 39),Z5716,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2895 49),Z6482,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,Z4215,Z503,Z503⟩,⟨(R Z1385 u28 28),Z5178,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2239 u108 108),Z6006,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6735,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z776,Z4464,Z776,Z776⟩,⟨(R u29 Z1554 29),(R Z5333 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6160,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,(R (R Z6934 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z7074 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R Z4538 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1604,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2497 49),Z6216,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3739,(R (R Z7398 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1135,Z4770,Z1135,Z1135⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R (R Z2650 u56 56) u60 60),Z6368,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4008,Z7570,(R Z374 u16 16)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5074 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5781,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z6572,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z555,(R Z4274 u84 84),Z555,Z555⟩,⟨(R u29 Z1473 29),Z5225,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6050,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z6783 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,Z7131,(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4586,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5427 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6260,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3794,(R (R Z7424 u16 16) u80 80),Z275⟩,⟨Z1158,Z4799,Z1158,Z1158⟩,⟨(R Z1866 u108 108),Z5642,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z6414,Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),Z4122,(R Z7659 u64 64),(R Z401 u80 80)⟩,⟨Z1315,Z5116,Z1315,Z1315⟩,⟨Z2170,(R (R Z5865 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3015,Z6614,Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4353 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R Z6817 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7197 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z4679 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z5472,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3848,(R (R Z7453 u16 16) u80 80),Z300⟩,⟨Z1184,Z4847,Z1184,Z1184⟩,⟨(R u102 Z1966 102),Z5693,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2802,Z6454,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4174 u56 56) u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u92 Z1349 92),(R (R Z5144 u56 56) u120 120),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2206,Z5974,Z2206,Z2206⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4431,Z724,Z724⟩,⟨(R u93 Z1527 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6132,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,Z6857,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7301 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1105,(R (R Z4718 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1818,(R (R Z5538 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3881,(R (R Z7481 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1203,(R (R Z4890 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u39 Z1993 39),Z5737,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2921 113),(R Z6490 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4234,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u92 Z1392 92),(R (R Z5183 u56 56) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6016,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6752,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5342 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6170,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3433,(R (R Z6942 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z944,Z4548,Z944,Z944⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5398 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z6228,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z7405 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1140,Z4777,Z1140,Z1140⟩,⟨(R u44 Z1838 44),Z5607,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6384,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4027,Z7606,(R Z379 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5083 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),Z5788,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),Z6584,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4299 u56 56) u84 84) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6062,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z6788 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7147,(R u1 Z45 1)⟩,⟨Z992,Z4652,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6276,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3806,(R (R Z7429 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1169,Z4812,Z1169,Z1169⟩,⟨Z1871,(R (R Z5649 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2755 u38 38) u56 56),Z6426,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4136,(R Z7686 u64 64),(R Z405 u80 80)⟩,⟨(R Z1328 u28 28),Z5122,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2182,Z5938,Z2182,Z2182⟩,⟨(R Z3020 u60 60),Z6656,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5271,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6102,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,Z6823,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4688,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R (R Z5495 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3854,(R (R Z7459 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1191,(R (R Z4855 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u102 Z1970 102),Z5701,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2828,Z6462,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z475 12),Z4188,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1375,(R (R Z5153 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z6712 u64 64),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4446,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5316 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6140,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z6880 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R (R Z7306 u16 16) u64 64) u80 80),Z139⟩,⟨Z1113,Z4732,Z1113,Z1113⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3885,(R (R Z7486 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1209,Z4903,Z1209,Z1209⟩,⟨(R u39 Z2002 39),(R (R Z5743 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2934 113),Z6538,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4240 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1402,(R Z5197 u84 84),Z1402,Z1402⟩,⟨(R u44 Z2253 44),Z6024,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6763 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5353 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6178,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z7059,(R u1 Z11 1)⟩,⟨Z908,Z4515,Z908,Z908⟩,⟨(R u93 Z1583 93),(R Z5366 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6188,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u12 Z161 12),Z3706,Z7333,(R u12 Z161 12)⟩,⟨Z1122,Z4757,Z1122,Z1122⟩,⟨(R u44 Z1827 44),(R (R Z5577 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,(R Z3986 u84 84),Z7506,Z359⟩,⟨(R Z1224 u56 56),Z5062,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u39 Z2039 39),(R (R Z5770 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2964,Z6552,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z519 12),Z4252,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5208,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2297 45),Z6034,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),Z6769,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R Z7094 u64 64),(R u65 Z34 65)⟩,⟨Z959,Z4566,Z959,Z959⟩,⟨(R u92 Z1639 92),(R Z5406 u84 84),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7411 u16 16) u80 80),Z247⟩,⟨Z1146,(R Z4785 u84 84),Z1146,Z1146⟩,⟨Z1851,Z5615,Z1851,Z1851⟩,⟨(R u49 Z2694 49),Z6396,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,(R (R Z4035 u56 56) u120 120),Z7643,Z386⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R (R Z5848 u56 56) u120 120),Z2133,Z2133⟩,⟨(R u124 Z2988 124),Z6594,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z564,Z4315,Z564,Z564⟩,⟨(R u93 Z1488 93),Z5247,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z6800,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7185,(R u65 Z66 65)⟩,⟨Z1001,Z4666,Z1001,Z1001⟩,⟨(R Z1735 u38 38),Z5457,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2528 49),Z6286,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3818,(R (R Z7444 u16 16) u80 80),(R u102 Z288 102)⟩,⟨Z1175,(R (R Z4822 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u102 Z1954 102),Z5662,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2777 102),Z6436,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4162,Z7774,(R u65 Z441 65)⟩,⟨(R u92 Z1336 92),Z5132,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨(R u124 Z3030 124),Z6668,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4404,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,Z6840,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7290,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1801,Z5508,Z1801,Z1801⟩,⟨(R u49 Z2576 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3873,(R (R Z7466 u16 16) u80 80),Z329⟩,⟨Z1196,Z4863,Z1196,Z1196⟩,⟨(R u102 Z1975 102),Z5711,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6476,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4206,Z492,Z492⟩,⟨(R Z1382 u28 28),(R (R Z5174 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6729,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4455 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5327 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6154,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7069 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4531,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5375 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6200,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,Z7364,(R (R Z188 u76 76) u84 84)⟩,⟨Z1132,Z4767,Z1132,Z1132⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨Z2626,Z6362,Z2626,Z2626⟩⟩,⟨⟨Z366,Z3998,(R Z7556 u64 64),Z366⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R u102 Z2069 102),Z5777,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2969 u60 60),Z6564,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z550,(R Z4260 u84 84),Z550,Z550⟩,⟨(R u29 Z1469 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3206,(R (R Z6779 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z7112,(R u1 Z38 1)⟩,⟨Z980,(R (R Z4576 u56 56) u120 120),Z980,Z980⟩,⟨(R u92 Z1650 92),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2514 113),Z6254,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3773,(R (R Z7419 u16 16) u80 80),Z261⟩,⟨Z1151,(R Z4792 u84 84),Z1151,Z1151⟩,⟨Z1860,Z5637,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6404,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z395,Z4044,Z7652,Z395⟩,⟨(R u93 Z1293 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R (R Z5858 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z6606,Z2997,Z2997⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4331,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1492 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z6810,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z7192 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z1010 u28 28),Z4676,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u102 Z1750 102),Z5467,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2532 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3843,(R (R Z7450 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1180,(R (R Z4834 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u102 Z1962 102),Z5671,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2782 u120 120),Z6444,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z4167,Z7808,Z459⟩,⟨(R u92 Z1346 92),Z5138,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u44 Z2198 44),Z5968,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3035 124),Z6690,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4418,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5302,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6122,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7297 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1099,(R (R Z4714 u56 56) u120 120),Z1099,Z1099⟩,⟨(R Z1814 u103 103),(R (R Z5528 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3878,(R (R Z7477 u16 16) u80 80),Z340⟩,⟨Z1200,(R (R Z4885 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z5732,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2901 49),Z6484,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z504,Z4226,Z504,Z504⟩,⟨(R u92 Z1388 92),(R (R Z5179 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3105,Z6736,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5334 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6162,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3399,(R (R Z6937 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7076 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4539 u56 56) u120 120),Z934,Z934⟩,⟨Z1606,(R Z5380 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2498 49),Z6218,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3741,(R (R Z7399 u16 16) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨Z1136,Z4771,Z1136,Z1136⟩,⟨(R u44 Z1835 44),Z5603,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2651 u56 56),Z6378,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4022,Z7572,(R Z375 u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5075 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R u124 Z2975 124),Z6578,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z556,(R Z4275 u84 84),Z556,Z556⟩,⟨(R u29 Z1474 29),Z5228,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z6784 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,Z7137,(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4587,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6262,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3795,(R (R Z7425 u16 16) u80 80),(R u102 Z277 102)⟩,⟨Z1160,Z4802,Z1160,Z1160⟩,⟨(R Z1868 u108 108),(R (R Z5643 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z6416,Z2734,Z2734⟩⟩,⟨⟨Z402,(R Z4126 u84 84),Z7661,Z402⟩,⟨Z1316,Z5117,Z1316,Z1316⟩,⟨Z2171,(R (R Z5871 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3016,Z6616,Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4354 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6094,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,Z6819,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R (R Z7198 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),(R (R Z4680 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1755 102),(R (R Z5490 u56 56) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2553 113),(R (R Z6303 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3849,(R (R Z7455 u16 16) u80 80),Z308⟩,⟨Z1186,Z4848,Z1186,Z1186⟩,⟨(R u102 Z1967 102),(R (R Z5694 u56 56) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u39 Z2804 39),Z6456,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4175 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨Z2209,Z5976,Z2209,Z2209⟩,⟨Z3051,Z6704,Z3051,Z3051⟩⟩,⟨⟨(R Z745 u16 16),Z4441,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6134,Z2382,Z2382⟩,⟨Z3337,(R Z6862 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7302 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1107,(R (R Z4719 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1819,Z5541,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3882,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z349 u103 103)⟩,⟨Z1204,(R (R Z4894 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u39 Z1996 39),Z5738,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R Z6492 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4236,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u92 Z1394 92),(R (R Z5188 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u44 Z2247 44),Z6018,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6755,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5345 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6172,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3434,(R (R Z6944 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,Z7082,(R u65 Z29 65)⟩,⟨Z953,Z4551,Z953,Z953⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5399 u56 56) u84 84) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R (R Z7406 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z4780 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R u124 Z2662 124),Z6386,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z380,Z4030,Z7607,Z380⟩,⟨Z1254,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2984 124),Z6586,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),Z5233,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6064,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z6789 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z7166 u64 64),(R u65 Z62 65)⟩,⟨Z993,(R (R Z4657 u56 56) u120 120),Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,Z3811,(R (R Z7430 u16 16) u80 80),Z284⟩,⟨Z1170,Z4815,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5652,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6428,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z4142,Z7733,Z406⟩,⟨(R Z1329 u28 28),(R (R Z5123 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2183 u108 108),Z5946,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z671,Z4382,Z671,Z671⟩,⟨Z1500,Z5272,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3309 124),Z6826,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R Z7214 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),Z5498,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3855,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u39 Z318 39)⟩,⟨Z1192,Z4857,Z1192,Z1192⟩,⟨(R u102 Z1971 102),(R (R Z5703 u56 56) u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2831,Z6464,Z2831,Z2831⟩⟩,⟨⟨Z476,(R Z4190 u84 84),Z476,Z476⟩,⟨Z1376,Z5155,Z1376,Z1376⟩,⟨Z2232,Z5984,Z2232,Z2232⟩,⟨(R u124 Z3083 124),Z6715,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z750,Z4450,Z750,Z750⟩,⟨(R u93 Z1532 93),(R Z5317 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,(R Z6882 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7307,Z141⟩,⟨Z1114,Z4751,Z1114,Z1114⟩,⟨(R u44 Z1823 44),(R (R Z5568 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2604 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z3886,(R (R (R Z7487 u16 16) u64 64) u80 80),Z353⟩,⟨Z1212,(R Z5057 u84 84),Z1212,Z1212⟩,⟨(R u39 Z2003 39),(R (R Z5748 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2939 113),Z6540,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4247,Z512,Z512⟩,⟨Z1406,(R Z5198 u84 84),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6026 u64 64),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3158,(R (R Z6764 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4507,Z883,Z883⟩,⟨(R u29 Z1569 29),(R Z5356 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2469,Z6180,Z2469,Z2469⟩,⟨Z3455,Z7012,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7064,(R u1 Z18 1)⟩,⟨Z926,Z4526,Z926,Z926⟩,⟨(R u93 Z1590 93),(R Z5367 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),Z6194,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z164,Z3719,Z7334,Z164⟩,⟨Z1124,Z4761,Z1124,Z1124⟩,⟨Z1828,(R (R Z5582 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6352,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,(R Z3988 u84 84),Z7510,Z360⟩,⟨(R Z1227 u56 56),Z5063,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2048,Z5772,Z2048,Z2048⟩,⟨Z2965,Z6554,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),(R Z4254 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5211,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,Z6771,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z7095,Z35⟩,⟨Z960,Z4567,Z960,Z960⟩,⟨Z1641,(R Z5407 u84 84),Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z6244,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3767,(R (R Z7414 u16 16) u80 80),Z249⟩,⟨Z1147,(R Z4786 u84 84),Z1147,Z1147⟩,⟨Z1854,Z5616,Z1854,Z1854⟩,⟨Z2705,(R Z6398 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z389,(R (R Z4036 u56 56) u120 120),Z7646,Z389⟩,⟨(R u93 Z1286 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z5849 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2989,Z6596,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z567 12),Z4318,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),Z5248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z6804,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7188 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1002,Z4670,Z1002,Z1002⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3823,(R (R Z7445 u16 16) u80 80),(R u102 Z289 102)⟩,⟨Z1177,Z4827,Z1177,Z1177⟩,⟨(R u102 Z1956 102),Z5666,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2778,Z6438,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z4163,(R Z7775 u64 64),(R u65 Z446 65)⟩,⟨(R u92 Z1337 92),Z5133,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2188 u108 108),Z5962,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3031 124),(R Z6672 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z714,(R (R Z4406 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1505 29),Z5297,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z6842,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7293 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4695 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1811,(R (R Z5517 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z331,Z3874,(R (R (R Z7467 u16 16) u64 64) u80 80),Z331⟩,⟨Z1197,(R (R Z4864 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u102 Z1976 102),Z5712,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6478,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z495,Z4207,Z495,Z495⟩,⟨(R Z1383 u28 28),Z5176,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2237 u108 108),Z5998,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4462,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1552,(R Z5329 u84 84),Z1552,Z1552⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6156,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3393,Z6920,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7070 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z4532,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),(R Z5376 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z6202,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,Z7375,(R Z189 u76 76)⟩,⟨Z1133,(R Z4768 u84 84),Z1133,Z1133⟩,⟨(R u44 Z1832 44),(R (R Z5594 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,Z6364,Z2628,Z2628⟩⟩,⟨⟨Z369,Z4002,(R Z7563 u64 64),Z369⟩,⟨Z1241,(R (R Z5069 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u102 Z2071 102),Z5778,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2970 u60 60),(R Z6568 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,(R Z4262 u84 84),Z551,Z551⟩,⟨(R u29 Z1470 29),Z5220,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),Z6046,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,(R (R Z6780 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,Z7128,(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4583,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1656 u80 80),(R (R (R Z5414 u56 56) u84 84) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),Z6256,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3774,(R (R Z7421 u16 16) u80 80),Z268⟩,⟨Z1154,(R Z4793 u84 84),Z1154,Z1154⟩,⟨Z1863,Z5638,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z6410,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,Z4046,Z7654,Z398⟩,⟨Z1304,Z5113,Z1304,Z1304⟩,⟨(R u44 Z2152 44),(R (R Z5859 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6608,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4343,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5257,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z6812,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R (R Z7194 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z1015 u28 28),(R (R Z4677 u56 56) u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u102 Z1751 102),(R (R Z5469 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2549 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3845,(R (R Z7451 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1181,Z4837,Z1181,Z1181⟩,⟨(R u102 Z1963 102),(R (R Z5689 u56 56) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2787,(R Z6446 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z460 12),Z4168,(R Z7845 u64 64),(R u12 Z460 12)⟩,⟨(R u92 Z1347 92),Z5141,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u44 Z2199 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3037,Z6692,Z3037,Z3037⟩⟩,⟨⟨(R Z721 u80 80),Z4426,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6124,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3328,Z6850,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R (R Z7298 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z4715 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1815,Z5531,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z3879,(R (R (R Z7478 u16 16) u64 64) u80 80),Z343⟩,⟨Z1201,Z4887,Z1201,Z1201⟩,⟨(R u39 Z1984 39),Z5733,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2902 49),Z6486,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,Z4230,Z505,Z505⟩,⟨(R u92 Z1389 92),Z5181,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4475,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5335 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6164,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3413,(R (R Z6938 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R (R Z7078 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,(R (R Z4540 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5381 u84 84),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2499 49),Z6220,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3756,(R (R Z7402 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1138,Z4773,Z1138,Z1138⟩,⟨(R u44 Z1836 44),(R (R Z5604 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2652 u60 60),Z6380,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4023,(R Z7577 u64 64),(R Z377 u16 16)⟩,⟨(R Z1251 u120 120),(R Z5081 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z6580,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,(R Z4290 u84 84),Z557,Z557⟩,⟨(R u29 Z1476 29),Z5229,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6054,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R Z6785 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7143,(R u1 Z43 1)⟩,⟨Z988,Z4588,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3799,(R (R Z7426 u16 16) u80 80),Z281⟩,⟨Z1161,Z4803,Z1161,Z1161⟩,⟨(R Z1869 u108 108),Z5645,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,Z6418,Z2743,Z2743⟩⟩,⟨⟨(R Z403 u80 80),Z4130,(R Z7666 u64 64),(R Z403 u80 80)⟩,⟨Z1317,Z5120,Z1317,Z1317⟩,⟨Z2179,Z5874,Z2179,Z2179⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4356 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3302 124),Z6820,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R Z7199 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z4686,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1756 102),Z5492,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2554 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3850,(R (R Z7456 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1187,Z4849,Z1187,Z1187⟩,⟨(R u102 Z1968 102),Z5697,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u39 Z2807 39),Z6458,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4176 u56 56) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1358,Z5147,Z1358,Z1358⟩,⟨Z2215,Z5978,Z2215,Z2215⟩,⟨(R u124 Z3079 124),(R Z6708 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4442,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),Z5312,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6872,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R Z7303 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1108,Z4730,Z1108,Z1108⟩,⟨(R u44 Z1820 44),Z5545,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2591 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3883,(R (R Z7484 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1206,(R (R Z4899 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u39 Z1999 39),(R (R Z5739 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2928 113),Z6534,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4238 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u92 Z1395 92),(R (R Z5189 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6020,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6756,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5346 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z6174 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3451,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3503,Z7083,(R u65 Z30 65)⟩,⟨Z954,Z4552,Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5402 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R (R Z7407 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1143,Z4782,Z1143,Z1143⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R u124 Z2668 124),Z6388,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,Z4032,Z7621,Z382⟩,⟨(R u29 Z1255 29),(R Z5086 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z5841,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2985 124),Z6588,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4306 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),Z5234,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z6791 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R Z7173 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z995,(R (R Z4658 u56 56) u120 120),Z995,Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6280,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3813,(R (R Z7431 u16 16) u80 80),Z285⟩,⟨Z1171,Z4816,Z1171,Z1171⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5656,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2768 102),Z6430,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,Z7742,(R u1 Z408 1)⟩,⟨(R Z1330 u28 28),Z5125,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2184 u108 108),Z5954,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3026 124),Z6660,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨(R u29 Z1501 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6108,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3314 u120 120),Z6827,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z7224,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5499 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3861,(R (R Z7462 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1193,Z4858,Z1193,Z1193⟩,⟨(R u102 Z1972 102),(R (R Z5704 u56 56) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6470,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨Z1378,Z5156,Z1378,Z1378⟩,⟨Z2233,Z5990,Z2233,Z2233⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z767,Z4452,Z767,Z767⟩,⟨(R u93 Z1533 93),(R Z5320 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6148,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3359,(R (R Z6886 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3688,Z7308,(R u12 Z158 12)⟩,⟨Z1116,Z4754,Z1116,Z1116⟩,⟨Z1824,Z5571,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3978,(R (R (R Z7488 u16 16) u64 64) u80 80),Z354⟩,⟨Z1213,Z5059,Z1213,Z1213⟩,⟨Z2030,(R (R Z5749 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z513 12),Z4248,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,(R Z5202 u84 84),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6028 u64 64),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3175,Z6765,Z3175,Z3175⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,Z6182,Z2475,Z2475⟩,⟨Z3456,(R Z7033 u64 64),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38761 ok38761)
