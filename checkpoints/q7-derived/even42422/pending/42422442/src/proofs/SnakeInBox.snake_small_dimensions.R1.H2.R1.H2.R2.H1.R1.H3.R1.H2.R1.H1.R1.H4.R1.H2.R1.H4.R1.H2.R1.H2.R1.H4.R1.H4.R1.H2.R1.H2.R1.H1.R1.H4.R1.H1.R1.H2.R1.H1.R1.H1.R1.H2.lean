import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 9372080980121890029592) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 1130494775464869902) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 9396289548) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 109956263641128) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 8781442895090918227990) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1140973577) (lf 900815593925050414) (lf 1140973577) (lf 1140973577)) (node (lf 11215908654132681342992) (lf 9371810779537410097204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1504262754050588686) (lf 13959913552) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16510779576) (lf 828753599491670054) (lf 16510779576) (lf 16510779576))) (node (node (lf 5838675991) (lf 95667175669776) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 7231916385199915925512) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 129755526299716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 95667980976156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 1130534357884059662) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 8781397854696597929998) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 13087408144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 936845489918836784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 15034097808) (lf 16846340214) (lf 15034097808) (lf 15034097808)) (node (lf 114852565098911132447113276) (lf 1062940780115361830) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13745439023113) (lf 109960827043856) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 828747552714588168) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 114358336749576) (lf 8389402717) (lf 8389402717)) (node (lf 3375405) (lf 127557308317776) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 117658213859356) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 1071941933398343700) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 129751902421006) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 819744752848519196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 116559775957036) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1130531062167699512) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104664576181) (lf 7305793448880598712356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 963875879145537600) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879316) (lf 8781280757807751200776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70927023841377) (lf 129754184122416) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1286299) (lf 6420241640352802766872) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 698136016963354636) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 7674485122781442850828) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 135255903092846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999369) (lf 864790088797028392) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 828752499644497956) (lf 1630403) (lf 1630403)) (node (lf 128108541542600) (lf 8781532965983954173972) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3154255887) (lf 107215269134376) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 11677564974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 1130537660042870852) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114783975) (lf 8781713118765142343716) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339658901) (lf 819734300642836496) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 116561655005256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540295949585891398) (lf 6789140484234552836104) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3178761) (lf 127555697705016) (lf 3178761) (lf 3178761))) (node (node (lf 237585) (lf 864774696439644184) (lf 237585) (lf 237585)) (node (lf 1564827) (lf 936833944040112140) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 96766418878476) (lf 1876163) (lf 1876163)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 819740897712603164) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 882790748645785614) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 6493929531958414721038) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90671650296583557193433100) (lf 139646433067048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127007083520135) (lf 1044926383417786406) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135037413930598572) (lf 7305793441184017317910) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398543) (lf 12080930868) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524526737) (lf 12080218164) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448841) (lf 1062963871671484496) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 8781541983078813581350) (lf 2056315) (lf 2056315))) (node (node (lf 118207768879251) (lf 98965710602256) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 792708309798223880) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 13154385988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341879) (lf 747682760227078164) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 9076590795872761413646) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 89620398538776) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1062946279485440048) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 747687706687225892) (lf 16577880275) (lf 16577880275))) (node (node (lf 114910844559501) (lf 13423370312) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579237) (lf 12214435894) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1130533264412213352) (lf 5839167571) (lf 5839167571)) (node (lf 1139548160517701820) (lf 8560118009296671146032) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825410069) (lf 117657408552976) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 891797947497889800) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 130851011411976) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 135253889826896) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 783720896249823272) (lf 31338833174537) (lf 31338833174537)) (node (lf 96718788228421268288241712) (lf 882790749182656534) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 1044913187466313742) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 954852741669879836) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 9371954890327439704108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 891820488761327684) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547861) (lf 8707755005684329529380) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 5756068777307456864272) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 7896161332227578953792) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 6789041405042750504968) (lf 134704470319253) (lf 134704470319253)) (node (lf 1729453183866765376) (lf 11812208688) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 1946329101) (lf 6715398552731947221016) (lf 1946329101) (lf 1946329101)) (node (lf 499755) (lf 698140415009931276) (lf 499755) (lf 499755)) (node (lf 1585337444088905808) (lf 8781289767206029213708) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3506485) (lf 1062977063999078504) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 864791188308672552) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 11007123492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 130851816718356) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 327715) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365801) (lf 9371954891426951331886) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827885064449117683724) (lf 13288824902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781943) (lf 7231916401692590342182) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 1134986279256391696) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 139651399532616) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9002749773083725561864) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 8707908139066776682552) (lf 3293449) (lf 3293449))) (node (node (lf 532505) (lf 9298023787849274884120) (lf 532505) (lf 532505)) (node (lf 2056371) (lf 1130531059214909452) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 10469310492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 936833944174329870) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499207) (lf 734172510832263184) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238057828838834188) (lf 16912449576) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035937878814244998) (lf 1071947981182058534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735087) (lf 129752439291926) (lf 8523735087) (lf 8523735087))) (node (node (lf 44533509398541) (lf 105564055633984) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318457409680) (lf 9298167918430513791028) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223377) (lf 15570526312) (lf 6510223377) (lf 6510223377)) (node (lf 2072827) (lf 129753513033766) (lf 2072827) (lf 2072827))) (node (node (lf 819738705199775878) (lf 100065222246416) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 698136016694919176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 8560117987306438590472) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 127556637229126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 105563585773596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 882790749048438804) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 107212584878104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 9371810775139363586092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 1130538758212337712) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727329415253) (lf 8560081973902582349860) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7674638247921714299016) (lf 14227767331) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1130538761970434152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093889002893577470014) (lf 7305793455477668479024) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 101715094462613) (lf 7084252369413516525592) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710483300376) (lf 1044920334828765192) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101305045) (lf 9003056017858387312648) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 129757942218856) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 810743593928343592) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115624304824) (lf 16845553686) (lf 106115624304824) (lf 106115624304824)) (node (lf 1621353597059760200) (lf 6789140490831622602772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293082253) (lf 1008913529384468508) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155303) (lf 7896026214343152943150) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 13154607172) (lf 15772246155) (lf 15772246155)) (node (lf 134705544077493) (lf 129753378816036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 83572547584016) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 8781289765007005958152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 107764488110136) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 7084360455804573614104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11585104751533025017898) (lf 792718755963994124) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709958095056) (lf 6789140486433576091660) (lf 123709958095056) (lf 123709958095056)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 12214255656) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 1107975678689460260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 6493992586751244533782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 783720904101576748) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189333009) (lf 100067638165556) (lf 26941189333009) (lf 26941189333009)) (node (lf 5436432455) (lf 1062958374113345606) (lf 5436432455) (lf 5436432455)) (node (lf 140204310192311) (lf 8707655927592038826022) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6641530511650192507012) (lf 7084324422609508073488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 15033172044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 7231871349203642138632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 1071957874974769208) (lf 3260685) (lf 3260685))) (node (node (lf 794689) (lf 1134990677303197720) (lf 794689) (lf 794689)) (node (lf 9224227824150015983770) (lf 1130534357749841932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 8707754992490189996044) (lf 1925283) (lf 1925283)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 7895981168451274506268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091037) (lf 1130531059349127182) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 738668412804562958) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 878307490117713936) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 783720898263105580) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 1130504673351368752) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407344877742) (lf 9076870023447705403414) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 9372080995515052818484) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 15973179502) (lf 53331750363153) (lf 53331750363153)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 963870386017198214) (lf 7822284257551779889168) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953558581) (lf 747682759421771784) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 963856087936237596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 10403086356) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 108861181181966) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 89620666974236) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349415) (lf 963864884029259820) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 936849887965347896) (lf 128106595147913) (lf 128106595147913)) (node (lf 13724904574675183108148) (lf 8560118002699601379364) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 900825483691229248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 1130538762373087342) (lf 64327135158293) (lf 64327135158293)) (node (lf 1148555360443678910) (lf 108863462883376) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84122707067016) (lf 85772107743256) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719513) (lf 1071941932593037320) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 1071931486695702536) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 130857722298476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 95662612267048) (lf 57727112224777) (lf 57727112224777)) (node (lf 1597507) (lf 1130534358420930582) (lf 1597507) (lf 1597507)) (node (lf 1621353597059530792) (lf 96766955749396) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 774704907479523466) (lf 107213926793256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 7896071250339426730030) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 1062957274601717828) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826975031351) (lf 11006902308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108257235091) (lf 8264843985735028801552) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 82472499068936) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 108863999754296) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 7822239225953552613400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 882790748511567884) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 7674593209172499939340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 954873085387358340) (lf 1130504672680280102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429788191944845590604) (lf 91269531746326) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187857) (lf 107213927055404) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 7822284277342989189172) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449698375) (lf 1098987171132375110) (lf 7449698375) (lf 7449698375)) (node (lf 16577798329) (lf 101166210285606) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230220957683957892) (lf 9371720687753653223440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 123159530176596) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 8707610875103090622472) (lf 680011) (lf 680011)) (node (lf 3391773) (lf 114362363281476) (lf 3391773) (lf 3391773))) (node (node (lf 4362313745) (lf 117657945423896) (lf 4362313745) (lf 4362313745)) (node (lf 8389140541) (lf 698139315632504846) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 936825696897597452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 774704900767809564) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 1130500273023090702) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 8707908114877520871436) (lf 7047258149) (lf 7047258149))) (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 13422362664) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839069255) (lf 936839992360697894) (lf 5839069255) (lf 5839069255)) (node (lf 1135037413930598572) (lf 9002803823975835500566) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 26939175854089) (lf 95668450983982) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132681310224) (lf 900818886621462580) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1504262754050555918) (lf 16846028880) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 135256306679992) (lf 107763280150566) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832447000599) (lf 7084360451406527102992) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 139652339056726) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 7674638242969750470664) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 130855037943876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 1130537656418992142) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 96766553096206) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803498022609030) (lf 1144021517400522768) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511117) (lf 7084369473998944649260) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 11812429872) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986913395) (lf 8560036937906308562980) (lf 7986913395) (lf 7986913395))) (node (node (lf 114910844559503) (lf 1144019869408149568) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308953267) (lf 9298023804341949300790) (lf 16308953267) (lf 16308953267)) (node (lf 123159329702032) (lf 1269888) (lf 123159329702032) (lf 123159329702032)) (node (lf 1139548161054703836) (lf 1071947979370119206) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677910025) (lf 9664299024) (lf 1677910025) (lf 1677910025)) (node (lf 31339772715033) (lf 1130504670667014152) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 8707800026287440527368) (lf 6510321693) (lf 6510321693)) (node (lf 3391789) (lf 129756331606096) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 123155772080156) (lf 31339370061863) (lf 31339370061863)) (node (lf 70922862534705) (lf 738675561106538518) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911047) (lf 130851414065166) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 117659287601196) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044949476249747652) (lf 1130533261190987832) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 12885524544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726246480931749908) (lf 6051171642093026263048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70927023841345) (lf 130853695766576) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1269907) (lf 7084324427007554584600) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 1130481581190922252) (lf 12416622745) (lf 12416622745)) (node (lf 139653010940118) (lf 78074720927756) (lf 139653010940118) (lf 139653010940118)) (node (lf 3391797) (lf 15972958318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 98961147199528) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 882795697320525860) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 108861583835156) (lf 7449976939) (lf 7449976939))) (node (node (lf 139279) (lf 109964249595944) (lf 139279) (lf 139279)) (node (lf 8781505959783715618958) (lf 116559910174766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 1130538759554515012) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114783959) (lf 1062939680603734052) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525703317) (lf 864770297587630096) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 1540278906820018198) (lf 90169080578056) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3211529) (lf 129754720993336) (lf 3211529) (lf 3211529))) (node (node (lf 532509) (lf 7822284261949826400280) (lf 532509) (lf 532509)) (node (lf 2056383) (lf 10403020812) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 101164465455116) (lf 1876131) (lf 1876131)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 864776894657396764) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 1130511268139532302) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 6125057700878335901710) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209030) (lf 3211649) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307651620) (lf 14227767336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023044231) (lf 1130531060959739942) (lf 127008023044231) (lf 127008023044231)) (node (lf 138554371768492) (lf 107762206408726) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1140957193) (lf 864791194952532022) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783057) (lf 116560312827956) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223437) (lf 1071971070926241872) (lf 6510223437) (lf 6510223437)) (node (lf 1024123) (lf 114360350015526) (lf 1024123) (lf 1024123))) (node (node (lf 100615582834823) (lf 9297969740255699828752) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1062957272789778500) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 7379562406379015110684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516143) (lf 1130494775867523092) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7305739393590442262542) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 107212584583192) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 7896071249239915102252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1130533260654116912) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880243) (lf 6789194542823244169252) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559497) (lf 622627) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864371) (lf 1135007169977614390) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 1071984265065775208) (lf 14430150867) (lf 14430150867)) (node (lf 9335178535360133824700) (lf 8707691961886615994416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759285257) (lf 123154966773776) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 1130512367248523272) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 134149546344456) (lf 8389369933) (lf 8389369933)) (node (lf 3522861) (lf 13959692368) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 864785690750451752) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115557171377) (lf 891797948437413910) (lf 106115557171377) (lf 106115557171377)) (node (lf 15503777959) (lf 8781713106670514438158) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 954870333855924252) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747592) (lf 1130512371275055172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547829) (lf 9076689887159191650340) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 7084234350616960499728) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 9003074054247129382960) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038557708) (lf 783709903146827800) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516147) (lf 738675560435449868) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 639588121490604044) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522869) (lf 1071986462277091436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 900819985864507432) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 1044925283906158628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906726059) (lf 135249863294996) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 1335336) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 138550143057966) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 16845946950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577650871) (lf 7674638259462424887334) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 1143993478645350416) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258007) (lf 14227767372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 738665114269679624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 8781695115361749106744) (lf 3326217) (lf 3326217))) (node (node (lf 794649) (lf 109961363914776) (lf 794649) (lf 794649)) (node (lf 1400987) (lf 1062934733606715404) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 8707745985290935238668) (lf 1892515) (lf 1892515)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 10403037198) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 878287698908119056) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 17046683688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 1130534359494672422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 130851950936086) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 107215269232704) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 9371954894725486215220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 16846225512) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089211) (lf 130853024677926) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 9297978747454954586128) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651826838) (lf 1130481580922486792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 8707691939896383438856) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 129755660517446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 900805692481929244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 828740405352136718) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 963859940656201752) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 900814488574951468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 882806692436803640) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727329169461) (lf 8707655926492527198244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845489248256136) (lf 14227767363) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1071986464089030764) (lf 1744981) (lf 1744981)) (node (lf 14093889002893577404478) (lf 107763951239216) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 101715094462601) (lf 7379400274593406222360) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 1130531058946473992) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 1044909888931430408) (lf 16980386013) (lf 16980386013)) (node (lf 3506479) (lf 134155988795496) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 819750793317302312) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624304816) (lf 1044920335768289302) (lf 106115624304816) (lf 106115624304816)) (node (lf 1621353597059760168) (lf 90169885884436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 100067235512366) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656485138570) (lf 16845930564) (lf 128656485138570) (lf 128656485138570)) (node (lf 9298262528114529304756) (lf 130852890460196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83418980840614172431630340) (lf 9297843639466133225488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 9298122889031309770816) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 639585922467348488) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 8707746009480191049784) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 8264952076524132401176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 1130500272888872972) (lf 1564861) (lf 1564861)) (node (lf 15101313232) (lf 7305649320498383061004) (lf 15101313232) (lf 15101313232)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 900825483422728232) (lf 15771984011) (lf 15771984011)) (node (lf 97926681115943859833552900) (lf 792724804284579878) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464522) (lf 878297596391964716) (lf 95667176464522) (lf 95667176464522)) (node (lf 35737416622097) (lf 9297978767246163886132) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747527) (lf 1130533262130511942) (lf 7449747527) (lf 7449747527)) (node (lf 9372058511608756486326) (lf 792724802472640550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822122132367603810436) (lf 774698305845559312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 16912449612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 7674593206973476683784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 108864805060676) (lf 3408145) (lf 3408145))) (node (node (lf 1946361873) (lf 116558433779736) (lf 1946361873) (lf 1946361873)) (node (lf 1548349) (lf 1130537656284774412) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 9076689873965052117004) (lf 1990851) (lf 1990851)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 94568469331996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 1062934733740933134) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 6494001589552452780046) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 107212048007184) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 882802294390292528) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663150) (lf 1071939183277096982) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 97316511015053) (lf 1008913531800387648) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 7379562420672666271798) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 16846274670) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926889558125) (lf 9003056034351061729318) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870385950048390) (lf 105562780467216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 1130494775062216712) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 8781532959386884407304) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 13288603718) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 10469605404) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 16845537300) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 9002902898769591320590) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 107212853018652) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 1008900880974053420) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 12349300792) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980549875) (lf 8707691955289546227748) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 8265042170506912530496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443547838) (lf 8707755012281399296048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101165338640532) (lf 774702701744554008) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 1130534357481406472) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 6124958620587021942796) (lf 16980353181) (lf 16980353181)) (node (lf 3244337) (lf 134156257230956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 954858784151683112) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 747687708499165220) (lf 565315) (lf 565315)) (node (lf 1621353596925313064) (lf 8707655917696434176020) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 774704907278172292) (lf 95668450738216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 105564793733166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710733) (lf 1130533261996294212) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114783987) (lf 8707908128071660404772) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670547) (lf 85771570872336) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 8707538817509052563464) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 8781541992974418231352) (lf 3482023) (lf 3482023))) (node (node (lf 188431) (lf 8264961083723387158552) (lf 188431) (lf 188431)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 8707610877302113878028) (lf 1892581) (lf 1892581)) (lf 3277113))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026930679425286276) (lf 882796796832153638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429720636300764741676) (lf 8707610882799672016918) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 8265006135112823734324) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449698319) (lf 1130537660177088582) (lf 7449698319) (lf 7449698319)) (node (lf 16443580601) (lf 8560118003799113007142) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309060) (lf 6715398548333900709904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 138552693194836) (lf 135802102669491) (lf 135802102669491)) (node (lf 1558312547454173258) (lf 9002758780282980319240) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))) (node (node (lf 6510092317) (lf 123155503644696) (lf 6510092317) (lf 6510092317)) (node (lf 4094074925) (lf 1130485979371716622) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 783712100156768284) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 828747553117241358) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 8781713105571002810380) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 1144024264971190312) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 11141341222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 8707691947592964833302) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898505) (lf 11678277678) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 109963242962996) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1504262753647902734) (lf 1044949473161969744) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16510681272) (lf 8781532975879558823974) (lf 16510681272) (lf 16510681272))) (node (node (lf 5838921751) (lf 810727102864588816) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 9372081014206750490710) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 96766150443016) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 134153572876356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 8264952078723155656732) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 1130538755930636302) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 8707655914397899292686) (lf 1892455) (lf 1892455))) (node (node (lf 900803498022609028) (lf 734172511369134104) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 16845766704) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577896691) (lf 8707610890496253411364) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316510998665) (lf 109956263641123) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 7896107283534492270646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329702032) (lf 2056320) (lf 123159329702032) (lf 123159329702032)) (node (lf 1139548161054703804) (lf 7231952435987167510576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759301641) (lf 1143993478645645328) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 882790748243132424) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 127552476479496) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 130855843250256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 138548935098396) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575993) (lf 1130500273559961622) (lf 8657575993) (lf 8657575993)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098436) (lf 878307490923020316) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 1071957876786708536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980549845) (lf 8781532974780047196196) (lf 16980549845) (lf 16980549845))) (node (node (lf 29139004465171) (lf 17046986878) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 1135012667535753280) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509764628) (lf 6124958618387998687240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70927023611969) (lf 134152230699056) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269899) (lf 774702703892070424) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 698139315498287116) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 8559928838321111941132) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 16375611508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 1008905279020367912) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 114359142055956) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3154255887) (lf 10939367464) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 107762542444612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114783927) (lf 1071946879858491428) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190661) (lf 79169937801232) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540295949585891350) (lf 8560027915313891016712) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3227913) (lf 134152767569976) (lf 3227913) (lf 3227913))) (node (node (lf 794653) (lf 8265006119719660945432) (lf 794653) (lf 794653)) (node (lf 1466539) (lf 16845471756) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 85767007567900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980123837) (lf 891797947900542990) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 6493992582353198022670) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209028) (lf 734170311808974864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90673421184014633310388236) (lf 14362001448) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575462789314) (lf 1062940781927301158) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 117659824472116) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 1098992668690514000) (lf 5436448785) (lf 5436448785)) (node (lf 1040507) (lf 8707800042780114944038) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879239) (lf 9371756716550672252944) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 698134917183275016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 7674674271766769500168) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 114362497499206) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 7822284264148849655836) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 1130500273425743892) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 101164599672846) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 8265006130714777223212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101424440460528091144) (lf 1130534360165761072) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9224480056519836713138) (lf 7305703376888051138596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 792713258540826760) (lf 1335372) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1130534363923857512) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 8781478938181588418608) (lf 2089087) (lf 2089087))) (node (node (lf 3825410057) (lf 138548129792016) (lf 3825410057) (lf 3825410057)) (node (lf 11511025036863824265240) (lf 10402988040) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241755165) (lf 9127854088) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 8781713142954398154832) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 94563100622888) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194305118384) (lf 1130512368188047382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 1062927585975828494) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 963859940924637212) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 139649520484396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249731208) (lf 936856485035114564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443416757) (lf 114360215797796) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 7379382255796850196496) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9298113881832055013440) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 8559928836122088685576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 1062946277673500720) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 7822203197156533583896) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 747682759690207244) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 9076473701182937939980) (lf 123709958095056) (lf 123709958095056)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 100060658843688) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 1062939682415673380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 9076843000750429503508) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 548904) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189365777) (lf 139649654702126) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939107644646129676) (lf 1044943975603830854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140204310421719) (lf 96768163708966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 1135023662652096588) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 6494001586253917896712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 1044936277210497080) (lf 3195149) (lf 3195149))) (node (node (lf 532497) (lf 954846689524023320) (lf 532497) (lf 532497)) (node (lf 2056363) (lf 1130533258238197772) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 8781532961585907662860) (lf 1990891) (lf 1990891)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 7084324429206577840156) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 16845488142) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 774698305241579536) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 1144052852273938472) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1130537658029604902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 8707908120375079010326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44533509398537) (lf 954868685058244672) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995960976) (lf 138550545711156) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535388905489) (lf 15838961772) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435))) (node (node (lf 963870386017198226) (lf 7379562399781945344016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 1130484879457419272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 8781478916191355863048) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 109961632350236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114341567) (lf 1130512368053829652) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 107761669537806) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 10939990040) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 891813891691561016) (lf 128107132035271) (lf 128107132035271)) (node (lf 13724936101522781798484) (lf 792723702961012772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936845489248239752) (lf 14228676692) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864341) (lf 138550679928886) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1130534364192292972) (lf 64327135158341) (lf 64327135158341)) (node (lf 14093884496544902529086) (lf 8707746005082144538672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094446217) (lf 702645109854011416) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 1062934733338279944) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 8781713103371979554824) (lf 15101304989) (lf 15101304989)) (node (lf 3522863) (lf 135255500439656) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3457387) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 864786790262095912) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624272048) (lf 1130531059885998102) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282128667113555558440) (lf 91269397528596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 702640716170477700) (lf 13087506460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403519221927) (lf 864786791067549742) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 1044942876092203076) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 702640709391581200) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 123158187999296) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 8781532985775163473976) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873428) (lf 98966247473176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 828747552983023628) (lf 1548467) (lf 1548467)) (node (lf 15101296848) (lf 90169349013516) (lf 15101296848) (lf 15101296848)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 954868679756480552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 1130500274633703462) (lf 117111478853765) (lf 117111478853765)) (node (lf 68726792478797) (lf 6494001593950499291158) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667176464518) (lf 94563100622883) (lf 95667176464518) (lf 95667176464518)) (node (lf 35737416605737) (lf 7379562419573154644020) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436399631) (lf 1071965573368102982) (lf 5436399631) (lf 5436399631)) (node (lf 16577896681) (lf 7231952430489609371686) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309074) (lf 94567664025616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 17046683724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 91268592222216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277077) (lf 8781541999571487998020) (lf 3277077) (lf 3277077))) (node (node (lf 4362313753) (lf 9371900836136794882072) (lf 4362313753) (lf 4362313753)) (node (lf 4362575925) (lf 1130538755796418572) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 114358605185036) (lf 1990819) (lf 1990819)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 7084333436405832597532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592311) (lf 1130533258372415502) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 6789149494732342476814) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 954852740864573456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 7084360466799689891884) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 1130511270421233712) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017630382) (lf 6494001601647080685604) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 114908697059469) (lf 12886237248) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 864791189114060854) (lf 12282405043) (lf 12282405043)) (node (lf 15034097864) (lf 16375832692) (lf 15034097864) (lf 15034097864)) (node (lf 114852675792889672658288700) (lf 1044926381605847078) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 9298023783451228373008) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 792718755695558664) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 108860778528776) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1062958372301406278) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 116558702215196) (lf 31338833174565) (lf 31338833174565)) (node (lf 1144019871287656622) (lf 1044920335634071572) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638257863) (lf 8707800029585975410702) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 878296495806578716) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 11543347244) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 16845832248) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662549) (lf 8781478931584518651940) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 109964048269376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 76974940848136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1148555359906676926) (lf 114361021104176) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 101165338640520) (lf 83567984312344) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639129) (lf 1130537656016338952) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 6493893502061884063756) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 135255768875116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 963865983540641832) (lf 57728186064937) (lf 57728186064937)) (node (lf 581699) (lf 792723704772952100) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 101165002326036) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907479523460) (lf 107214061027368) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651750) (lf 9298023799943902789678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 1071964473856475204) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880279) (lf 9003056033251550101540) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 774698303698042896) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 9372081002112122585152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 6125057697579801018376) (lf 65426781003799) (lf 65426781003799)) (node (lf 3514795) (lf 891813889879621688) (lf 3514795) (lf 3514795))) (node (node (lf 157234323701774) (lf 100065759117336) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564851) (lf 891797947766325260) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 6789194529629104635916) (lf 1925349) (lf 1925349)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 1135012667535654952) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 1130511269750145062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639725) (lf 96767089967126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973581) (lf 13087637548) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 105565196386356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449665551) (lf 1130538759688732742) (lf 7449665551) (lf 7449665551)) (node (lf 16510779624) (lf 8707691956389057855526) (lf 16510779624) (lf 16510779624))) (node (node (lf 1237015) (lf 7084333429808762830864) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 139652204838996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 747672313524437000) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 936856483223175236) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 738675560569667598) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 810733698323644444) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 1130504671069667342) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 8559955861018387841038) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 622632) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 16845684774) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554371817644) (lf 8781478923887937257494) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 3288473615) (lf 13087653934) (lf 3288473615) (lf 3288473615)) (node (lf 106114751783085) (lf 1008905279020564532) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1130531063778312272) (lf 1712209) (lf 1712209)) (node (lf 16376463544) (lf 108862791794726) (lf 16376463544) (lf 16376463544))) (node (node (lf 100615582834835) (lf 7822230214356251344912) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 138553498501216) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 8560081958509419560968) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 135253084520516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 98966515908636) (lf 30239321546759) (lf 30239321546759)) (node (lf 516151) (lf 738675560972320788) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 8781442890692871716878) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 878287699444989976) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 864785691555921964) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1130531061630828592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443662515) (lf 9002758795676143108132) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 109964249628744) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1062977065811017832) (lf 1728595) (lf 1728595)) (node (lf 1139548161054572732) (lf 101166881374256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1677893641) (lf 116557896908816) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542169) (lf 1130511267736879112) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 134154378182736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 139648446742556) (lf 57727649128487) (lf 57727649128487)) (node (lf 8657575985) (lf 828747553654112278) (lf 8657575985) (lf 8657575985)) (node (lf 16577781959) (lf 9003056021156922195982) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 107212853313564) (lf 86321394720907) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 9298167914032467279916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1130534360702631992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980549813) (lf 108862657576996) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 1144019866924712000) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 6493893499862860808200) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926889394241) (lf 135251742343216) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 1130484879725854732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8657838161) (lf 8707502790911056789516) (lf 8657838161) (lf 8657838161)) (node (lf 3473717) (lf 8781713156148537688168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 3020251147) (lf 12080021544) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 1130512369127571492) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235))) (node (node (lf 385039) (lf 13086851112) (lf 385039) (lf 385039)) (node (lf 1450033) (lf 123156980039726) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 936857584546742342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781975) (lf 6789194543922755797030) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 9664004112) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 138551887888456) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419007622332438) (lf 8707601867903835865096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 12349079608) (lf 3260681) (lf 3260681))) (node (node (lf 204817) (lf 105563317338136) (lf 204817) (lf 204817)) (node (lf 1466523) (lf 1044920335097200652) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 828739305840508940) (lf 1990887) (lf 1990887)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 963856087935942684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 1130512367651176462) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 6789140487533087719438) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432583) (lf 878285499884830736) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651596) (lf 15033172008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 1130533259983028262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735147) (lf 127553416003606) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 105564995961004) (lf 123157382692916) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 114359612211280) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 127554489745446) (lf 1007723) (lf 1007723))) (node (node (lf 118209782161559) (lf 819734302119346192) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1130480481410842632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 8707800060372300988486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1040447) (lf 828747553519894548) (lf 1040447) (lf 1040447)) (node (lf 7449927751) (lf 8560117990604973473806) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1130537658700693552) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 1597516) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 8265105215404137693238) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130537662458789992) (lf 14430134419) (lf 14430134419)) (node (lf 70927023792239) (lf 828759097049808944) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 84122774184073) (lf 139647641436176) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511056563710617518104) (lf 16845438984) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8389369885) (lf 8707908112678497615880) (lf 8389369885) (lf 8389369885)) (node (lf 3408175) (lf 1062963869859545168) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 11543085096) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305118384) (lf 10403102742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 1008895937198424092) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 630859) (lf 1130517868833275972) (lf 630859) (lf 630859)) (node (lf 139104664461493) (lf 127554355527716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465157) (lf 8264825971336519286800) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 9371900858127027437632) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 8707502788712033533960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 1071953476928258096) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 95667712540696) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 1130494775330652172) (lf 417835) (lf 417835)) (node (lf 15101313244) (lf 6493992581253686394892) (lf 15101313244) (lf 15101313244)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 963870381587218472) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 1071946881670430756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 1062930884510711828) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174434898054) (lf 1597480) (lf 79174434898054) (lf 79174434898054)) (node (lf 35737416622121) (lf 7084369478396991160372) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 1130531063107223622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204310323415) (lf 8560081975002093977638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283269) (lf 6715389541134645952528) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 14362001484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 6789149491433807593480) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 1062950675720011832) (lf 3244301) (lf 3244301))) (node (node (lf 794641) (lf 10201169944) (lf 794641) (lf 794641)) (node (lf 2056347) (lf 1071941932861472780) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 774704902915325980) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 1044920335231418382) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 864780748316999696) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292621) (lf 7084333445201925619756) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (node (lf 139654017663206) (lf 1062931984022339606) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 82209907429028706310520840) (lf 963875884313002048) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105564995944592) (lf 139650057355316) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395921) (lf 16846258284) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056427) (lf 11141120038) (lf 2056427) (lf 2056427))) (node (node (lf 7896026202252887867526) (lf 864770298393133072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 738675560167014408) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 828737106817253384) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 9371846795140289593372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 936833944576983060) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 8781532962685419290638) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 13087473688) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 9371846803936382615596) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130512370469748792) (lf 114912455614601) (lf 114912455614601)) (node (lf 13724936101522781798452) (lf 101166076067876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1099009161364930670) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148555360443678942) (lf 8781532981377116962864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 828746454143238280) (lf 8264843990133075312664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 1130533257969762312) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1062924287440945160) (lf 16980353237) (lf 16980353237)) (node (lf 3178801) (lf 15570305128) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999397) (lf 900815587817930792) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115490054320) (lf 1071941933532561430) (lf 106115490054320) (lf 106115490054320)) (node (lf 13282128667113555558440) (lf 8560036929110215540756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774698310208405636) (lf 94568939094056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 7822284274044454305838) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921869) (lf 1130531062973005892) (lf 44535388921869) (lf 44535388921869)) (node (lf 65428660084791) (lf 135250937036836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516071190675) (lf 6346382602065745772560) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 9298167925027583557696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 6493929528659879837704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 882806690624864312) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 819738700165857304) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 8707601870102859120652) (lf 843877) (lf 843877)) (lf 3178809))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 963875879145439272) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404162) (lf 828753601303609382) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68726792233005) (lf 6789149499130388987926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 94568939356204) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941055115281) (lf 864790089602433076) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449747471) (lf 1130534361642156102) (lf 7449747471) (lf 7449747471)) (node (lf 16577896633) (lf 7674674288259443916838) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822230218758660702340) (lf 9297933711458680799248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 117661971955796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 8560036922513145774088) (lf 761931) (lf 761931)) (node (lf 3375389) (lf 9076689904751377694788) (lf 3375389) (lf 3375389))) (node (node (lf 6509797401) (lf 8265105198911463276568) (lf 6509797401) (lf 6509797401)) (node (lf 4362575917) (lf 85221547442188) (lf 4362575917) (lf 4362575917)) (node (lf 1597603) (lf 8781587004781436207116) (lf 1597603) (lf 1597603)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 7895990175650529263644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592303) (lf 1071941932995690510) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813))) (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 1130512369932877872) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712696983726) (lf 6789149506826970382372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316511015049) (lf 13087801408) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 7822284278442500816950) (lf 12148170899) (lf 12148170899)) (node (lf 14027391120) (lf 16846323828) (lf 14027391120) (lf 14027391120)) (node (lf 114852675792889672121417788) (lf 8781713119864653971494) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910037) (lf 9371810759746200797200) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558569) (lf 1130500272620437512) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 9076689871766028861448) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 9076870049835984470086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 9298113862040845713436) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 1130533258775068692) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 127552879132686) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 1144008871808434220) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 1044936279022436408) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662517) (lf 828752499980042276) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 954868679756578880) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544200348022960848916) (lf 8707493781512778776584) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9408965512754617893054) (lf 127555160834096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101165338624136) (lf 10200875032) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703129) (lf 1130538755527983112) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114603743) (lf 6789041407241773760524) (lf 17114603743) (lf 17114603743)) (node (lf 3326257) (lf 15838740588) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128457) (lf 11677319208) (lf 57727649128457) (lf 57727649128457)) (node (lf 1614019) (lf 828752501791981604) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 107762072190996) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 105564055535656) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 109962840309806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 1130534361507938372) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880247) (lf 1044925282094219300) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 783705503087001616) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 13422395464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 6493992579054663139336) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 237593) (lf 7379562404179991855128) (lf 237593) (lf 237593)) (node (lf 1564843) (lf 1130512367516958732) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 7305703363693911605260) (lf 1990885) (lf 1990885)) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 1144019866924613672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026937276495052932) (lf 891803996086911014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127590573) (lf 8707655918795945803798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854093) (lf 864786796906020910) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 9298023803242437673012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1504246260973486094) (lf 138001997889606) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 135256306679992) (lf 8781478932684030279718) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3691192343) (lf 7379481334988652527632) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 123159664394326) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 6789194527430081380360) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 747682759824424974) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 134149814779916) (lf 7852597349) (lf 7852597349)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p30626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e2ee8698a22b0f9416d5097a12e1e62889c3650455444622f804b08f518d60ff8634a21f198c33d510d85a641a2885c5e90bd6009a884c1ad0115441e0c781bca20b1a5c423c6db0bf1176643688470bb108de1018236a20702a408d80f0a203007406d50af83fe016431ac635215d023633386848117022c000808ca1ff0e0c11b50fd88b600c423850fb8cce1a6287cc441075d427e13883f08feb427c3fa50f7839a05e287ac1ff0c6e08aa879c63f20d943c62218302a1df0aec11442a3856e03da14bc2a3052e0fc2876d02b0ffd43ae40090e98ca220ec4284573857a08a22b8c5710b0e15ca821c0792085211622f8844a1cf18cc2af8484a1cb432c02d885101120e4e41d876887230e441ee8392807307f401c50e3856e03d2870c1ff06ce092c11590990cb1437e007800b032143760058192891b118424650db80e612421b0c6e30dca06521aec36107aa0d7286cc5b121af16f42e6502980f240a286ac1630b721542869caa115fe100c54e4aa187f20fd41fb8aa08333160c2be84390e7506560cc8017032941ae372906aa1a308040248218a19f04ec0b8468b8b621732343c68b0bba1a1a866c8770f4f218c3d347ab8fe21eaa865c62b0cad0dfe13282ca86f70dfc1bd83f0a193079c0f688aca18f10dc1c550c58276064a861c80910e620527edc2cb0e1a3f6a429c7e910a5083e0fe8035050e083a860c0a901d942fe05480d6a17b0c6c844c3d1211221ba85cc1e703de27ea11cc649047141de83b81f303c226e2277c43309dd22260f681e713cd17560f790b88ba717542be85d28fcf22241e887f10fcd42ee1b988830fa321a43e850b983ce07844db50b787121c0a0ebc1c103ad42d605480d490cb21b443250b3815203ba858c20504d6009a857c367045542b600c85f8a157191434c50a985aa1a62853c45d00ca1212852c31d07e1428e10186450bf1428634d87608f23021c3c8909f90da1d8a433c84d0f77219c3dd509d8caa426e11490998d36212284bc86b0f6d425613482daa12714f4848c875104721a4411508f947a07844d3508d9336078c4ad46a98bf21c543548598a103420483b508b948607844d5508990fe1f72843c41f089111be22d846ea10b21ac3fe4a6b86ce29aa841cb3d03d227aa515c1fd041d26ce51581e9136542060fc81f313cd252e0f1894aa0ff116c30084a508dd00e61988603007208423ebc3ad0f3221ac3eb40dd827605ca06cc0d9001a0372378c7130b821bc439d507d880619dc38f47298e2610d42df873b0c8210342d987290cce05ea2bbc5bf20f113be134830705c113a6274857709dd41ee2ce85c8a0f31c4c21a873ca0ef079c4dc445796aa2e243a18b8682f71c4439387290d4a185c2fc417582ea003c0bd44558402010c30f834f043d029622b83d308a9028e052800b01451d4602784788e9f00243a8874e892b01dc24a5075860e401224ac4610ad2191c24a507388761cfa838c61308ed41be30a8660a0db080c1c08236a0d710e439c5069840618fc11a50678c4e1962832c6cd0e05418e23084b50c7a124a830c31d07191f6682987d890c321ac424473f8e261cfa3edc8610fb5417e22f820100a2009a258c4b10f2d417682c8656a0b709a41554c1f9842307c2cc5059a0a6212a82bc62100a211ea82ac83b0ff1414e4368790a0a312d43cbc63d20991d5e3ab879681630714058504f85a20b3c1f85027817602f450d4783a04e1e0a247c461091d41362308490a097190c824c64b05b9410e2309042868f0d1c30f86a70da5411e27f8fdf8eb61e2240ccfdf103141163338696a087192c24850418c9208da81fc203047140f609d81908eff16d43bf503b882a075281cc16b02b6009a81bc15902ce009a0eac5b903a940d62308494a06711843258494a063080c3258238a05f102c22950218fee1dbe433876e90b70704810481390fe204a3bac8610ee91f2e433885a8ebf1d7c3e5502d8e221ca2815c86d0fe940a63258236800f001c00086050cf611bc42d88670fed209e43f8826a01f403c413475b8eb620623d1c8730f45409e43f886e905b210c41647598eb220aa812c82d10861f4a811c7d110d2205a80ac1c12029408620581d6a03f1fe441d8794a03b10247fd477b8f8a21a43bd50158b76405239cc7130e71406e32b90198fea21b44255017838a03ba80ac41903ad404e3338682a0231f144348874a01f21fc3e0500d84d20b72805c5e70bda1a5a804c5db0bba1a5a803c87d10dd4016204844ca0070efc7e95001872a3ffe1f282e49ffb081410383f09ff709a41584fe38e163f8a7fcc067013e00340774fe5883a3f923bcc8730ef11f0e43987c29fef118c23285989feb14a42b24ff388c2190c03b84909fe30c747f7c269081e0fc27f6c8710fd93fae20881611f9d3fa60f689a09fcf075c0e9841102ed3f9618d83729fc716bc38e4fe182d206fa422c61d08f91a763c7869b90d61e6207ac69b0bca1a72079c0f3002a03d23f7c75f0fdd1ed63af87b48e9b1d3442285d89fb73f6c3994fdf90c622127eec18b03793f6e44287b190c61ec23d6c87f0f593f6609d802690e321cc4384fd790fe1e0a7eac8870f17210c3c5487d90fe21f27e9c40708993f4620782ac8eff10540eb475d8eba1dfa0eac1c102c607527e7c1c103a93f3633883eb0b31) (ReplayFast.packedGroup 6 0x476614082fe8ae718c42b951d78c2a47561a6821ea3a718c441c4211866608428e8c0770f2d4736306846e8c1718f48e642118c1608423ecc31d071d0eb63ec83aca39f021c850d0a10451473625a90daa39718f433051c9853a0d2c10c51c7896a19828e2c64b0469470e01a82811455470601d8331042120ce2a08823106546fe30f821e90cf0bfc4338658a37b15f42b751bb8bb641328dcc189027d46de03481b301414696021806b234946d630a821ca367153c8d8c5870b9946be0e48956a35b1b342a951ab835e02728d4c069013d469e19880390fb20ec28d2c63f0c2a468e11b8235043e3fc410e51a18c42087a8cfc409089a46761ef82b0a337011425e809ea333188410e5197853e08728cac069036602728c9c04304314646829884b0ca5463e03684b9013d44860369120a31b0e5c1c8836514dd462e316824d045145963e783728eeb0b643ba4e73a2ca39ca335c3b908990a6e1f880ab853619ac0555189863a0d5a8c3c649046909c613885f88a97152c23f51858bca1a02055c0ab04e9460e26a882ea3031b342a6517f8c7243ea810c605014e00dc14280c3204211ba8bec5870a9d456e26e907e9da7171c76c4e119c223b4c8ad517b8b661c8a875c5fd21d545e61eb81d6a1d317f43284ed39da63842030c06121d13b4e0368ecd09ee40d43218ed2a2ef212c32851758b62153a8b9c5b10b3145c64288658a2df17fc32b509d806e4272304c60908e12c960c0817f164945b615d8228a2d701148b4c61308f5459e2058fcea2cb157c76b5163932206144d45161864204fa4f2c9e51d723a7c1238eaaa2bf16242e6465b80d626da32cc65b0bae19628add15b1d994576035809ea2b713d476351318a962112877c06d091d319e6328c670b31400621b90008eab1d543cf50e78c1e1982872c05d057618b411450e18c02195284ec4df20fd1a9638386a50e09426e30c847aa0fb4024899501b818e009a7f3c4df006e180480d907e9fcb16d40e94e1789ea13cc70b4fcd8b0e15424f2c9e51d62090c75149e58496097474e49b785aa1dd6322823480131dd4004487f93ca078c4db48738c96124a436c63d092521ae31690e090d3128c872486383823f9a415c62d10552156316909a908718b484e46358c5a18d2420c059226120ee38b8fcc90730164877483788ba439a41ac70b20f91ca639485768e431c2c390421383fa084a106c1fd041908460fe821088d7116c235446d88b611b2239c45b08e51fc61cc8fe4890b1174242422983fe08a239ac70d0e691cc638687308e3b1c2c38e471f8e161c7a399c70d0e651f563f887d48f1b1fc43c647818fe21e023f2c8430fc9206e4218840901f210c40d47e99086203a3dfc7e90f7d1dae3f4876a8eab20ec3aa480190762002332c8630cc92036431880c8f8b21a43e247e390e61f8a3a9c8730ea520264398808905f21fc41747cd90fe1f323b6c86d0ed91d2e435874a8ccb2154332457b907215ea419c8330af520c641a857a905f20bc2bd47e5906e15ea3f1c8310af50f463f283d08fc31f841e847df8fc60f423a9c7df07a100263a980088e971d2c00447558eaa002288cc1c122314566321848ca1eb019487a50db88c2436a107c607041d00e612b80388ea3117c3a85075886641d2838c45f20e141b603a906ca2af18fc837477f83821dfa09fc1c3027d1ab638a86ac84eb081413a47378e261cda39dc7130e751cf6389873c846b080c11a4233840608ca269c46309a507460e081d083a707040e941d983820762110c2010441087e100821e8437080410d421d84020872118c203046111e622f847888ff117c23f46718e2e19c2393c7110e4d1c9638887248e471c44391449388c2124a192c207064914c623285308433080410c472b8e221caa7f1c4051fc511ee22f847a88ef117c23b504180ea410289ac647226943ce03a90f2a21b01c488646f188721bc2818c0792061415e22f9056a2ab0f941ef838ca2a7009c2f48234a2a314ac2b5514f8d4a1bca115c62d03fe426411542d386920fc215ac06b04060b4c11a42af855e0f5c15a514d8dd61c0a8a5c647209920ae123882aa29301b48a3c6432099218633386808f3318ac3cc88612195451630c91109fdf0c547f783169fe310dc7f8511380d643fa874c24b22251ff62bf856a8f3307fc22e87990ffa08ac24283630ab2065a1bcc37907e1426e12381ff20ce0af484d509d848e1962415c1ff057a42723fcd0e90ff115962bd882b0ac918d612586352133426432b5143801a03c2820c203071241021c1c2030706192411950ff840643fa410c8731041450603c903288e3116c238511383fe18b4889513f81f6021a11cc07504060e2411c5029840640a22b9c1ff0ae544f62bd882b905621a44195029870240a289dc073206944e630086270ca943fe32490fe90a71dac42986548ed31da417f883b0f7944de31e8497209944d623080770ad2124a248c46100da1242899c6390cc121664368858a2630924897c3670fae18d2896c2850c0a138c8875097a12e0bfa895c0f7056e0bfa894c01d01ed449e2df85d08fbb21fc3ee83d0a1df07fc12290eea24b183c04651238bda1a62890c4610c7a12e4248511f840640a288ec6eb0721155e0d780a08aa7154c2bf8556a2371bac2b8447d88be11f288cc5b903a5)) (q (ReplayFast.packedGroup 6 0x1a4407383d1101e140291cc6770b5613ac27280bf08ce28f491bc5b104ce161c2a64eff880619dc385880710221eac14880bf14520c6c3ee4d95880619dc2d5870b0a0e16d420581d71f9e02cc094814109d6202c408880d0fd21f143d588770e42114c052841b086636541e7832f052136561cb83390416297c13283d0926716f42e749318a9a154423381411b2a13a23bec469201e1df42744145829e10d42df873b0daa1cb440b832b087e146c2e285070dc6099c77f84cf246e2dec5968933126228f45858145151548de26785a520462c1458a8b0d08d21c2c33b852923b61392811c5a507f6408c33b86b30e4221dc43c880d0eba139480784691469408e2d28b67148a11a405f900f0efa139a807c3fb0b4a02fc7adc15103953bfe5948b5f14762c245b98b6f0636120c4458b6b0d6614a4113900f0ac1222e1cd8a868e9305445b582678b62173a113c4010676082c543414f886a16d420581d70252114a0a2c20b073619dc2d583fb063602fc27588071016204440687cd0f8a1eac43b8339052220d40a78145079a099c3a483711116089c3a74d958efa072a40bc81706562a9454f831b149e0e6c28d8d951dfe2ad41e289c701023d6c8118433246d408e1e289c706562a945668429157a133c2838dbb02fe48e47b5cfdf03b93d6e091812b061603d46a68dbb1aa13bfe5278aa5014a0c2c54d80f51a9a089477f863f046536562bb84350b7e1cec34686d50df23d6c0524817957a0cac5528a9f149e0e6c18d85071b2a15dc21a85bf0e761a3436a8f5b102e02927adcabd099e0cac552850706162a6c21582251b760dc481185009b2b146c55e832b154a2a7c527839b099e2ad42838acd0852365440b82e706162a6c6a682251b7648e416687b58f6a20726caca4f154a0294095830b153603d46a682251ed6365477f84a3223e3d6a91ccd4d0a01205e5528a9f149e0e6c18d8acb0b561c2c2678427246e10cc21a8d4d1b762a6c2808225102a205c3f187d10a4e0dbc1b8817d030a1b5456185bd0add48de1e289c708a6102c0ef8a1a8efb20343be482d905a221a91ac647092148c63f48878a44f28440ef89bea0c738fc0ed8e8e9fa721dc40684ea9c9303440eb4e3b855609b43404e338aa21534715c04f213538560e48e5e9c2710c41d98fd29c0f013410c432b86560eec0524dc5885e0774398817d0daa0e3a6dfc0f5162e2b3c54f8b151aa7039c34886771c95353654d869115990cae0948e4506160c3409581230a3635346a9864f0656384a6a9ce450862354c91692370776114420692349aa739246a98dcb1b7e284413083bb1c6536fe0ef8dc5017e293c6df89c69b8b2a1c4f78dbf84c20ee47194d4d82523914185830d0256048c28d92311c260cac91b8d4d1c0e3712195c30b02520c34095843107761144203840d0d0e0cac9168e471a9236ec6df80e715c136fe05f86771a7536ee0738a9a9a93039c5754d3b9a7e375c12a8de486570cac185830d15c234ec54d432b8862146c1dd8451081a101c1f983d506160c340958123085636ec5af8abd150e2c245b982650e1635244f7922702fa062c0c781dd20c641a45b78785071a120c3a986f51c560cac71d4dbb8862146c1dd8451080e0c340958123099e34ec5278ab5153e36ec4e38d49875202046a44dbb8a362ad4283922702fa063c0ee8ac30f12120c3ad84fe9a770c3421883bb08a21034343830b025204ac09180bf1a76371c6df81df0cee27f454892270492062c8348dba9c2710c45088a1b144228ec0738e1307761144203840d144e1a1c522820b0cee3854723c6150435384e7098d4c9c8b16d442d4e13946a284450d8a3b010226e4912840d0d0e291433b8e449c0f07240ef8e071c8e02fc4f78a87244a0ee42068e2f0d0e384c5b94e47949e271c91283b9081a38bc3438acb1c270954722871b1c2647e47235237a46e489491580e71442077c4e752378816103434380e715c22a6c5108aeb017e19dc701523188620eec228840708161034918922d246b039c3438ae11536288457580bf0cee37941308d3ea4631a1c9188a87149e28445489233817e19dc6e35231a462098412b824b1a8648bc6a252319a9209641268e0f1c3a48be10d82190bb6002c11a522d81ce297a915c5b503ad48a603b848ea44f0f14052812b0379489621883b908a1470e30691c2a44706bc86252218c2a487e021821c875b084419983aca43b01540818082a437011c0bc81c1039e16627ecc06f1fb1486631b82288f23470c0868790a42f04f4192521584ee0bf2894c06f2252066a909c02f021a1e448f952118216022a907c2cb0f621f7a906c08707262144865520b8b7e1cea904c073228d481e31c906ea40b04d44b246098a7618223bac0710ee9480e3168656a4031f743d0828ea247179c89151ff809208728fec61f0435479e31091e6a3af01348eb51fb8016087a353c6a7064943e612d819d21f143de02390f6a3f3013430f8355043d47de28589faa3eb012c23c4523825a148a8f9c603238547c6310805108fd47be2189002a3db021c8b8c39322e147ae3dd82fe811300c4044505d8c06189c82e91c290a7214c89fc02b00aa44fa8f4c34f043d479e028847ca3cb214c04351e3858a462a8f0c4af2221477e30984bb222144c60279130a3bb13ac8edc80d1061) (ReplayFast.packedGroup 6 0x20545b388090a6f40b429ac67309d50cfe15582b10ce614d419f84cf0a050cfe3868501102a0cfc281c9330a0514d606f8d49025a1154393433f84120e5c3e188090fc6139423485370a6a2d9c393834f160a0c6c19f48178f920514204830d1a9a146c283859b0b6216cc3a4845316f62dcc5b38b8b10160f7c26784691a92140440a880909ca3e1c27347c9828a10241868d4d0656141c73c859b0b6216d43a480a508a603d41cb83df102e392c58b8a47166e2df418d87c89c970e5c2048e4b16522bc45148b2d15a6133c1ff86b302a21a440738501102a1de43e181cb068602cc10482aa9c970e5c20483c502ea392c5138b0b159e2754348814b1cd1392e18d8fb91372392c51e814d1cd13ee63e481df13e51f261ff86b302a20cf43e487c50eba21d40e587211f0f02cc33982b09ed71a443994e79828a1024724830d1a9a0cac28d85070e92114c20d8e7916ea2da459b8eff95da133c0738e9912662e0a74cc1850906411c0ee4e798812114c20d80a51a9a39e44998503078a273c4ee89f9099e1a4407381851ed6140273cc4091a9a03d4052819d1266065491381df1452288474c817f044a0e0c73c4e999452392c520817f0db23a62749d011067936ee3488a5e90331ccc40c85009b2b0f941564d5387be0ab26a6c43508a5205e0a2830d1649140e5ba8b2916be2b845b784270d22120c36c80e70e6a2064281477d82da3f3a0a2c145080e1df42d8851b0b9e161c1e0845107ba1b341ac90570a991df60a284070e921df42da85b30d0e36541e080a508a2048c094843501ea205c6a98e931a9a36ec7214e938cee37f47dc80bf1c971a445104d539aa62b2a40bc817171536fe33b8a449b2b101c1e0874915c202942288123086a03d45ba80e70d22390a3bec145080e1d24195851b12661df45948b5f15c22dac5b784250782114421a8b750d22158436c882d0e692c961e080a48efb051420387490efa2c9456583c1014a11440918129086a39145c580f51aa729146a4880b017e3722592c9330a360cac0a284070e921df434383c1014a11440918129086a391407a8817164a2b046a98ae2964b16ac3858d950cee2a9455a8ac3099e2c926cac5ab0e16133c4988ad315ca2b7c592c529227a1582498c69101ce392a40bcacd15da291c073923290171a44575477d880e1ca63638726844f1f9444341458656146c0a285b3081a1c9c81686170d0a17bc2f885e50cce1ca411387490efa2c9c59b8ad30d221b14596847708d224cc2468b3109063dd23bec51b065605142d9840d0e4e40b430b86850bde17c439482270ce6141c3be8b69099e1b143578b7d0b4a11a449984e51706202c29488230a791df60a2840d0e92146c19585b30e4e40b430b86850bda17bc2f88729044e199c2f2893108ee24cc24686f30efa02941e28b250db2205a592cac315ca2a3434882e91e85205e5928d95102e2b8a6cac4691f0d2c960ca8b248efb05142d9840d0e4e40b430b86850bde17c4394832b0bda179449889330de6146c2468749044e199c3398507025239143308705078a1df436c8d948efb2b0c5b18b0d16ee1df45204d959b2a065440b8b25901e27ac5928e929b2b2b8c54d8acf15be28843bec0bf0ef924c60a2840d0b66222e36287268fcf1f9c39a48178d22120c7cf480f8d222b7a3a4c30b065f10cc229427b88660b82113c6af16522c2455e8b750636222c11387c10f9a203c2e741458656146c40b814504f62ca45848b7316ea0c6c1fd870b0852222c19782270f821f243e287cd0eba21d4407826716d6169c39085cf0b6a28ec3a487dd04fe072a2b0c4830db214a42b0480f885216f45b786d9030a0dca197c6af0d662dac2d882670b0e16f42a68551009e11ec2ef85db0c261bcc37e422787f6089c19e8a3b028209f62da916684f7051440b86870656133c13d8b35162a2e2c18d83fb04fa29142da840b03ae3f3c08e812902820cbc3e083fb1716114c0528433072e2bac07a83390d22039c71382831c950cbe214870d08a610cc57582650fb909f61958b3508521c341fd851b0a0e071c2d680bf20462dec2d8832f09d6139c233827d0eee072c0a0854f0b0e173a3bdc6d90e6109f62d8832b166a10a438683fb063620bc3ee852704fa153c2a681410d5e072c3bd8340865f16c41fd832b166a0c6c28d880710223f5c41787dd0f02149c13281cb15d605040a4830b13fa15442a7861d222211ec04a812d0372037c0be81dc84f7133c0a288170a0e1c2c2d58677080609ec1978a27017e13ac4038811101a20bc3c088770a4e072c39085390d5e2c2c2d88930865f205c0a2827b0d0e16d420581d7023a04a422984331b7d09ee20186770b56133c195851b0a0e3654811832f0e4221bc43a88770f8a203427584e5017e119c5148a47147a0c6c21485b108061c2c13385870a9e05043ee827b06810cbe20184cf0d5e0cbc18580a5072e203c5148a3d0b62173c91c8a110b0e202c10585510f8a050418d8338901f100c33b85ab017e13ac4088781039605241e2880f13e50cbe35784030cee16ac197826514422b8c05f880f8b62099c2c38930865f100c33b85ab099e0cbc40780bf09d620443c087ab03960cdc148480f94521094510432f880619dc2d5870b099e203c05f84eb100e3bfc19787dc901f28a45238a210636))) (q (q (ReplayFast.packedGroup 6 0x11045af86771ec549ce2d38b050e3a21d443d87c50fde49cc54152c9837e049c0e952c7831a06f2962c5bf253310ec39e47f187861fc255bc5b51fd52a860b08a368fe3051440c87f115412a162d99126946f10647e747f1967a2c140f185b3072e0ef492989330fe2106451a47f1a05a1c9c33986af16c62c9c0c287f102823f3c51a47f186360fd419e87c10f9a1fc436c8a85146e2adc17a9015016649b2550c3bd028a206494c8b3d0b6a0e5c9298aa1156a2d9c33b8b5e95432a842108b67156a2c145938a8316d20c6c17a820b0e8611243f687a30f860a4c19c80b302823f9294cd25f167926864068788858f4a1c93d414590320b1c4d0840b0289408e21a92ac95bf16cc81649a1a0462064163814595be28d40f085d3028a2682811c819058e2b7c7228d4d24664a6495c4fb9833606f256fd2c508160f140528ab505ce07547dc80b3202a07440b08b6503de2a0c56f8b0504ca0fec1058b6116ce2d7c33b86b30516433493d4fb9a58e408c7e785bb15be10ac7dc840316cd3ee656f826515063f3c2dd81d105ce0f149648b0513422d9c5af80cd0e1619dc90083191f720d5c365821ca5932b7c13282e703aa082c14487a710ee2d845b38b5f0d6649ea963c14102c22d940f78a83160a2b7c1fd8265258d2b7e4d0830b15bd4b1e173820b05121e943e292c906364b1a964c33907364b1e9128b2698c331843ef52c596ca079451a52c38c9208ca960c2e924d94afe0b081bea57b1acc19e52bb814a4ae62198310a47710342d9923b0e4d4ade2069224a56b10cc959c3c525054ac6206902c9fab10bc36c8fd4a55f16d492952ad880e0efc22852ab80e208c2411c82310e94aa62178732a54f1f1419d52a5886a1142951c5c120f14a86219830b08994a7e0b081d0a53b186c10e47b58de61c12165c2cb0f6a140293ec43324f94a6e200900f0d661e0443d927aa533353494bc1290ba54a360738e26829f16d40a791268d571aac90b4fd5830a1cd47ea81dc858f2a0c40c928d156a102c16382e705d2114c2198ade858f27ac0f3928d0816203c4d08b270e92109c0bf8adf04ca089407382c6a52b0f0422852939d0a3bf403a8230a4db0fec18d839b04160ce49368292a51b4a344f552918c36086a947c6e50e754a360ef8a34a48708943efc4270fc21f7c3e887b124850b1e16381dd25171e2c3d952898816203a943d01106754a162d88932a507102c228475d8f521d740e552818c3e186c395527fa4da0d0a93ec30b200549ee33b85ab0e4149e620c902ca4ef16ac41a527588320752936c7c50f490f3e3d187c324d909e61e78279067549ce1fb83a504161acc22483cb067549c63598e92a4df133c275526d851e0f3c19e526b8c2e0232411c8230a81431e11690c6a4d3108c398466b886219aa38ec3ff0d661c72933c409244e3532932c41501a207440aa815f1c92160404780272162490408f80b0a4c7133c4175261819e0324013525f83c628d226ac82f1046135429e47e58fca21e292dc1f116c9206640c81f124b62d9292ec4491fda1c7a92dc81903c6277c9228a349033206459e5259882e16cc3935257899e139292ac1690aa149462da9250a4a716fc2e752518efe3f3c02380cb02aa009a749c3ff1d261c72927c7d10f0d493630e847aa49719141195245882a4912924c52d027d491e11f8eeea48b16d4724524181a24902921c36f03b60b1a920c1d105620aac0af923ca47f0aac91ec61b043d48ee21a85bf08a21bdc39d5239886a1024919c3c508a1489e80a85bb054a40b27dcc16106b50cbe2048307065d2cee295856c90332cec40c90231f71411e0689014a07b08941b8502383de2d9259dc81916763ee40f08a349f730f14052830d13413e1e19585d29dff16cc4994e79899e1402734c14106b9392e0b4835a859b0dbc0ed82cc9b3701c40134d4d878a029259dce4501a2277e28f85d2903320644f549b390f2206c2e44819833a07a40ef81eb136620645b289df1469207607381dc9033206440e85b51675352603b903c93bf034472249b383ce26824cacfdf0a01253621888278776113240ec81d1032392441389df03ce2652413c1ed03d2253240ec409082a20664d981e303be277a40bd0cd05151f9e38686d906361f9a407c43107761142405c40d0e911f26323848c867f039c38686910a02205440e875b0fc61e3444281dd0aba1cd2195c50706560514204830d1a9a205c724833f16522cdc51484cf0e1a16b43a4845315a6106c07386910a02205440e875b0fc61e3444281dd0e6a15742b0c93316610cfe0a28409102e392419f880b0f920c3428d85609017202c51d85a916d5202e2d285ad14790cfe0a28409102e0c3428d8507067e1d24229841b10162dac5b08ae3099e039c74c893316ed202e0a284090a360c343e488170ac3141c3a484530836222c5b98b6715d6133c49980e71d322e0219fc14508120c342298817028a10241868d4d0a36141c20d8433067e2dd477f8b688a07133c40c433f8866051440b87c90a36141c19f8409101e202c81686730d222b84267846909ca201c413856112662b9219fc145061a02942048d4d086603d41ef8533102e1f24195851b0a0e0cfc0598127023a033c23c85031c963524073902d15be0aa42348ec51e6e366c1288a5e9c97133c71b850108d2) (ReplayFast.packedGroup 6 0x34ca003c3eb07c2084c16e82e1056e23cc014800717d619ec3038a2b0f261eec17f83eb07c24b8c170400787d60f8410982dd05c223cc1ec82b1038a001c5cec0f901dd001e02681c50386417c15b8029000e2e745da8bc9050a0bfc3dc87bd10b20e4c8968083186206740d081ab189232cc613c38121bd2f265ec849d184d2ed65da8086973b2fbc66e82851951001e0e281c320be2e74003808b176b1d943dd82ff050a2f8a003c05700b607140e1905f033a2ed4003819117920e0461981ab19692f2602b80072052315c0d58c38800f198c5e480071891315e3318bd51966001e14284e3000d2ed602b805b188233d462b81ab205233125cec05b092e309c5da8b9d19e9309e24b8b9d17b92ed614282ff0f7221648968cc9173b192c86d467b8052165c2c685850b262fac5e58c6f021a328417f87b90f7a21641c9912d18c6013c613867b2422020c24b805b1a1119ee0e1819d0356068462f8c4307020642109cb9d042619ec55f83d907d60ac44798bb517d631b28a9c7bb08820c12684d0db18cd3286312864b0c7e3194635805b0bfa128c8f24c6d838a292415f80f717f92afe5cb8cf104be08d431f8c6a8cf7084c5ce867b19e2094412982350c7e2ec233dc67b04260f641f582b111e62e745da8beb038a083c3c987bb15322afc07b8b90957f19ec1ec83eb056223cc5ce8bb517d6083c3c987cb0f762a648968213038a2afc07b8c08957f04345f588f3009e071407b83d907d60ac40e08bf9025a46ba33dc21307b20fac15888f3173a2ed45f58bcb171a094433d4a1380b215ca33dc3d907d60ac40e28c6d1491084e1ec83eb056223cc5ce8bb517d6084c5e5867b04a608ec5f39069179919ee30380450cc600a40e08a2b0f261f2c3dd867b25d61d5c5e082bf1426078417f4757838a3422109c8f3008a0f641f582b1173a2ed43318beb038a084c3ab8607041e1e4c3e587bb225a19ec9758a991a12302254cc2bf01fe0bfa3abc0451952318a109c0450426318c2718a99057a2afc62d4213808a094c11d821309c633548348c7a842708ec30380410cc600a40e08a99142e19ec178885f12e61d5c04a8abf042627140a48c28976b2fac5f78c6f19422ee40228cdd09c62934129823b176932865f781c104a2280c6508c41009e34ce66e8ca989c62932650c1c917dd323607b8c1e973b23cc1ec83eb0562070c0e081c520be01345ce8cdd17de3104271828518e7072450b4bb5992241a46954b9d838a070c82f88f300860f641f582b117c607141428b9d09c62a6455f80f718b92afe54c858d07c208d4324873f0d222afa5cec285174a2e7463d82350c7e335412f8a4e973b0af41228a4891e70f641f582b125de2ed41ec83eb0562070c1f081c5173a2fac47982dd04064bb2479cbeb038607144798c731a660af46468c9b8406454a639c8f3038a03dc0e181c518ba080c013845f25cd31b615f80f717812fae63692e517d531b6140828518d9317662e82bf0576324262ec5970b1a16142c98bff057a307a5e8c1c501ed2e761ec83eb056232a45ce8bd0976b0f641f582b1176a32a45e892f3173b317414381c3038a23dc27084e31942326c22f80270406178c639847b097a2e7411f88d6a5e70f641f582b125dd4bc663d82bb18114bbe0e181c525e12ed65da83d907d60ac40e181c525de0a0c14292f11795473e0e280f7202e0adc07c91cea5e3087410085e1004d4bbe1ec83eb0562070c0e288fb25db23f401348f78386071447b88f9004d4bae97584e109ba2f62975cbe109c63332974c1c3038a236646b88d9004d4b9e47c80e71812138c5e04d2799b212fc678ccf1047609445cc4cf198b609145cb4cd999b2094c1238c5a99b331ac11d8c889837048480b4bb5838607145f58bb5004e0804636828107b20fac15888fa976b0f641f582b1176a32345f581c508be118466c8cf1006e18dc0328d2718da0a04306823b1456306c3c74d278bc2087260dc69b22da08a41518c1a9a1304840764bb58386071410180270bc24b9c5f58bb5043a31b25dac45f19b21784322828111f2137c68492e91a4e4bac128866109822ed2975c28111b14ba612988d8a5cf4b9c14188fca5cf1784973828511f94b9e10e8bca91e7070c0e288f311e2009a972c28317954b8e07c9016a5c30d3c10d51ad840a080c16d416f82de46b296fd015008e28da96ec35525a54b6e13782e08d9f167c93746c18d821b3c2fc52d9899a131431e9034879310b43488fda8527163c2c4856e851b0a4c1e4828ca4b716e43628536a1071044059922a8a6f10643934145828a14dc8414fd38b563f4c93d4537828a14dc92d52798b7649e251bc5bb146d496e92d8b3ca5af05841ae52c987ee0bac96452d59ace3b6c1268ea4a5a7187c1104aa18b762a82968c6af0a814b3e21d82e38dc6170439d42df85c60f7c16f529f82c64462939c411253d20d62cf89b3106914de0a292730a6d4b3617492c984ca0a3a939c1e3167914de0a2853716793fa6294882e8a6f28d429b85b524a62da25b1c0270be2134a40cc4e31ead1fc60b1854e8a6f20643f88fe90a6e174a2aec55d1f4613dc0ee4537956a16d496481630a0e2d8c55b870d16c22d7c29485a5099e20c440685370d0e2d9c3a192728a6f16d420c9015016614da5b1cb63259716d44995273a4e6)) (q (ReplayFast.packedGroup 6 0x1341db835a8ddb001c33386ed1892304a650c02f00562f2a636d28f0d2d312630786830c720f642c683e10b0a1a5c39386f50e75304e1808d1097d7013496e46ed86021bb468848958c721a5a376c639000e199c2c683e1176a18e4003866707b20fac155861b038a070c82f858507ce164c37c86f50a9a1bb410f835b12ae1a5c0de86e30dca066a376c6390402004c882460399a212746744301800e0fac0e183d9038a0c0430186ed20be0aac04646ed892e451c37684a919a11bb65d4849b1749180e180849719461bb45f584a317c6180c68c889504be31a4609828123e62f2454c460384be165c2c685850b26319c67a860323e6189c8c84beb8dda328c5c68bb9172e189c3018253232247ca376c301175a07140e1905f092e328c12f84a909463324376889587d60f840e280f72092436a376ccdd07d60f841708c09057e297a180cca3038607145d6825f18da0c0482f8be3005604343768c49112a18ac02d80870eca0e4c3dd885117d6328489c84fd181132868708cdc97d7071480b80f7056e051428d830383820bfc1818beb017e07c45214c498dda2eb4651830117c607140e1905f0402097c2308027009a30e46248d192272334244ac10d005607140e1905f04be33d466491390c02212c428902b072611c490880870a66067402c805712ae31fc6258c33032206ac44a46ed800e0c0465086670c3608042c683e119d2118432185f9206a1a5c376873a99432eb46518be3021a00ac12f805b23d9023630c808c8603328c5d6830117c531b66368be298e70adc5e84c6d838a070c636905f0c9e340466884cd09be2d7a636cca3175a0c06634825f2426417402c80551a3232141808c1298af04540868be0989321441c981a72421040e081810d178130c609a901697d7070451d81e516e12ed639d8696973b094c8f94ab9809e433a50bc08b242204545f0497380b612124abc1c3038201340b949198cce428a47ac1c1114e078c45748f388be1184264485fa1fe15bc81a485d8bca1a12314c6290cad214e0f189188f37070c0e2910a8f1f1304330467b8d0e1b142a84007800e328a303c11109be25ca109c1c52412025c0774007800e345207fc3b7046d001e47983d907d60ac4003804117c60a1407f84e3042630e207fc04519a1001e0038bac8187029c07f80c284270704639420f8936432a0fec84b092e1962003c00717c502de02d81c501ee0b645e68083848a18dc8e74007800e23cc01483d907d60ac40868607016e19ec02d808303fa305c5e882b705b2322412286370452473c3cd849d20a63354107805118d507f602d85fd04be128c906408380b6117408682850052029c429821319aa01440278c6b187a07f4128820f0f1e1e4c3ca874b0ede0e4c06081430105084e086849d0425214e2fe825f094618ac429467b805219ec086828519da097c42e87630f361ee417f82b710be013c6198bd1181a439490e8c7f034206ac322903f189622561c08cb490bf217c664485d8bfa165c0e1858d0b0a164c0e2902b20a6083c633905f1992138c254846e8cf70a140e28643209a125c257867b112a03dc16c885f19aa31ec12f885c912b0a14604885f89c62af233dc10d0426335412f9171227d02de303810d050a01f4479802907b20fac158867b09c24bac682805104be3b340fe91f30f1e1e4c3ca87bb07260bfc15b8bd10262304402a80b7243919ee086828500fa0f641f582b10cf5217602c862d239d215e24b84ab241233b233dc13512e502de01481c112e6255c44a84e125d602dc027874b028630da303c58507b2181c395828507d60ac468e8d230e362b2a303c28507b20fac15883e10df6113c65d86071a4518be67484a11a01181e2218aae8603071416c80f68427138c810400791e6004400983d907d60ac42cb858d07c216141f385931076084c16e80070c0e094412f825b0cf60c046378d2b0c5e331233dc3e70b262f2c5f38bd50c5f185431f90ff17390c062c2859711e616342c9883b07d60f8410982dd000e181c128825f04b619ec17080290022004c1ec82b1050a043431788570602138c975860b19910c06142858d0b2625cc1808cb319921efe81490ff0ade40ca180c2850382285c896885f0f7e0c0242bc1c118d6335402684e318e630f2317c62f19aa181489684e3093a1a8642e905508dd18be317845d050a198c31f8ab918be32cc30a8605225a138c2fc885711ea1a843a64ab98c7e0f9c2c990f321fe2ae430a8b9d8bf24b843564ab98b1a12042c9857518c6310c63884e30abe2ae233dc01100260f9c2c9805118d62ed462f4607800e0fac1f0821305ba16142c685970b2620ec479801100260f9c5ce860708ce19ec129824f17622e845dac63f0c2643fc2fc86fb0d59181e5ce8b8d050a0f641f582b111e60f8410982e10c0e07040e28ba5225a138c42f8a170f7e03bc180c2b701f2078c1804b9d87b20fac15888f307c2084c170804500862fac5ce812125d62af25cec1c507d60f8410980ef05c1181e0e08bef17720a14022804119ba31042718c72800f0fac1f0821305c20adc47983d9056207140038b9d0052181c5da8b8d008a010c5ec8beb1796181417f8a2b1793414c3dc4bb5850a0bfc3dc885920a644b4107867b8cf601440228b968cf72e940218c628c0f2fbc5dc8285008a) (ReplayFast.packedGroup 6 0x2160e28a9905fe0a8c606402f994600a462b83010606040c0e181c5010a2f74017824504a22f342eb8bca816b13cc5f7402f9946070c0e2802f1796417c5fb84f317de022e27a80b7178100be02d80070c1e0fac1ec8209005e0aac0438763205647345ec84f317de199c3418147179a13d431b91cf178102160458ca3010a09441ec83eb04120aac5264085994600a418083030206001c2cb83eb07b216342c28593010a0aac63384f309610216651802906020c0c0818085038a070c82f80b5098a2a0205ac1c50386417c12281ab18fd021601481c50386417c045802b1946315c18083030206016c05a87ff100640ac3b6876b018603140438085048a096c0ce84f3028611b4299814b12ae04c20a1ccdd0d5a3022098c14318521dd45fc40b580b600a4045802b1946315c18083030206001c05a825b010e1d943dd8029194607144b2912b02611ab63ba8c7a816b02d4356858d07c213cc27a874b0cce18e437c8bb48e97165c1f5858d07c216142c981c505ba3232356c1c50386175e82f81aa898f13cc66e41ab898a455a05ac05b005602d41228c77098e1d8c04285d70fee1dbc0d545d7833a07140e1905f196611bc23685d70a6625cc4ab8559185e064c0d08c46898f1db40d5c0c3180a1dd42798cc4816b07140e1905f196608040e08087149a28344738763004e40ac026821508da30bc0a88a62811700ac6518029000e0c0418181030c1e09dc140808b0ec61d848159085016a06ac89281c50386417c977804d098e13cc65a8cc918664b843048cf8898f33740a18cc50c124b8469b41ab8b2e16342c2859318ce317c02d81ab21e643fc621883718e106ae02d8cf1035512c68928c6e8357316c27a8637239e2ff20a3c45f07b2161442b90a2816b328c12d802918ae4812045cca3050209dc0148c5706020c0c08180b500b6016402b8c7f18ca312c97790f3009a32d4619825b0356022a05acca3050200ac0148c5706020c0c0818087010a091412d80b518fe319465a90f323ae312c0d08c32816b1174651825b048a0a040e181c509e613d405a905f18b631bc55f82d917f902d6651828104ee0c0401483030206001c8928cdd016a050e6378cc523ae310205ac02b038228ec05a814b028611b43f9892b0e95040e0e181c1038a2f9c5d88d0519da00ac62b84a108ba016c25886ad050231ac100905f098e33545198925124e02d4013804d187a051c3b18087010a091412d819d034232240818cbe828f40ac3a7814708d91ab65f38bb11a0a33b462b84b100b6128401581c3038207143568c6b0402417c2638cd514662acc4938027009a085461e8b030292054404287f508d91ab6258805b094200ac0e2825109e6021c3c88d2b0ec6175c3b680c3182e473c07b82d9191112c602d84a10056070c0e284df19aa417c63582510502021c3b287bb09ea44ac60b430386020c0c68843058d761ab2181c303005216342c984b1060a40a487f856f25b221b2182d137194600a45d68c5709620f641f0844f17c632ec12d910904b607043b287bb140a343c2218304940b1d943dd825b03820c142218ce509be2a1a182ca31168602fc182430386062eb241cc60f07ce164c33385f90df61be4356430399460c0c1228c8486072f8c1819137107123768ec8c629073328c0148c57060618f4003860f08c20fac1ec85851072199c3428681055608042fc88578d761c9a41cc02b190a016404387610d3615cc68c4603990631ec62d84df05022aca181c48100520c0465183eb03860f640e28be717623414644802b021a091402c83031a56180c66a905f055631ac140895d0262215c3c885d7239d180e02c8245021a00ac26f84a7010e1d8c3b0902b0d3611bc2eb8839045231cc60b430380b20914086802b0386071415e85730f3a1e7c3dd839305fe021c14084a718d6417c66a4029860200a46884103984e314a014cbad19460c0c1f586ed07c20b84014863f0c7a31745e8824514bd00a63018ca30606040c1f586ed07c20b840e281c307b200a4155905f17ee0804003860f038216142c991c7046a317446e8027042a01342a78bd1048a01645028a51010e296c3b081510d3631048e98bf891bb317446e824517a3324463f84fd17fd180e0e281c307b20fac01482ab20be001c30784972396180a181c3d907d600a415586ed07c20c0c24b91570ecf0b745e843038c1607140e183d907d600a4155905f17ee1bb465183e117a20b7431f823706c6304c68085930b0a1534668863f17aa1d9c3ed87632056347418191d712ae43e465d4c138c7e08dc0e1858d07c20f9c2c986fb0dea47e41c7856b037e064a5fbc02b00622f625eac113010e021412d81a3189e41b465d467b85d625d2014c00707b2161434380290e4d148e56d81e314410c0e3048c38805307140e180070c1e1a142f785f1004e00a4343867b175a1bb465183eb07c2148c24b84b518922f4415b82dd18261bec6548bd501de125c07c851b1a121d945fb87bb06062f2a684c0871a03016c6744bf78eca1eec68090f117ed34063b287bb23b12f566548bd5196a32cc62f805b0c1a1e42654c25104b6317a624c12d0b1a16142e785208a47001c33d8bad0b1a161462485cf0a4531263058603028919ee30785850b2612ec715867b08ed304e1ec83e70c7e391c97782370d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc65a40c584a6050c24d8c6481871e6c1ec83e1200619ac10f823719b102de1da8236816b022c6884097838607040e2804311aa009a045c083000a328c00383eb07b20f8430784c10cc218e431f879b05ba010c3ab82ab18ba297c1f583e105ba2a6c1ec83e105ea114c56d4083800e020c0458645046e1914333858d07c231b2045c08b000a020c1018ca307d6070c1ec81c1038a02dc05a8be11a0a025c23091c5004e0adc02182ab1d9a094c5ce8a03149a1e4c05d91ea812f022c05a8d051a1600140418203054633345f08ca3016e0fac0e183d903820714673849b09fa30440778145012e026c3cd8027046e178406188bb117a229c12e82ab03d232e410f83b31189030e0e181c10b1a072461b817302e21a2c7098108816b001404182030546001c0e181c50186186c021821f0f36009c11b84611c2604c406284df0169031623080c48263070446381e31225030e65180050106022c05b82030546001c1f583d90556030c098864b238a0adc5f18111028e181c04b904c828f3354631814311ba2f245ce414399aa094c6314131816a031426f8607012e2acc24c84a519d903162638cc88187070c0e28103004d02de13b80c5016e030a062c04325dd02de10182a3016e03142528be7050231aa062c203054602dc2c68593018a04c43258be3050231ac63786271fce097462f902910bd031624080b5050213cc63740c397c20a0476640b7818a2f62045c3eb07c2020c31f8005046a0b8411b85850406070c2c681c501de022c04b809b004e173406180b7021304240fa88f4821302dc0f2891a81870f641f08826816f070446881f11189022e041863f21ce001a042c0410375020e06181430186405c06180b707b20fac04582ab000a328c0a38cd90106021409882d8810b12cc90440838186328c002808301160f641f582ab016e051c66c80850386071408481310426482410680268263165c2c685850b262f741408c66821307049748041042630cc0178bdc81870f641f5808b0556020c0028ca3000e0f8416d8109018631748bf8cd902620a040d58b9d0f2a415416c909d25e10b6602292e88357305c15d8c888263316c15d8bfc818704241f083eb05b60f6404582ab0382030c47888bf017e240a061c0831946042408883e107d60b6c05b83d901160aac00281c3038a0a8c0988085092e009c0618cd914920a0463184a518d5030e2cb858d0b0a164c061879703550a8e0e181c508be011401341318106328c084811107c20fac16d80b707b2022c15580050b2e070c0e0858d0b0a164c0e28085004e04c466c82a3097206ae0d58c7e854733642cb858d0b0a164c3cb8603035708ec633413185b2295a084c3e107d60b6c05b808b010600146518bdd179a2f045e5823b02120aec23081c3038a030c46d80268187257c04b8a570a12296205bc083035602dc1f083eb03560b6c09883d901160aac041800519460a8c18080c309be11b418182811566025c303446d88da23da180c3e107d60b6c15181c3038a01143cd80270be20c0434c8c5c88db0a04181c4f517f90c064808d2711b50a8e0e181c50932030c022879b004e17c434c8c5d11e20a0470b41ab82620f641f5808b0556020c0028ca317c6050c0a381ab0546127c24c8cd48547336408881c10546051416cc09712aa259405f895c8547070c0e282a3004d06ae0e181c5008a009c0d582a3828a336480b820d8382026c45481df117106ae24f8d10828f001c1ec83eb01160aac892414387d60f843b3413187b20fac04582ab000e040e2f085ef0d0903161408c62818713d460440b789ea2f02045c083038a070c82f8201000a010c013808519462f8c0e281c30402010c013905f19a204440e084df0932226c46389270136077c458408588c200141ec81c107c22f7466484df118e07240ef81e3186622c448981b50899020e6418be1000a328c0e181c10b0a164c0e28083048e08ec1218d051d9a32e4100905f0086475c22a8027199a30dc68685550a7607244654083800a001c0e181c107c2071404182010c36010c013821f1176077c0f188ab20062382041cbe1000a328c1f581c307b207141558ecd050223640e08041186e00be0e48a028053078c17e400587d60f840e280290606001467386ed1a1600bc16e80f709fa3042017cca300520c0418181030c7e1bb41f583e1046a30c41704005816e030c0178ca3060200a41818103000e1424002808309be2f7404580b48107332402d84f309ea337460486670c721a6416c808318f5001601780b701861424651802918ae0c041818103000e165c1f581c307b216341f085850b26071422f905f0556449405a80c518ce33d41288281010a13dc3dc87bd181a1db4829839301ee08340438a1705ba001410180c1004e05240278c32818b165c2c685850b26071402d84f309ea31bc60f8251050203dc04382b70ed102d605a8bdc8187070c0e28ca120be2fda05bc02f19460c0401483030206001c1f581c307b207145c68ba909be2e9482f82ab224a030a017c00719460c040148303020600bc05b8b97018a18e4333820117521a6427a8b9105b22e644978a871072090c5d040b7805e02da062c0c3175102de1818ba9016e030e2798bb8816f0f641f582090556328c003830100520c0c8928102805f00a4181862f005d) (ReplayFast.packedGroup 6 0x32463628722991b1f143f0475580ca1d5445e4c898446037c16d4c8588521b6485d877a98ef0aac30d8c76990709a47fd82ad009231fe30a821e98f70b3c8aa4c778086087a639c6eb031e4474061857098e318541574c6f8d5e1c02636c151257931ae36486bd120531a6370866098cf01448d04c65801e005c04e4c638d9217e262fc049237d317625b856c98b7104c3944bef88262fbc2284c5788264a52481c6931205314e1fb828e989f002c0b94c4b85c20b7403890b29893005400580d6988f10446234c319862010c1ab4c4782c2306c93944e989d248c493b4c43849635f2620c67716e130f63578e689873081410182dc8e7f170439f4c379e563aac1438ddc9867493c1b74c3186ae304c10e4c2f8c361a0a470c6d90e691afe18e86cb0d7e2382614c717213d309e60f807505b5307e17082db0c8a08da5f7cbef0a6d306e60991ff06ad305e21c928e98270d5c30f835a982343343904c0d8d8e14da1e8c78b07a130261ac861b1375301671282871c190a26132828891b7100c45490cd11b52ffe12b8eee97fb35bc6ae82571aed2fe65e69187071d2fde2c885830a9d2fbe1a88a3697b32f6475892471b0d2f665ec824d04b23a725f3c7cb10992f8e0c590c697c3354c2274bdd9b123bcc11f8eb497b3357c1208d6c97ab096c12f82451df52f461218d70979b0c741c54bc9813a2f2402081d0979721bc43e877a979300fc04e4bc597822e8c12e8bb297832e7c64c8261194d2e5e5cb8d7c9773019c8a1809e976b3c046be82551d511f463e883749763492c9618738975b0b8416d8645175301ac11b4ba5892e195a489c5b912252e862d584e10e3d2e669619031046201d42b84b979ad609046d94b918d9a2e360b4835c96c713f42b34b2f8d2a41ca581c57f0ad92b7e88f8570890f06342438570957f0f741ab4ab3881e085c36583589533019c04f4a63837e46a40dd4a5b8a56435252cd27724622402104c20906ad295e10a90b494a3430400590be946701d411a4a2b909a1952480c5ab0cee240250bc5db222d27de0c289f6940b055c01349db93b6060459749bb86b20d6c4b2c04d0439257649f893d0bf1256618f80268fd3185c30787028f530bb413284030b5619dc05e88db0f521fa447b494b85ba252c170492b9f9e24ac0eb42719ffa09c41f84957809246d24a5c071046d24ae02380d6924f075c7e78047217d0ace159835e924b012c23f491b80d608c21a2c34507e1244e0b681d892071a542fc4901817a23de286926e91b719dc46d48f584da19c2478c049232d1df6208877c91cb05a42a948e18bf22374117838c85670f9415946b18d62176246ec6df0dd217e246dc0bd051d23662138e9891af1e6c93241098c5a0422231c46316c509e61fd827891a3189c874460783ce181a314c5ff0c51232e2069232918f14ac3f846cf8a161b3a462c417244d22fe02c91e28e1f01748b646658e1e19923bdc4290ef51d9620987648e9701b43a548bd80ca4862458c61f25c11c762d3871c915b1034952460980761822455c069244522a6201927a90e71054724477d8b721df2436c5b324a520de12390e480c7018c41b475788160752154c61b05510d261a487568a9718742a5485f80a24662423c40d15bd14de2dd8536907312fc8b5482780f221ca401c1d725be035a398c42f0e611ffe2df84390e751efe36685508f7b1054928479b81a249ca3cacbe517c616623c8c41103a90026053803300111da626785a50af51d9e36692548ecb1b1c392476385ba0b840548d9a8ec3103c6ca835887971b8c38043778dc2211a154c049055208821bac37707960dd20e6c047039a440487b4757827a1a9a3a7c05923151d2e25b820c854f186c153821c8a97013c2a546ed80d204ec0d781968d5b351411d8d428c5f383470d823f1a8d183632186968c0f077c0f589588453426411444c78c1a00f42634603807a183451545d7803642b2263c46f203e28aa258c1e5136111b630691c087d7180423743e1876e0f0c0ca430380920c0a151c05105450c0e30d82a904390c06261809e85b342044a5894885470a8494e42138256147a106c127007e027a0d5c2d701e5054e03a83810461051e8f4821f02870d342a84131801603da084c5fd049a1952081c1df12b103fe2d784050e3d03160ef88ac818701e48e240b780f21efa05ad0ff0add020e15e90970ae500260048152805f0a1417f40078dc615aa002c007000a020c045802e812f3344688849b19d1022e30c8045097a11ea017c08b0106001465183eb07b200bc10082030556336446b80970502306c1018bcd07c246b45e082bb11b5025e0e088b904022f2c05f88e4805f001404b804318d2001404b83d907d6010c15580b5016e0104651802f05022f12017c0b507b20fac002809700860aac65181c1005e2f8a05bc1c11406077c0f089bb012a2572017c281005d02d60028097008602d4651825318d1025e04580051946070c0e081c5004e17844778097013a02dc17d80c303c2231205bc09d0382224c2f081e30186226204bc0b5194607140e1802711de091c2f084610f36022c0418005000e0fac1ec83e1016e040c28d809b0556087c04b80c5089a0422062c34d018a07245f140c581fe30a205bc24704ba1e6c0508145018a087c098849b18f602dc659413198fe)) (q (ReplayFast.packedGroup 6 0x2f8600b8c4e88e710245f042119db23f147b3803d0422407c2394761a2122a0c5438a8f0a2644046ff8fbf1db23f147b38fab0cee0ccc2928a4f0ec2299a6ffca83151e144c3a08a93086a445c33b871b09c6293c7d38dff08121494094844ea22f14747d14761861a1d82885c469220144262e9832b13bd4416203909908a144067c28f890e363e0287ccda71b5a1c6c6d550f78dea183c8728a90a1e3426495650e5881a1c92866c40d08a5432e1cc8448a0d310ec39c503d8c7a1232411c71d0d66208a038c07120d13dae21781dc9e4b08cc11885db23f53bd610c821b0016176c11b47f18b721fc247bc41711ed318e2138c62987310b47b5479980ca1e623b1cc390ec50f3e1fd83ce8fcf10a43f3433f885e0cfa777c41524813bae0be918c914f07940f588a688eb1b3423a903d0aa1387e6cc84a51b492db65b68e1f1c860af47114b6d85f22db47764ee9831e446a10ac1f11ddd014e10a805297230f0c5c84d8b802a002c06d431f82ae0c7a6c1cd83047e3baa5e8cbd11dea09146c54bd184b62f426c0cd811dd2092479250c580ea4312863c43d07e1430e32585f8a18341042b550bb84e619c2159c2b308f142b638f887108461fb4224505da0aa366482e8da49adf35bc6d282471ae9124e2ed8492a13f163c2c08550a1330f741e98358a12f02f47e9508180b221aa839c01d001e035a82fc23b04a235ca52bc20120bd0ab620782ad14ae0ac25e2c5bb0e550d165ec8345194e2e7c1268c7497832f145e049138822244a303c5c50c0d35b62548f78978b2f1412d825f19812f565ea8d6ca0ab41547bf849d1f21417e10282aca0bb126c6ce5055894612a47b9452f8b3e167459f431f8a5e0c7a6c8d05708ee1d4430e835c9aef16ec80a80a9100535be122825f1e1d25260be856c8567014415946078baa181c0f289488d83104c360872a97ab2f546bb824704ba35ba6bbcbd51aee090c6c85049878606fa81fc61b243d0c7e18f91b8a07b05740134eef83ca230a51fc5a10b46167451f4eb99f1a3e842518da09d470bbc5ec44b183e207ac2584e9f8c3211da492c619124928160208a050141361e0c38bcc80a705940294d6580da0d2e021809e868b0d2c1a24d6183720d340de4bfd9aca361c6b0824104b22ff26c3cd6504c2092c5fe4d619ac2093474f4d659aca361c11e825517f9361e77d823f1b21359675c8ea3049235926bfcd7f1b0e090412c8d749b0f358c1268ea09aff3b3c6d2823f1e1d0ace207804b009e0aca6b6cd7f1dce3bbc1308d6c9aff40f46c3824b1afd40f612682491e5140ce18f8157027d0bce289883485db0bcc17650218b42167c5a24f13882207044accffd12b20fc252ac06d02650bb652a902105da292a52aca9714aa0bdc4be42f9857e0aec78942f385e60be25b6c2c51e8529266f082871d5d25b612388bc86e310741b8495f9dda0d9473e467b884a40f2176c2e905da258a17dc5a10b3e16745b642f98cf625b417a895e85e70be417982fb14913f4e33b84031fa5408617882e912e1405e2dc88729923005c005817898c706140ee46bd8d7a318a2dbc5b719210b2617482c89fcf14dc93592789fbf185c3424f5b861a40ba758c2b1009a48f2164c26505910b363d687cd05993a7681b81be9d332a3c1d489fa9d27401c38f4e69863633c2725c68d0e6d385e19d8e169c93062c116839093ef434470381d086770cec1e290b893b727dc4ed48c78b72231a693c5b903ad0cee19d8d271c5f102c9524e1783da2d524fbc17f13ed383e132920e9bbb034c0af81d09b37003400580ee9b2b010c04e40ed803a005c0764d898c72445a6b8ce1d1c1e09047174d5f864a0fc247bc67f0d861c922d4d1fd25221c8a19dcb8903da0cea1fec3fd0b51140647b90c30a010cee19d8b548b5316a47ad4d478462246c03a81b686770cec206870d01f242e49128b3308520f146a34d5d8b6e15326a3c40d244a2ccc052845105ce10cc8458ae724f2231480a8aa10ce62b140598b0f04ca0fec18d9200867707b419d8b549a8b074435981411d25350e0f681e1145d34de1fc83990e3a34ae7f69086990b1b347254abf830a321219dc0f90676102419790b9244a422c0718d2b161e0efc0b09273255a029414f8abe9a572b9c5478b33044a0e6c1e28d2b16fe2e6477c4d33831a019c0de4d2b86360e6c21686d9030a40f492781dc86772a3c5c38ac52172349c205922516660cec58783bf02c249cc95683dd18350cee214875716f2100c386820b0d660e6c18d833b0f821f7413292b515cd349e07c908a9a4742cc60f48e18852238268ec7c3067134667ef85009a1f343c5474d11a5721142687c20b158934368fe92910e49342e206888a9a130fd419e4d05854a0c4a680c3f90e3d33e680a92df100642fc96d4cf58a5e04fc1f485988d53191c3544cf184ca0fec3a94ced87fe1c82674c5c30b31339e51b92df02ed31065c38c411589215e20b885699cb0c6c0c2836e99bb0aac3338cd98c361a0266ac39d06e53336191838c99930c6c19d4cc58852238436c8183217532fe382914f0e0d32ee2a785510d9211ea65cc5eb0be21a5a637c6d518dd222e2db888a8a03133c2868500996b2e243488ae68a9315240ba4cb386420e3a3aac45d0ea91f8695387e099531b143804ca38c7a17e2650c3d5071d) (ReplayFast.packedGroup 6 0x1e3a0b7c4e3006e1a8489641678df23d9a040d04305b501fe32f81450dea1be432f86150c1e184c03f81cd02ce440403f86f50df2197c30a860f0c2607340b383331a1e02040b7821108d22d0a108c53304221bac372831d06b211cc1d087430a2d0e861ac83db07b242647df8ed91f36407c12784991e923eac0958fee84230e7c28a416f810211a454340818dea1be432f86150c1e184c03f81cd02ce0ccc687808107f20d740a086d502de4b5c5c88a3d151616bc1cf8b2d0dca0c745be8ab30e862b0469e8fbf24d20a1c4408779039505be37a86f90cbe1854307861300fe07340b383331a1e020484c85fb074205bc372831d15660d641ec83db04220eac4ff89c70e860bd469e8fbf1e920a1c80f8fef024a3802108ca93149e1d0c7df867704210e861cf83a1137d05be53883ab13b9020684c8a7b16962e440b789e701020e8c59090f9014201a40358bcc86671bd4309807f06662bf453385251a1e154c1d589d502c6289c0fd9237161d1496199807f0dea1be432f86150c1e184c0e68167160a149488043338dea1be432f86150c1e184c03f81cd02ce0ccc5418c4f16790cce37a86f90cbe1854307861300fe07340b387611a4e37fc7288d7316c20ccc7684d738df2185430786130dea197c03f81cd02ce1c6c6b94e5196c20e6c59086e516b63f143a0923716a937fe37a86f90c1e197c30a861300fe07340b38c4f1a4f1bd430986f90cbe1854307807f039a059c53d8d271bfe29c41cc8b609bff01fc53d86f50df2197c30a860f0c2607340b386e515261d0c6b9cd3d06662d8269ec6151db1349e03f8a7b0c261bd42a986f90cbe185430781cd02ce1b546878399074e29c44df86e502c62a4c50887431fc6401c9344d0f8dea1be4307865f0c2a184c03f81cd16c2059a3b0c6f50df2197c30a860f0c2601fc0e681670ec22d2c5458c4f874a2d8678a8f628ec31acc3b0910108d22d0c1d28f648ec3442c54341cda4f21d942db88f70e4a1c8c2d981cd16862bf45578b3d14f62d2c234820b1d8507363b08a83146a2c145b08ab516be0e940a8820b017e39440e68dd08ec31d845088a671516293c5438151017e11a472f81cd1bd11d863b083a5073e2c3c57885250dca3e243a28b168ec33d4475b852504162b042348abc8a4b2c2c2348b088a33343c587451796ea11a45be451588d22ca2239c3d307aa44d4413838a82cf1bd437c865f0c1e184c03f8b5908e62a4430a8167074a2c5496b81e31489059e5ac847316ce3d440b38d8f093a14647ac41679ea22d9c0b389ad16e614542348f5f16f648dc29241679ec6059c7a8447396ce2a444fe80810756363c7a88f630146059e5b9808589ba138c7af81271bc501fe309860f0c2a197c37c86f521ca1d840b38517135a2d9c03f8085014637fc4fe408582ce1bd430790e50df2197c30a86130ec2145c042847308624acc52281e1135911ce59a839b1a4d02160b386f50c1e439432f87610df2185430985171d6e43c458a820b159610242398307010a203c5758ef9044a2cd2042d041010a06f24f5c23d1ae5145e8728b67222e43947c38acb170e27ac5bd8b730a26313c88485171d9a43c41058b14989f43947c38b8716e6144c88b8acb189e27f40408da71b32363c6b18da109c6093c69e81291b0927ae8729117159627ac62789fd010237fe6c783a91a4f441458a4c4fa20a06f458a913504163b1c6b1849d1d8527ae8728f87170e445c565910913d643c458a820b1da63b324f5d0e513fa44145b98b1508d20ea47a841678ec2183c30a86f90dea18ec0b3901f13d63c5476a823d049e37fc0358235061643da4f5c6f50df2197c30a860f0ec2059c80f80a31a9a1bd437c86150cbe183c3b08167203e028c78a8ed5047a313c6ff4519a26a06f228bc5530082028400b80a5024a44140b8840b1a4d0cee560867716d5059e3b0860f0c2a197c37c86f513d6145c204913702ce277c19d85191f75059e32f80a30c26177c37c86f50c76154c0b381af231e450c59d852b0afa15327ddc1ef134d146637a860f0a323eea8a1c451101e10d437945198dea1be430a91370cbe183c3b089eb014643c43598518a26f1be430a860f0ec2029428b83070812446c40792c2a25716f459d45178a2e1bd437c86152209145e37a86f90cbe1854307876113d6450c28b8da32255145e30986f5246e1d8430786150cbe44dc19d85250a2d0cee19d89aa8a2f145c6d1c20b1da1145e55e8ab512ea145c03f8da2a26f184c37a85530ec2183c30a865f0df201048ae9136a2871bd437c865f0c2a183c3b089eb13be146637a86f90cbe1854307876113d626245828b0f0a3214947d1512b95821acc7dd49eb814a0c3488289eb2256453c8a18ed0a29f2c144ea808121f1450e8a1820b138d450e1d48f6293d74414185830d2212174c8a18f631d32453c1d489ef138e27ac10585131d99453e5848b050a263e8a74cce99161d450e0479187226f3b447b1823d1e2144ae0de90412237446c6b38d93047a35e288dd11b04aa0924752511b9d7608fc77e5117861a11ca884c12b0149407e78a901f1da943de7a4871b1e89407e12a90f8989f01ac8c3830b189d3b5676a871b1db13c567b3871b1ec937fe78b871b1e29313e32f86f920820216042915c8ec3184c30786150cbe1be437a876121ed))) (q (q (ReplayFast.packedGroup 6 0x1d9e1c6824914d5083e34d8849041d18ce17c86331a2518d664586d507c60fa4660838d04920d9c53846338ece346c319805d0e2e1c4c07a8697056e191431a8849108231f43008650908318cc02e88430ca218042fe8f648c6b18d43dfc60119a518d602e908500c61a6c643806512da18d43a78baf008631446528cbd025646523b3c48105f21d9a3dbc04d23a91d9e36a805d0e2634943978b6909921bf422a87048eab0be468946a18e5e251a2bac943128e1d044ae42f986d20be42ba86a10c2a1c5c38a82010cba17e4652858b0902164436a856b1276157c62888ef048a096c64390f319791a862ba836905f2185438b8715040219742fc8d210df232f4652825b11dd175612490ae8aeb34f41b486150e2e1c54100865d0bf2004c10e829f0b2a162c2c18591125e345c669839589c61e521b4c05d02890be602e8baf0982051210bc3ed07b60be2051c65d0bf1017610b805d0d3a18ec31f8c67064e125c8f380a306d2475c6908baf197a321c0d6884080bb028c02e8a2e86d3160c2c887be842f085c051805d1a4e33ba10bc05d01462ebc2518cea820717543038103129d028e02e8043014631fc63382170f6e33ba17cc12702560ac210bc05d0146319c0218c7f05f2019c034821709361d5210bc7b719ad028e02e80a3092e40620a1c4f31841028e17c806700d2017424b83ed07b6050c05181270256085c1b4849b18a20e5442f808b05610e560ed8c0a86d3017417c806700d601a40a18497014604ac00d8c51042e1c5c38a820106d2322c60086150bf218e427e8c9286d3085c1f183ed05b61c5c38a858b07d2164410081db1832300c30a85f90c7618e41ca8575184a21fc6104217981e076c626414387c60be4033806900d6006c02e871707da1c541f48201011e085c6078c81189a050c677861506d217e416d8c9f0c760aec1ca8cfd06da038c4bd414385f201a402e8c4d00d632040338c0f011e0f8c1f48143072e092c1b2838b01c6258210bc2f9033a0c9c034806b042e050c6438c5106ca092c350414380ba125c2c185910f6e32f48f384550285085e10b8d1306d30be4047806b00ce125c1f683db07c6185489982e524660c5210bc2f907c6019c2c5806900d601741f6859105b6085c3aa863b0c7215d41e18369195a13f4601436987c60fa41ca836918b213f45fd436986d23004603876718490da65028c79192e324c2af8369057e2b42502c4fd198e34e43b3c2430abe3baa3aacc1903b6315210bc3e307da0be4033806b05b6023c00d87170e2a08042fc8615042e329c80182ec85f3017424b82f908be17842f487b70cc2344a17cc4970086027c1f6859505f21d9c106812101610be602184970142027c02e871707da165438a83db0b160f8c2c183e90b2208040138137203e1d9c10681211f8a281409f81b3030e30c46098c1f056217e46a3808b0f6e33ac6898ca50f2a334c60a8cbd190e18e417c8037014e090c0ff87549fdf029c0ff82bb04861d523b3c4970086028402e85830b223fbc633876723cd407e02e84970256406682b8fef99a633ac24c8d029f8b0fb41ed8219043e186c1584fbb857a297a7d5c2471949341e65182010c423944645885f194e0914683405d80ba125c82b8cd29ecb336c69e8c9c80bb3c542548f65092e129402e8bae94a72eec5cd83ed07c60b745cf824714a5017610087150e2e11842fc86431ca2010c6b2821d04ee03e46818d1b024204ac60a8ca5190e091c02e80829ecb3c542548497237601b45d7474b88c20fb42ca83db040235943a580a1025602c41588027063e086278acd131947080430a8ca294a70af45294089a2a6213202bc057034a022203cc64b00f23b56266904c9da700c48ad4e518e2e1c5423090c28cf321643588678995f19d400185d8988b126c3044c2d8c0212a487e470f8e2e1c4c38746578c5a016464e80310c02394465786570c02212c428902b072643f430480890a6630b40ce804d069a05dc09d81a31889394630087150e220d3c30f86d30a6611c480c92029a0f09dc34e862100b2329c3218d2d1ca22fa48f08d07022a020a728c69d0c8634b413b8059194e04340414ca38e2e1c542308ca299c7012414f811b217d21a60d680888f331c5c2ca83ef0b16160c6718ccb08c21aa2037c02b0946480c4348851033a0e4c3cc913f00de3052700c02b005a2f1a6ffc4e308dd34f638b87111a7935ce38b860d8e26183269ec2a1185d022625480889a4f344c2518bae90ff0db42af887e945f2ebc675849d19a521fe15e8ad0896312c443f81e903be28ba687c6e70ad5317e07980b08f6f33ac24d8cd28ca70bfc3db87bb0d36213445e86530bfe3252387c6430d3d1a7638b87150402117c31085f88c6f0adc34f46038c6e08ec387869d0c05313e2068726979b37bc24d8de8976b017412382bb04512d861418dd4869701ac1a54b0582e64ab40bc4ab3935a19dc4d1420f8c02083a4abc40b03a11ca61a690d0845318b41144413882616cc39447d7886a1cea3c7c34f18bd1d862a9852b0aae15342be8b3a8aaf01a40208556827304e47cd46a18fae43d2292c497066701fc1994517976a092411e8d6a827336b424e8f88801304e40044515847a3bca239c29f10bd0f6602c8245010d0e8614f8956866718ec33042118c6e429a0e6c07f0c76) (ReplayFast.packedGroup 6 0x443c42c80fb909643a202ac0571a061efc339805501f6085c67782ad1765085e30a8ca3175613049109133042e0d2c67b40fb80aa1efc02b805d0e2e1c542c187110b22080417f8ccb19de116c302861501f6475c0308c350aaa33ec304853b0fe60e4c2fc89370e3633fa1c9c6250c7218ec31f8cf719fa320433186a303fe1d3207dc0570726197402b8cb70c2a1efc38b8715040217e447782010e2a1c5c30a85f9002646d401280210bae015c665825b0492327c640910d11e2326c6078bdf0612138c07d889a872701748378cb707c60fa431d863f19fa1d9c64042ff80aa3c52115c0692355015602b805519d502de12680590451015602a8d731a35015617f8ca51a060bfc05b80550886189c3df8baf072640ac11587bf0bfa015c02e8201197a098432a88490d360e54670861f1ca21e642ea8c7c872b017401883eb1a3e187c1ca422b9a061efc17f80b70c4e110c5d783930cc632f42fe871104c22a4435785910b061534476822a8727189c2fe805d22ed02de02a84430c4e1efc2fe805d0726212c424902b0d36113c03080b709262e9c5de80370c122e3c32b8b948927018481587bf0bfa017424988bf18fa325401b8609179e30ac32bc29f0e51124e3df868d20561ac403085fd00ba195c3a5824d09261d3a3a5cc7d180200dc0399103179d1ac62fe805d07da0f8c15b82e50e9e31f401b8ce3179d195e2fe8c950cae0adc3a740618e2a1c44030465799c2308c01b807322062fca249c7110e26349438d86911529113e02e8b9f016e31d4126865687271efc2fe884080ab110c31387bf0bfa015c02e8ccb193e2eac02a87f900ba00dc5ef829f0f1e434467d834d0c1230d202ac6270bfa017465b826121c2212c428902b072600dc5ef8ce3181e0154434444380ae0ab4675434b80861a3402e83ed07c60d2c54c8c81181e0b9416280e312fd0ab602e82ac85ff340c3df867306020bfc021806d096e359409082170e96124c10e42ff85fe334a05bc58b0b2202da17fcd0306021efc2278baf00ba17f40b782e70d1a19cc38887130062097c89c884b109a214481587bb07260fac358844302260bfa358c05d07da0f6c15888b117e618245e3834d1c0d113e3df805d0bfa05bc5f282e70c9e2f042278bae8ceb0adc15e80c31735113e3898a9300ba340c89c80310d1a0c04428839308860b9c1f683e3089e312c061444f85ce1a341f683e305ba36ea17fc96912d619dc34882fe88870b9c1f683e301f204741ec808705c201540618c008603015c67542f98fea0f62086c245021a016485083d8855b12dc0a240a38e2e1c4461740578d621c5c38980a3112a0ab402b84dd09be0be4694830317d10be622180a3055a015c26f8301089e0c0c17c444f8146110c156805709be113a221c2ad00ae137426f8d3d17da338c221405780ae120402e867491c71c5c1f683e30e261a5c07a864505b5113e227830109ea18ac02e8c1d10fe300c322825f04ba2e4c603911320da30945fd90eb00c50c06227805709021dd4471804911ce31d412f83011735239e024844f00ae12041268247173e0c0603381190601238e5e98247179d21fe60c8c03048e300236bc0670086160c08c90b51fd63652051c4f3055a017438b871504021a3c69a84dd0dae34b430a892f01462d7a36bc2ad09e6015c3478d3509ba120402e864f0ceb130c5af42ad8e2e1c4443f8cd70c2a1b5c02b8ccf11ce19d4339887f19ae185402b8ccf0e2e1c5410086390bf20ab45ed84e1125d0ab643f8cd70c2a080438a87170c7217e4009821f043a1dd463e85d7089e0fb42c188f1193a09145d381191b2a3fac156467580ae19d4667487f80ae333c22784f309ea337c605877518fa09341238ba7193a047c0d547558d3e337a36bc68119b5113e02e8a830eaa113a33ac4f518150846842869b08ba07fc87a82110dae1b643a68a950cea2a223aac75500ae0174100861510fe333c38b871511c617e431c88e789e6337a43fc6150e2e1c54100884391de028a3aac05d0e2e1c5410087bf1086185435884dd0eaa2a02421c057090201742618a828f2b345c18187948f7f1a3c68b475591ce028a376c3db0b060d340da884302ea04940eb46b180ae340a01bc0371bfd1a3e38b871119b118ce2798d348acb13cc5f8444f80ae1204261444389ea307217cc4f517850ad63488a9280c3187c8fc834f17ee1b4a02bc05d0b061644319887f05f21abc3aa8cd3197a34842a6805704c2092c12e8baf190e3294324865b056a346c27e8c1480af32f469085ff0c561c24388916f10962124428902b0d3642141c98c4500ae30ec5d78061190e192454885ff0c56117438b87130d2e346c549868f045723a43588a8a80c30194030822b042231441b185590dd90be617c8d130f7e21fc4a7884b2056110a02bc62b006243f402b897308de14a426785a50ac9110e02e83db07c6334c65e8d1f0c3e47e461d803b1a4a11bc1ca8ca5089e09742218a7a872b16542c585830b2234f41ca494f8c56210243fc63305f212046898d210c561bdc68f85910b0615346698d130c020174692887f18761fe4304487f80ba1c443db834d1c0e186c68b871b16ce132410b884380860d340da8c6502ed210602e86508d6b18043518651109640ac4328c2d08e211ac35a8caf176d0e5668b88f10729)) (q (ReplayFast.packedGroup 6 0x188422f805d0e2e16541f7858b0b060804354864300f202dc01b8c99198e000c63c4037990e01644358cb1010634e2018c00110be09dc34e8cf31956323c3218059010634d2016c0610a0e000434e8481005a415c15186330c72132a016c4810a0e000434e8c670c42160c2c8802d0c7e132c8f3803117820d3c02a403180ba2a0a016c0010d3a00b401b8ca70c7200c201bc05d00021a74016803700c2189438980670c7219046948c8b060602dc5f490e30219019e03380010c42017438b8715040209142798d2d10862a0a01bcbb30c7202d2016c02d016a193c000806118ce017402d803722e203ec043802b0aca0c0c31940fb80c204540878cab06062f4a033c4f3192500b6327806100021a74633805d0c82019c02d8037005a323c63a8303022a02dc8f6402d8002319c327803700b61a743208061005a329402e811501f60f62016c64f0002188402e802d016e0c0c7de8c3f10d61edc66140fb80ba45c205bc0010c4201740158e010f6e01e2033c0010d3a1904346845d00c21894633832710be09dc310805d0e122edc5cf8b9b177e0c0c0ff824700ca2e3c435811117460d3c3db8bbd172a1a8c31485ff0ca6212c15c88650bb21adc35c85a70a7213c4332883080c3000434e86210402018402b810300ce03ec05b8baa81f72e7c5d983ed07c639443218b9b17760b741238fba816f000402b805d0d3a01840818067176617f45cf86250e221c4c24080fb173602dc12386410caa2efc108884881f7018403380010c42117c38b8715214602d2033c00110be19cc1f683db00ae0ac407d806711c503ee000885f0ce60fb41ed80570562041403380fa820b04240828cf6821300042599056820b015c339800110be0fb41ed82b100020da425984f7181e019e03381192165040e00080610d3a328c31c8839016d03ee27a814280af0184000869d20ae015c25f8ca30c7202de5d580b589e62eea02bc0010a0e47c4239905718ce117c1f685950b0616441008057016a132c08f8091016211d205ac5070b16160c2e6800118ce11cc8f8891307b60fa40288c850205028e8328c6680af00048f88c670c42117c38b859507de162c2c182010d52015a03ccbe9179e2fd48408bd680c3000428391f100a2415c030869d0c42117c100865d00fa1c5c2ca83ef0b16160c2658e510d5218d4698406186d2162c000845f040218842c187170b2a0fbc03e85070c9e132c3548c6723e2015e83280518002188402885830b22051a02ac7b70aa100de03e83ed07de0f8c5e0825f068900c62798cac80030154283800100fa0c0465180790f7e0c04651800100aa017402b80310bfa00dc64e8c7d00b202dc41582b70e1e337a01bc0550f7e017400083011946015c01b803199ae329c64580310c0a137408a82f908dd015e3df83011946000403e805500ba080402b8cd7191600c430284dd03fe016423787f30ff61dac0518087049233040308d2f020a34b407d86310169041623087170e2a1c4c32190090bf103ee60c84f71a5902d666b860508b6141c03980b51a5a198c3a686a31a62191c76a40b585ae1c3a051c3011946000402a8105021e30646718be880af1efc000805500ba1c5c38985fd00ae31f41268109016e212415b869b014613845ed88f119c6176c60588bf0ea9028e1808ca3000201f402a850700ba1334540405780aa1efc000805d006f3b4c815884b0212321a001c2bd0219000602a805707da0f6c10080010c2a328c6658bab0086488463f80370d1e33cc15884dd014633dc36b800281471c5c38a80a2806f000402b8ca31756488413b8ccb0c2a015402e82011a7a23c46798bdf0c0a137401b87f70f961c5c38a910f19ee028e31c892f0bf1000602b800119d5000e27b8c0e8003000468980030d1e1c5c3068d348007015402e82010006336c181861b1a7a028c5ed8e51193a09dc63e824702220af443340038c4e015402e86010ca2212c815909d0b2a162c2c185910f2900060018baf1a26334c000806d0402394430f911f0c9640d48a6858b0b2240a405a400180aa137402e80fb02de321c7d5862d0c8617f438b87130caa212c815915b000218dc114416f992632b41238a8681f7015426e85fd190e18b407d824b150d03ee02a805d01f61fe483f40fb80ba00ec3fc805d08d614cc65e86ed1875000e02a805d00062ecc5d3862702de2e7c10b8b8f01f6427210bc05519c613dc5c9416f80aa000c5d384dd08b62ecc31385fd0d1a19cc230805d07da0f8c38883e90b220b9c33a816f15c22e3c5438b73057e0b740248bc100e640a487f876300c204fc5df8bbd069a1ad43598b0880070154230805d07b6160c100804300da344c2fe8003042e13740b782bf055a2f9215fca8705ce1a341f683e305c2030c57082bf10fd085e17385fd00da1a3423083ed07b60f8c2c18217055a0b8460580c3176a31f2156c119015242d404e802702aa3f3a10bc2e70ce60fb41ed82b117b613841428abc8007334c10b861f1a26015426e86270bfa017468f800308d603ee81580fa8007137422d86270bfa198c02e88d1109640ac33c800322b5085e689804300aa1a341f187130402394410e8217053e327480684dd16ea1a4457042178086087413b85fd00aa017410b8bdb09c223445f3910e842f010c10e82770c4e17f402a805d09ba) (q (ReplayFast.packedGroup 6 0x35040808dc8820b042c07e8d508207133c286833e81e3146c04b40e581fa040469f40c19a9e042c6e3405b8182002449480e5016e07042da805a8183002449480c101cb228406bc51b0ba503064a180c1128e17bc04885e101ae1a44340892f120e296447e80e501e2079c45b40f1882a16d47f580f103da247a078c3071905039607c80130042235406a81f9123e0c1c80e40d7818217bc2f486971f8503064a38943001224a42f785e90d2e02442fb85e1003617cc01087430ba6247c260851b0d0224bc45088430b56030406b80a7065e10240788907046a203c0728e21044a243a06bcdb50216040428040c1914224bc3a1891f0bc2004c010872f0d22241c197821d014e23f406b8fbd017a1be469d40918182024448f81ed11410306230845f012e146c2614091812216d405b80c081f71b4c38340c18ba60024494851b114102462e980970a3622842e780910b7e16f42f485f30182103422884310f6903062e785d3012216f428389430bd217cc38387050d5e450c204892f11fa133c84b40b783c22352053c92f0cee23f2048c0910ba5025e00489288123002449483c508c2006c009845f0992146c04e408784a608ec78740838b7a15b2037cf3b1d5a0a1c6ef40658866425201bc08702f100be0f181ed112500ae2da85ce80533e0c27e8e348013125c2f485e10cc200dc01480010026006c24b806f013e17a42f0846108be025c8d1802b00123dfc7818247005d002603780130036125c04f845f00560244090820d005200042f085e908c2025c8d180370142087410f879b064e067422c849b1e1e37ec71f81ff00ca020c1218f61036611541a68e8f1f66399c29d8008810722ec0e49063035e399a015c0130052000400d85e10bd2117c2308097234600dc03784970142027c10e821f0f363dcc7c88f07094a091c7c688bb041a04846f781c91cc606bc01540378026006c24b806f013e118422f8083006e3dcc79c8f91025612947c640a39c4600f627e8f428053125c2f485e108c200a401e86611f2100f623080291d8e117c7b9803d0026006c03784970142027c07c84a51f1a083409581211bde3ce471c8281173a029c3c9876f0182072473181af03b63a32014c0130036125c037809f08be00a40418037812204ac79f849b1e6500a624b85e90bc21984009801b00de125c050809f01f2118422f8091041a0484051802909362f347618e35006a029c1408b9d0f261dbc0608e15035e00da014c5e90036117c7bf8ecf1bf638fc01e80a70502470c30187931e1e1dbc3dd823501820adc01440a380de004c00d8497013e117c04881210142028c767824f1ec206cc83140b5850237f2051c49b04a63b0a048c0911ef2126c7d04091893e12647bf40878d8a021a044c5ef0bd217842f9857480f3251c3a0894280df01bc24b80790a39021e22f84651ab9001e2e0800680f301e422f846120aa020e24b85e90bc2198203cc4611b3a117c6cc807908d224ba03cc483126a4a1449d406f88c2117c0378d991b3a12646d0406f88c2117c03784a1094e3dca037c46108be3de424e8f8c800f1184232800680cf101c22940618a1624ba02ec7810ed1016e38985bf1fed01665e88d8080af07ac02ac1e51371014651d81e3168500ce1be83788063176c42e402f81f2010c0188497093e3de4093812b024237a47998e35005e3c0c0288f51088200cc81f8219043a3e042ed82851752384c52540519c6a46dc01b403384ee38d40538f33006600de0ed8e8a80671104021806b014206742ab8e5f1c2a00cc06087710eda1f6c3dc83b1075e0bf41938363056e3c92017c043057620dc3ce81db0f763a2c01791b71f023d4494e8441242900c632784810062130c0a2403182563ccc0938de9024238d427e8f8300be18ac02180f9028a026c048851b00623c0c15d88370f3a1e7c0ed87bb10023a2c01784851f02156491e82a71156065470981d1096100c66688cd30c8a468c11a85fb0c360adc7c0802f0f7628aa016c02d0226041c6a5402d9c4604046c2402b9d1a076c71c40038b66313a000c0031a060004633802b0d9a00b2015c001005618843db85830b2215448f8402b800247c465e800106d212bc25d84bd07b6319c1f4835b02ba05a434e802b006211cc6898baf04c219244df81a51a3e33ac6438be518a217fc037403180020da425d8d1300020da425e84bb17821a7401586490c8212bc02e80310cb2212434d8037190233dc5098c9e806f3294424805b0d36346c2b98c8680632eac5cf8bbb1736019442a402b80020da425d80a280070004001869d0c82191c030868f0c6633ca001c003005a00ac32780a30001000e0168003000218842c1859108aa0152016d1f1000100ae001800106d212fc68940038006000402891f0800700b4000869d0c42117c38b859507de162c1f1858307d2080402b800317562e8c6518e510d52190c5d98b9b071a2efc1b38a528007015c016800110be09dc34e862108be017438b871501f6000c31f864b21462f046778c9f196e33dc04490668007015c07d802d0002217c13b869d0006341c6778c9f196e320431c825b00b2020c67b400380ae03ec016806100021a74312805d0c9e2f04018830300062f7c64f8cb7190200ac086805910d60af467e864119ed000e32780fb00021a74312885f04ee) (ReplayFast.packedGroup 6 0x79c0f589911666053c19587490b6a2cdc2e88ad3089e16f459881950d22060474d411b878a102c22880a5086a10cc59b8ad302360c344628991166a073c578802d0816079c4ee81d5165a01e603c871c839f102c22880a502360c344c883dd039e0a7c1ab81610925073e9398e452171046e08d81cf24e639144ee81eb1665073e08d840b006e2ca4552845107ba029401681251836073c0b089dd18b62cd434386771b6e06b47b7411b881600dc5528a7108a210cc052802d15e227dc1058ebf023649e480a8031024a08cc28b411b96522a9459a86870cee3b8a016c11b06862ccc209811b0a6e16ec205834316663f3c1a481411c8a02cc35792790ce61c440e08af1005a114422983f1052e0e5c1738263154a0fec538828f041649fa016c3431666046c219847524b635346738f8701da3194016899088eb10cc08d88c5062211d41a1c11b0a6e1abc93c86730b76102c51b9015028202cc0f789910e92411c5698aa517d6316c5788a7107f6082c96687a50f8a0d0c1cb80a50252171c766411b966a046c4c884852566124e0f389dc890b26445948435166e1d0459985b512662cc42198ad30b56040a08dcb35023610d459b874108eb3e1c599411b88161d245698b29166a114c1868aa50d0e19dc23a8b33029e48ac59b80f5023624c223ac741166e05bc0f589dc88e70f0c0dd446f8906158a235c5bf0fad11962a88ab90a9911862d385cd0a0e146c5948b27099e19dc23484e488bf07a44ee445d8b7649e429b84431fbd116e2df85b30e7605ec39e445994f62a4c3a18a90889f16fc07a40a98132024c01340078152011c003444d951e29ec3a38a908887105c42b88f7205a19f416b417b8c8240b4333817a87df1b943ff43ed80e6123a1f5c5bd22a10fa62de852b1a1d0f8e7e6826687b7047485f43d98096249423f83b38c3a1caa056c669015a134a003c0071fb10ebe00386c0872b001c74e4393800e25621bec0071e250de600386bc86ef001c35f4369800e240a1b1c00718d509c6003827086b7001c1bb434d800e24621a5c0070f790d1600388dc8607001c81b4301800e40e217fc00724c10bf600388d685f3001c85842f7800e428a0bdc00702f50b5e00385f8804f001c01342bf8b821b8c39b42bd82422a6215dc3b720c10ae629485a710450ab60228478854f461c1c7823080f301e443742a3a46a15b2146cb15153e19dc584425f8c7e2ea212dc22f0d2d094e57286911705090e21a873e842f0f941eb835683ef01fc330411384160a32082c007019a406a05bc00f21b9029e2878b5e80b7016c0538df509ba37a2053c4e109c63de202dcfa31bfa137c7c0400780b624fc0f8800680f321f461c406184d20c2417040258b7e1cda003c91f000e016c49f8061016d001e02d893f114e001c012830d0bde1784068904712ae1a048cf87b7055d01860128007061a17bc2f080d1208e1a041e2919e804b228402d81ef127d004e218801280430ecc830401b81a20aaa004c74124ed001e00388d50012016c49f81f7116d004e1d987d8800f17bc2f080070b76044a003c0a700b6018400385210bde1784341810500120184012801b00260084095830b025208744778c9b12ae446c1e08176800f016c030851d08162534053805b127e041400480610bd2178423080250036004c22f8521000e13240938957043a08dc0bb83c1011223ba003c0070bde17843418013098246d44778ee31b6e09447a64007800e01e2082c061048616e442d81270252117c23282170a9a041447942438b72102c010892a83ff2e5c11f82591e3902264f28089049e094c11d8efa811307fc11e8bfe8013016c49f81ef0012228201bcd110149002602d893f000e01846a6812b025202241218123006e17bc2f08683001211840538e4d1f9613f47ce4037878a405401b81be8487016c49f9273016d02260308d4d025204ac02d85e10112103480a83c511960f740df80370d8e26ea114c4350e71085e030805b0a39042e0d9857081b7232c1e292ba812f102c3354061812e117c23084c30bde1784342806101b6029c7d140db80b624fc030800708be118426292211d9a17bc2f086850012439406d86f51f4a1a847d440db8026117c01092791f5e036c08582171bf1018602d8061127d085e14388f884233b3482f8d8283ff3b9c1208f2883b30bdc1058dce834b3a4c95440a7814e250a004c5ef0bd2002434b4065860e0192017c40b0899002602d893f000f001c00481eb03e222ba004c009000e10d417180250036064c01787130bde00942f98021114e0704205902f0e92114418683c102bb09d46af402f886a1b941dd838f07aa00ba004c007001100be2f785e90dca41ac1dd894d21520e42004c1ef03d6223a003c00703e200bc0b781ef1131001e00481450136069400385ef0bd2009400d83c5014a0c2c0de869902b906960f8891e82df10d495940b783ca2352017c72d005e07bc0f28899078a02da0aed06b0335051e36688e48287082c17a8eaa822b411c34241138d0a4ac201bc025002600da088cc8d0671043e20c81d8821b026c0df410b9efa138c6fc41098a1620d2083c6771f1503c6437871c816f224c71788a281230f0c04d92be80b7174c07888a100b616cc01080b703da1064495891f118a016c29b8091020b1bec0524101820a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13767d68f0d058a38f21bec91d0c66178448e80e50be217ac2f18011040a00642fa801f09ba1c4c28b895d09ca4914187843b06f9137626e893d0a2f07c448e44dd923a251421184dd03d222d226ec91d09ca071c4758941092603941738ab712120e9426e44938a2e03942f585e30406080429081150926035c314866111d614045fe45218a4217840c94517822a03942f885eb0032080400f857306160c3434c907911f616342e080f70bde101c22588eb0a2e04ac2f48e108a2f178c2f886830406080428b45738af24abc2ec45218be217ac2f185f50ae62572249c521092515e62f885eb0bc617d42bc895c8c6717c42f585e30bea07c44ae45178aae446a0ffc5171e023afc11f8d9682cf080410181ff0df2145c0b34631840608047918ee5047e36e2315c40324ee19dc40b41ff83fe2e5c754824d1dbd15e62bc891c8a4325043a0894489eb16844d9871c81cb227c072889f03de24f427a852086fb0df40774629878203ba2a9c85f009a154a313d11f2181188692592c30e6d187e2f68684841b1304106457b8b56133c2bd44e98cee13a2292c7010a4a1c1a30dc41917891826308860f0e45065e007800b032d018e03190ed0c11183653d860583c628421bbc3b706ed180e3cd8eee814f142c05344b1877a12c2115c0410455008621880208bff00048d245fd805a28a22fdc4b722910b3621582cc86ef10dc1bb42b39d3e0aca2fcc40518d917de21a82e28a5b14b42a741479722217c0a34215822a0852286c8750f8a17ca27acab701dd085647d82e709ea0b9c204840f0a1a03bc10a45ef840a081c389843507e1006e20a801a89eb17c42f184f48aeb0c6c55f40c58aea031446141158bde04540f288d28bd3082c4844115822a17a444f45f387320c6c68445ef8bc2124a2f4c5e103de124a2b9c5731239178620980ee8bb3139448e45d7877a31ca2eac5f10bc6411c34045958e821dea2bcc74712810e1e2de83868aeb22d40fa88d28ae71d144a2410f8b76043a2b1cb250ac5145610182011d6a1454797436d9c3638a41b68e088acb1a440738fd48ac703bc6a688b50be217ac2f185f503d625722b0c2652111155e47d89410cee24b22aac0bf1bad091e75082471d9d14d675d8f2b0502379210ac21510a6233a249c5f10bd6178c2fa895c835317ac2f18660834f069c6c781a91aa9069e0d681a71cb9068e1dd8190833f067c0d181a71c9d067e6aa819f1ab103be07784930a4322d40f3889e89273e1c24944d388f6153a249c49303d224721e6c87710f61e9c3f78c53079a1122249c0ef11690e1e2f885eb0e760e1c39b4193923a064c4a040ef8a42174c26980f901de006401185b5255e173c49985870b1614d42aa83c509263ee22aac1ed123914d62f585e3002200642fa809f233613043f886d30e0e1bf41de86f28a670f1420580368a430394269450d8be2178c20a84f58d02295a072c1e111a5030607280c089a723ac44f84d309ea0f1448e44f58bd6178c101820109ea026c33080890a0304ac2e944f58bd6178c101820117fa035c33044d381de25042698909074a23aa269c4d303c6108444f84f509bb0fe422487ed10e2234c92284dc89eb23ac46982f5248a23ea269c1e309a513c62d8925289bb23ec93b892c89a7064c95788d2890b1b64242438788761a620c9c743128903be2d9801f0326106492d838724a6045440188c51a9a03bc44e81ed1229045693c85f10bc60452077c4190b6624cc1018019003e03bc4018cb9118a0b7c6a684d303da227a269c897122e248c48884c311fd0e1e0c9925b0046339a0c9c3870326077c45a4193804600441c3817109a624242d98019114a23240a68933119a064c0c08e4e89a717c42f1888b0b6e105c34243878b660e1c92984d3077a4adc27284f1086e1372278c9230be217ac00c801f11fe1a7c07b869101ce38c2272c1e311a5134e26985b3126624e2269c5b31266494c27283c50bd6008c00c819b206a174c27884d30a3613ce241814489e33a340c2890b03c62302276ce731d8d0e1e1cb838709b913962f580110032008c2fa819b0de606ec654817889bb17ac2f182030022008c10085d31196134c28d834302f206fc09586610112237c0f188b8870f0e5c2d985eb0022006401183d3111640b40bc8eff0ba606ec0df819b070e1c1426090e689a7134c0f181ed1121134e46181e1112d130e2d281028963063c88e44af8b4a129626791dc89270704218840b1ff9121618d8cd488eb2acc4ba44618b8a47dc4f7434d85c20d3416d40d5802a002c06a445f828e415c5c843438b621b1439183e31c5648da14bc70b0b4e1f8a0a7c4e70af214fa016c14f166600b40f88b20839f1b8434a9068829f00b4590814f03da26420a7c14f005a117c590414f829e073c59685b5005a2c842e985cf255e141c2de8b3716522cc438687430b4a133c2948b351062405493c880d016614d20e7c02d1642075420c92af166a1d0c59b414fa48a2a942da814f165a075494f8163083202cc5948b350b5649dc33b84cf10ee203427584ed0a0e119c8d9414f829e4abc59b414f8b6a15840e78b35146e2ca42d281410a52053c40f92d10a6d073e2da9245154a2adc578871d10ee20340e78b3110de169c0a78b28839f16f4230414f8e1a046e2949262805b00b4205811b13ba) (ReplayFast.packedGroup 6 0x1bf237fc0ff0e3e1bb61ff8a268dbb176c8c246db8bce1982352d06d15bd18ce71d82ae89a71b2426944ef8b42167c4f840fb8d4a03ea17bc3451ae90196219840909de0194319900b201230a417b4633886609a460f84ef002e18ca262c4cb098a01fc23f46d78c721bfa366c57f0d3a35242b546c1a50e33b235fc6bf0e8a1d1c5c546bf96b61d045ac46bd8a56460235ccb1f163a11a458d46b7a1be0372159c4770c3a0aca35ac5a30b3a28b2358c56f0ad606348a346ada3ce0aba354c045009e06e2136c26d05611a8e82b861317f91a8632f847e864b0c942f382368d3f3ba482184b08d371a6c463469d8afe46f234dd24d14b50a7614e839486a31bf41a887048d2f0be4058468f8cba197c03146378dba18da341c71d16951a068219209201919fe0658667831a199a33ecb45167e1c7457b46798dee14da33ac3bf18ae1b1c3b28d4d05424262335c1e512b5034e0f281ef01a6256a2f7c39b063608941b74243a4964b0c12140d381a6186c32b80d381a617bc31846698a2641ea333c189004d034e06986638cae186a069c0d30c6207bc2fb926706d9034e0f780d30c3707ac4a840d38c62034c30d86628ccb142c4d245038856039c28146638c621d5c0f789a703de260431881ef0bee499c4d689890cb301e44d746578b8a42e232ac02701524b1a329c997133a142c27a463183e2187e0f7899a8c37058418f92730196009c0c684728a2b1b8c28a857086db26bc3a089ac855327fc152c74113f9008e0118ea881db03b42ea862901b7353446280da84630d2490b861b0bbe187a076c5d50c5230346858ce70b76216c83986290baa103440781950b76216c9588c0d055228dc685865319ce14dc4d4832f054a03b405286fb0dee2f24318823117b2297453780e106d902b60568ce88ca7005c0058176891319742444651882e222a325c8f7032119160c890688c6b18d45a841a991ee0b5c42b81a90dc241a2320c6db035118de33f867d00c518d63a28b828c67402c192463195ca0bc454645f58fa2220a2eac5d51701178638083330e0d17562ea81e11351175631485e1086617549598a408bc317d42ea86291352178452083c513522adc205922501ea03cc07182531c622cc4586839b1519178621a92af143e28e491984090bc118a64d481ed16a117d65bf81ef135117c620a8ddc8bdf0f1483a45eb8f061c7214ec26118850a5614a829d07e1034e0af80d312ad17a609f80268bc71d0c5c145e18f5228622eac5d513f117662d386b319d917560f389a88b3347d43a88fe48af31d1c5a845738e822e0a2b1c4352529157e3a08b80804319cc9364013802643140104557a4621b3a281c6910a16140a244c4890991154e10c91fd0aa5148630e847686470c2c6a6430586460c1228bc6e70e01145615f92790c8613de15f86670489139e082901489cb058418f9273020a063404781b8897349dc1758d2a8927061c0c5810488c703bc88c43d9883216ec1ec810f009e152c23f86190c350dd6112837485970994165445d891a123c2ed800b08f5116e359909288870a1c7634439903e14f21f0d1db09cd0ede2199232875f026c0dc421588720852123c5070ba5021e0438246872b3db46d982491e390e1e20c85bb19f10de62d9872a86ef04148bc80b086d305540824363883235da1adc67324f10d2e13780b0868b0d146c7823f1d6d0d1611e82491ac50c0e0268c7e86030c6c93842ff87ba3ffa17ed047006249e2008c6170cd2018a003c011000d02a600880a882f700440bd42d78022110a122c01108b90856008845a820b0044082420780220eba102c0110729080e0088378840300441bb41a980220da20c9c01106c50646008835a82db00441a2411580220c0a077c0110601039600882fe818b004417e409d80220d2a031c01105ad009e0138011822a0042011c2511af9007e1228d6a80331ab412282511c1500460728563123a004447582f504290046008801909ee15e437183868033064c27b4011832206a407783c3002222cc0f489168023008c2fa81a901de018c0c8835107860edc27b83e1013a13940b685310b6a07042f58019206a03942f885e300220814100801f0926006c23186890aae03942f585f5195639fc79d85990abe16fc3798fbc813b006447580e50be2178c10180110402248448581851ce239d4741823f0e36355c73f809d018a1754341419191d6039428a81910af2039410180190046064c1f7819b12be24320c8c0e51e4d018e27b857900c6006401180ef040e0f0c1db8190840f03bc27b88eb01ca080c103820101120d5c1ae83d30dea482c290406380c623ac100820301ca2f640448011003206a407783c3013a035c05041a98af213da031c8eb01ca080c1008e591d5e3bb473e823f047a361479381a90df6125c25f84b91e8a3ccc79c80630df23d1a27bc0e51e9113762168fda8927432444b81e911190df62da90d6858b4b540b3c1671e3208fc6d7416784b209046bc40e5858a03941be88eb061624142f885eb0d32124c31881670d2208a44a242c581ca0df418685e30be2045434188fb061624142f5869909260804095811f024a0b1426e851709ee3f2c1438ee48a2f39341438e1889bb0394092811f0926372c072837d0616039c48242c58406080476684dd050e37046fb82c51bb1)) (q (ReplayFast.packedGroup 6 0x2c3c0e886b302821434390441f8dca066443984dc87ef09a4184860309b90b1e26e9017082a1e6c0688b790ede2c3a089c24518821a1c0b58ac5170e0fdc2d58421083e2ccc54782f5073e49740f18a430c6e0f0c587851906360b1c35786b316f24a7c05990d50226149c3d5857a8c6f2b14547855b0c6e2c3c9398161024a06fa2adc4470e7512e63538f4c883f05ac122868718822b141de81e3151e290c3258637161d0ca613282eb083e16ac38583f70972340431581e310de21dc52187dd0f4e0ca4964855b161d1d7e0948ecc8e77111479546a788823dba349c08f004d192e18e8c468c6f0c9c10583a51d7615767039193037d156e0599272848b091428bd04709b913de28b8636879f0f0c04d8fe0835310ec0d4424582d62e241e7843b02ee091426e43cf879e13760f18a42879f2b1457382eb0b76405451b8feb09ba0bf493c8537016605045878b3309ee19cc35780e707322dfc1e7878518c509160e085bb146e3fac20c82fd0a6e09140aa86a71851055e0ab8165004d137617e9279060b43ec83541a9835215f494c873b0d26192a0bbcc170dca41ac1de85870afa1a54349830500c61b0c3f4872282d727ec0b584d109ba4b2c4f781770baa25444fe855b13fe1374205880f13ba061407185651ed6273c3c2832f101224044e3455ba55e13720bbc9ef1a1605dc26ed07712a105de42386732476103472280ed016605dc407832f0ba6141c4ff84dd139a15944ec454d8b4a14a425244dd8a52169438684a489af156c28244d182d63e1c4fd43c99742135c3f242d984ca0bac1e442cb8d22039c16541d784ca0bac26e41a5979649da0b5c9fb02d61ebc922885082d71ebc4f782d90e321a1c4fd875f13ce271c42889cf0b6a05ac929881682d716d4210867707f216ac385927710de21d443b8fd710fa1f1440684cf105e149c2ae85070a3613ac92b81450166119c23481d71fca27cc1e983d7082205040b589d524a615344ff86af034a17cc34689dd05ca08b411784d08abb449c86b89ff13f206942ae87308ebf1c6438587710ebe10b43cc89e7138e21443ce83f90cee099431584b910de21dc3ee83290f4e275484192c88ebf27fc957885085b327bc3af82d910a91ebe444895085b305dc16c475f93fa27ec426870d0f5e1c442d989e710a2273c0f181c1083228dc0a084131266496c29b82fd13aa339c4fc89f30d5e1b0c35d813d0a5209c43b484370ebe17cc2fe485593d207b44a947af909a27f43b88855138e104c21689e710a22754222869101ce405451b853724f20dfc05981410d5e19cc1e787ae8ee31dc44f34855938e214e13284dd8d221372428c9e703c626e2426c9ff10da27f202ed00f0a520172424c5b10aa1210e07282ae8f1b1e342bd426f87ae09bc4954837906e1232420d04d21b6295241bc3ed105520c64d889e302a22742415c64320860b7a412c61506bd208e3718024902f27fc3ccc9e70e8627f23c9c7931685150629487990a81205621a8bef0ff1200e20587488af315e45a94801880e203a2b9ca470e8229122afc55f0ae62e123ffc4350dca203c1dd8ca085130ba414447fb83061b647fa47bba04a3fd226ac86f09aa21d23ccc7bb10491d963cc876486770cec5bd47f9881610d40e0871324f228dc80a880b115a0bf487d80ab04520fc41bd86aa8fef103440747d180aa1d160f589ee854b27fc3a289e680ab07ac0f8805513ce0a94219832f0fa2202c0bb86068fa30b8c154405583e207ac4f381ef03d62544152843300aa0c2c866405583e207ac4f381ef03d62544152843303d60c2c02a802f07821f444e389fd08c220d20bbc4190b76405496f8a37111605da3facacd0e8a2aba3f9c99b0e8a26ba3f8c437214905ae0b5815b0fb303a407580268faf11a492b47d1861609a400d42a58eda17dc15245578cee155a3d2c425044a0b2226ec0e709b90a960f589ef054a1b7e0f589ce854b07ac4ff81eb0eda015c2058503054a203c2dd8c0d0cc6277443989d501ce271c3d28691102a1b7a3e5c31b067a1eec3e347bf852202cc4ab47bd841618aa3ddc80d0d9d1ee6576874115d51ede33b8b8a8f6b0f7c00dc40b01a2006c75889568f4b10b43868e688f3f1024186894c8ddb1014376479d938e49dc4fe479987ba302211cc2390ad51dae5108691148d1446288876a8c5f070c67a457b8e1615ea00cc0190c5d1b7e2858e78890b10a424244578d7e115a182c6df0609158e2038562879b0fdc1e64485830612121f1c5b107c50eb612b83ac8f2b095c8d347938e8e2dca287c50b0a1e2ce23c7c50b16851e0e591927715451dc617589c68297052c57c476f87320c6c6a2476d83e21db225cc3f9097105de62d907302ed1db60f589e68ed7142c4cb44d18b7215342a7820301de088626890ba821f08840268049021d1d9e2eb8b988c9b1b9c32647638c1e31c23aac3e5027e0be2136d0fb04d91d3e13580b08e9b0114020854e84db09b434c474b80d201b459d4239847215b239fd043246a0e42395c1eb13a9021e0438eaf1dda090479f470f8e1e15ba392cb7b0e822df231bc7250c6e1c02394c7291b1a08fc77b472984aa27aa1caca930e822a421a2c74116e50bde1a282f704aa09247504345868a3be214ec395053a365c1268f008e3f3d7c11e8f0a8e1f47442b547098ad2) (ReplayFast.packedGroup 6 0x15430f872103d607940f789a9058e27e43cd8a40858f07940f5842b080e27e41df8637058e2b0c5c08a410e1605849398b6f01661e42363cfd704e90b1e95684350abd015630f87210d8e01541df81e50f321a4c2fb82c70ae61dba3ccc1ef03ca10ac02a83bf080e034c2fb895b15420584939836d016626bc4d689750e1a1e461328208858f0b1c02a4209a4ee100c33b82088d8f187c3e881ef03ca28ec1df8693134519ae0f7866a868b0d145ba4693863e058493980c7019a0414333808f036d0c6618680a4858f0efc36382c70c6d0a4604a8692800f001c0de420990de21dc3ee87a7063208241484239a06208e23c1d28b0f491dc60f887648c3f187c0f88b508c3f07c430f476f9476140c523461f8fa2187c272876583ca28c2390cacf05e71b7c3b782f30f3619d60f28a2085e70794510876f0e42158c33a87b90eca0f0c0b0810d028a2a6c1798ae08edf07bc4c0476595d619d639086750c6d1c86390870b0b4207c40f281ef143a25f43c892730f36139456b80b3152e2b5456c85290cee04242e384a489270c74208816124e60d2624983488b073fac2c1816103820efc2038431063a025c14a91888e4307c40f28add15422872378ca9f161249dc58a429d83fe391c14e469997aa29ea337c83d107e21f4438877b0f062c72315c1eb055117ce3a38b148bd31d1c4fe45dd85d6286a053c141021a029a2cac6d90ef620b47fa444b8012401c2ca44259d0e492c73b4423808e010409643a99cb60cc419a8eb325a63d2a1d3c7e920250cb61fd8141065a1efa1c0c6871d650dee18d842519e2459213ac42b1039044618d84250221096620589f6849b02540da85e884873044145423f9b1244ca0d0c1851866318a0aec187196501e60ae8d691dba09347534033951e0684019830d158900ce5878079074e068411f803305ce0fdc12c830918822b1c55d8ac9155a0ffc1214259861e08fc01982e700f20e9c5aa83f508461fb4438825907ee2e1a12cc71d16f207d480b8a42834308fc01982e703422c3c18583f705ce082c5c38b710c56099457341a187ee09dc620868700f206741d38f6f078e0684771820b16222c1c57d8b1321a6090e2d590ac8343381c72391931cde3f246db81a1049a3a5c1c08f20847f00cc1fb8457061a0c2c3438c4101ea32d411f85191dc108fe7239193245e3f1c6da824d1e3d08d6007800b033505760ae824104b235ea0aecf1b047e36c2019c721061a2a3c0199193023e04ac28c815c8433086411a8257047a3c6211acedb04963a9210ccf691d76090477e40338e420c3410c8e4700660fdc3438c410616446c31f823314661ffa114c7650452092c1308d7884533c641248dae82cf059c114825504ae36ba114cd9304b23da210cc03307ee1c841868c410d0e0c2c547851902ce086c10c8e070bb61774007800b0d3208d4114907925461d942be91670dca066c0db816b075217ca0b3cebb1db609846b3403387ee1c841868c410d0e14640198e471da105762fb8e1080670fdc390830d06161464547844b18821a1c0199193023e04ac70886f104860f142fb819513b6384473d82411d2900ce68a84350e26057401982c5043608642ed85dd001a1a6413a837b045100ce3898383006608a433790aa82bb34543898bb102ce4b5410d82190bbe1774006800f02b91c8639080788ecb3da46c9824d1df91cee70f8da08757013c23d43a787560e9c53c4739a246285c369472183d22d52098c00d0261154639e87390b0e15f437b855087570ea41d58afa8d4f1fec41688e089a32d5457382ef151d0fde1fb904709a2077c5214197832e433a34ac18b030e0392268c3f709a2191403c449989320512325c075037919161868d4c869330c40db429b86920a6a27bc3fb04ca13da190c82b2099056619081592491145e24286d903061eea1d3c3a714c90fde1fb85170c6e2d521fbc6451712145c5aa840d161e192c1e2922510162a3c28c8d0d16662b9c07a839b07ed192e28b8b551a162de45628b0f07f619145c489fb029a2a3c28c8e990fee2ccc18d83390f821eb44058ae70d221e92322c51716aa10d4465851716aa205452181df13f518de1e0840d18ae1b1c3b245f393a6077c512457b877a441a232c52b08c9108e224908708462ba2293c5e50d2a191228bc43f03d201e2087c4190b764a0408744f78d221f9a1adc5f304ca0bac3e387a706b60a3a1fbc6911d790e7e18482690c050ca61da864a80f32dc403c8b54822711047b840798226108c39684f708ae05ac03c83f7170e16ac1fc8c41158a078c5218a8f05ea49741cb839f074a2ccc3258b0e80f3044c39684f708ae05ac5c38ae70652137480b879b16f201e45874329970e31041948ac489ef13dc5aa450d81920394333808f037913de0b5851709ed089e3868529044e238227bc4dd151e2b1417a9015146e2a840598141161e139c599835b24d9139e51b815509ce023c80a8371877a0dc220fc31b07322afa1b8c49303790b1e20b84f68227044c5aa4245a53e058c24981ba822705ac12281130a1a2e241fb8b87058e1c6c20f8b3315ce2a3c26e82ef044a0e7c43984150f3603440e8857d161e050418d85f30f821f341b886d51c960b32163c41f16662e1c2d582c68a1b2e245c385ab083e2ccc26e83f9202e10543cd80d116f2))) (q (q (ReplayFast.packedGroup 6 0x1b3200ec01d06ed00260f28009029e00843ab8a1a801307940a780210eae284401080090aa600240a780210eae0a24513428b81523f74013428984163b62010c021051207bc4ba428980420a240a7816f08160f149508abd159a140c54d42898f7e008614480210a66053a144c0210cd502d605a8a49050a2d8205aced1016a3d02003c007037d0966359867704161b02053c2650f790086010814f078a029c144845b038e002412c85d70ece0a2c1fd829d0e160cb452f8a8b14e210ac13290bd0e390cb61058eb7073617f214eca9104163adc1cd802c85171a1c1468f631da23c4411e8a6685130084144857b09623ba404d90428513119c053828903ca2842144c1e5148a28f42fe86b30e3a40442fa40a7829e00840538a37202a0da4047818d04130f140de40a7814e053c20680091a1a3b640f28208814f00840a7840d00120f149508d0d1ece1d9c76c8f1703ca08f45034021829e0ee40b783c90772008405386870b3e053c004845b051219dc41a828b04b2368c545428ba4ee21dc3d3886f0cee1c2c1fd829d0a522e0c572842f04ca1f74196854509be4b345464289829e00841dc845b07920fec05386870b3e00245c58b8116f62bac38687ab0a5200b404b825915220b9c10582890cd217245b3809b06e23b442708dd48513099441e883f105e1e8c14584db05110f2600480a700420ee40a7845b0e420f24585445b88160f1495043c980120a342cf8b150de22c343858403106a21dc29483c90f4e4b3453343b98012029c01083db03ca28f40f2859f148a20d414e852914810a7693b886f0e16460c22d40218012053c14e9015016628dc0a085bb081a0ee42748d4d101e4ac41738021151913a60a780090ff240540598a37028216ec2068d4d101e4ac4173802d0ce649b40c28a8b0b2a2a4a1dcc7f9081a2c345858b17101e1eac0164021804200b214ec29d06730794520429d829e10341e2880f115a1eec0f28a3c814f0ce414e8b6f00122c245b5814f02de053c27483b916e60ae405384f489d300b43d58b74853b0ce40a7928916de2dac0a78a37202a0da404780090ff2102c1e292a105fa08cc14e8a890f5629b2243c6e520d61ffc1c6818b136d119e00483db83ca289a19cc1e5147508261058a10829f08241ed814f0cf207c43b88487067214542898163118e446423380b30a2213a228ac1f107b6053c00481ef0ca6260a289c1ef1331121e0f7899c87b71dc419c83af03e219e40a7800915fa2d2c5ac86b324ee21d443c87c5103619a40a2809b0af62c842fa8a7a8673053c34387710cf207c4004833902c64464868855715fa368c53d433983e22d440f88b4b03e219e40a7859f001214a457e8b5908b61c2c93b8835230621ba0a7c6310ee240540598a3702824b7c93a8009021e19e40f880c706d2023c34d857b0cce14540de8397090e0514289814f15f22d3c58f8a7507f60c6c386842f04163b3419c812907b61f0443e87dd0e661cc4132868d0daa2b5c56f82de8d371a6c3b88a37202a0da404781f106e22c8234dc771202a02cc93a80090cf207c434d8b5b02ee49e43398b51030a2b6c35ac6cf134209d234dcb510f562d2a2fac3fb041617d233cc1f11685116e22d9276829f167c2898469029e20fc2e4414f901220840a744878cf2121a1d7c163118e446402580c70d36199c1d745279fce0afa118c369146d05de2dd84190e4e1b0c35d8713038205dc21d852704e208c451b466f883a432a303c53119d109161de82448beb0e6c66445458d661c7484885448bbb06f42d1c13b02f1167618d839b248505660c3815882870e940a143379cca0cdc7d343a987523caa2b0c1630b7243542a786c92221155e33b8b588a171a444c044e5863615820a3c5dd1441002600485a30b3a167c0a381eb136a1df44f6414783e2051c004859b1fd628fc31b86b4892736fc51d444b8bea1dea179c87d02131dec0164009821200240f882f316861e3c41a42f3801208260f88aae821300243d781f116b100262b187af03e207ac10480091386278408489e880130bcc3be82090f5e07c43038557092613940048aa9167e2d3458f844b1691002617987af0412181c2ab84e5092649cc05981f10f221f1c004866f0f5617242858b1c801300245a047c795461eac555479196461eac5a94557a4e602cc0f881ef133a265c4b880098aae0022303c1f116ba2ac40848b4685e707c40f28a31041307bc19384070782082415492a10c3508263d7860707821df4203832702c2255c05987c724fa124c179805508560824386802d0f562dec560879116d508260598acd04ca2e2c385820916e91f1e1e08407006d181e203832707821f1c15492a10c0d1f1e0f28147147a0c9c335927d05e601540f287bb23de0b9c52388530f7f079450d47bb83ca17f40f287ab148d1ebe60686370ee11eae0c2859489270ed42494799809649323c6d11f0f1a08da1a9c23705bd0b4e1a982d28f1b19242b8476d83d60a92277c1eb0fa227e2250c4a11f2111866148200855301540f281eb055226e218cc3c1063218da154c76d181a07ac3318563055227bc3c684ef08c11e362b18c0d055220f441f887d10e21e343bd879d0f3e27723c6c56313fd118623085c88edf1e3413a461f83e2279a2efc5df0bb61bca2f4c5e913cd0b1e0c2802c80ab) (ReplayFast.packedGroup 6 0x2e641e2830d064e157417385c702ee09c452f4193a5be40540638125041105de17b812b0e3e3b320a7c327029e0e5408781110fa235341e2830d061615743b38111021e1f446a6830d0d0e0f140a7834504b20bdc3ab8095013604ac092847900b5043e00881eb13f20044088814f0abe171c54687f70632202c6a683c5061a0ce417e9015021e08cc09481250e51053e08885f7002207ec08885f7002205bc19c411183e2053c0888afd181a1d92088c1770eda1d940bb8b430222053c2dd853724f221cc96f9015146e1abc33987f50166031c0a0836907f6199c0478371037a2c841cb87ca82ef04440a787650b7621cc2934111829e00440888193161a30340bb4111802218d40a78193022207ee0f589f8822304440bbc1fb148104460bb85bb0a6e49e44398ae505fa1abc1828ac302222cc20c9c01116a1053e00885c508ae0a6c967819300aa053a0c9c1f1064e1dc4008829b0326171422b82e307a64b3c16383af05c60f4c15f92cf0dc621cc068869d03a206c439c83ca858f171422687930d0e0c3c4fb8336853715e43a38b80848710f414d414f8be62bf2008c01100ae090c191814e8487090c00880568487053c0088243058e48942068258858f090c0a78011058e096418c83da858f053c6a6830d05ce0f141218011064e09642068d0d0cea09c60f28a110bfa286c18d8225073609941fd820b18c109660f28572848707940a780111442284421a92ad144e35341e288cb05ce0c342288a4514360f541f9870b04ca167424385fc829f07c40088764829b08d42d1414b9062052c0a4c149029a28b2086ca151446082c50540ad99e21e1413a4073a1de123c00dc07302590046086801b0b7649e43398011208e216c8b381eb0166050405687f713ba053c39589c7137e4b044e740ad803649e429b86170022411c34285ed0b76459c42d88150e2207042ac85c524ea055429880ac802300443b6801b24b6043417e82428023006c086927515420bf4121853724f21aec0088a3702aa405438885590a62486c2e285c2848728dc0a09279202a02cc33985370d5e0c140f8852f1686090c16386b48487150456b411187ea405451b80b302820d6a00dc01b0c56006c0c9840b021a053c21a902f1eb61144173839704b21c2c121872b0b720ffc8b3814103d6271c4e789bf101e0994105811113b909660f589fc84870bec0a7872b0e8a0ffc0f589c7139e26fc4f982650cee082c35982428037043413886bf0f72102c9598757244a006c1e2834507ba0bec3928395188e09645c5802d162a2b2c38686d9030a0e6c1bd42598e8200b458b8acd06360e6c1fd825884e305bc138877d0f3602441e18d9103e21a1c3c985c516962abc2878b3d0aae11a428e8f7a84e31e4c08685c504e240ec343830f089a154c0f8833795fa2abc2ab820b1d660ba456d427183e21e4c57e8b4b0a52167c267827101a210540e8814116b21c2c3598832854b10ac2f742718b3e13a20d4c0e708950436152810d24f214dc30b841908761c4c0e08c0d039e06a435d82711fce41a483586ab146d05de1cf8aa102ed04360f8810c8423061c8b0410d900604340c9c1eb0bd104361cf82a51006073c21d878f042213840488afd09de2d2c0b1929f0aa604340948ecd0aa2064c19b44ef89de2bf2270c78f0d0e1e4c2ac85c50a3a123427044e5899e3fa440387d684230a94401878f073e073c21d85c509ca026c0488afd09de2d2c0ea824502c64a7c1eb810d0372154c2268c2720da047410844efa0421e4c274cb59099e1c2c3598fe9155e21bc45444e58f1e1a1c3c985590b8a147441b84e189c2120c59e44e19f1e155c55742b98ac24a7a152c8030d7e49e429b84190b761c440f58803038215642e282a503aa1aec17e8a370022055430340a789c2029c4018502814f0c040f5814f13aa138415c843509d207ac18080570816029c4e589f10e160ffc4078f5b205e26f44eb89c505ce09942ce40a789c20c0427482b900ae10d40f58f5b205e0b9c4fe80a7139d0ae618087d103d627e4270850308160ae41858289129a0f041cb81eb060213bc4ff42b9860207ac0a789d5060207ac4f7850303d60c0415c89ff09d207ac180870d085e27f41ff84ff0a2227744e384e50f3914464e081a5139113fe18081eb09d227f4270840b129a0b9c36f80a7937e029c4e342b98a0613a427081eb06021e7c80b80d112ae050427f8a01057227d227fc1eb09fd13a627084e9102a140e180805689df07ac395857513b913a6270830103d613a42778d0b13fe13fe4ee87ab13e513be18084ee89d31fdc270c1eb0602187a087d015021e1d7a26fc8710ef2101407f81cb0ce602cc8cf430183ca0c0226dc0fb0db61b4a269c58f0b02134c84f44b18d222b6a233c4cf09fd116e09682af012a087a225cb3f163e2d2426788d887931b8c35882be87730c6c1cd81a086ef2eb4096430180121914180401b861a1e6c1e2802f07be006a104c66704110c060048301018a411c068879b082a074481d814103e22bf45a58b5905722d441bb801d073629ea1bbc57b0bf90cb62408948860307c451842a98db2112a0d0c427034100762d3830080370c3400d4015802a007214ec66b21150a561fa866e8003000414a428988164a820a7c32705510156193805480cb0c1c03240218afa)) (q (ReplayFast.packedGroup 6 0xb5c1ec848882ef029c084c17703da0bec084417783da05da053c0a70d060bcc43741efa0ba2ff453940a79646029c53e4177883e264a02ac1eb0b6a0ef401585d30b0e01540b1903b253e153c0df8c492335050e3a181ed1359032e0f689ae80ab07ac01585890ba60ef40088437255e16d44ef80cb04de0b1c02a8317041a3f94915815f02aa0f5414580b101be05dc0f683170d0e11d4138855b028505de18b899b03de11645a18177155d07be5ac81ef052e1b541c7817d05350a5e5ac829703dd08361de8437189242cc62582db2016402407d86d3041a1c041c481bc858f004421b8fe7062e0e1a0a1c143058e0bee44088710e3a269a163c9a70bd637120a1c977028625a214bcb590e620a5c440429b96b23dac3c2829790e219f438e92771551096e21b80b105b60b84336825a819702743bf85f10196005c145422d886e08b488a8be284e3267c4bc814312d507ee0e0826f1892249c1f89217064a402c17f41ef956229645a341eb80224ad405541d398c632241b740db80122b12055c1eb01a500461218ab700222b3c1218ab7002202ac20592330862036c0b7c56515e102ae06d8243156e00440b780ab03a607b42b28aee815705bc0558243002207b455b8a9d0f522bda0e9c3bd02de090c2da8ab70022105404e877f0be240ec0658fcf002e062c1458751037a2ee407081ed15f22bdc0f78af482df090c55b80111311036e12192af156e004458b40ab84864abc55b80110156102c919843101b62c642b28af2815707ec12192af0b6a2adc00881d3082a1dfc14d8fcf052e10542da81c10e22215c93c80ab02dd074e13881fb05da0c4c0f681d285370ef42da8ab7013a062c0de806b07221ba416b829783da2bfa138c1fb04864abc55b801103da2c020fdc243255e2adc008898b131a49d480a870d130e49e42e980b30a5219cc0fd898484b300245c341dd8b060ca20c9c009161d015e0048a8e8023064c008805703d640ec21f831305da058c7f281ed0e321564193868708ea41cc5288c491c4a076c73f819b077a06fc01f83a88327015c0f680570022064c12c81dd130109663a189ae83bb064c4d386590021064e00492af1355053e1ff870b06360f4463141038b4e1acc4108871052e150c26c85d880af015c0a782430022040c2058757255e2bb45718529244a038c0168fd5030a1b6463187850f0e0a5c3ac84f90acd040e56d8057829e090c008870b01c210ac02b840b255e0f149128103005a0c6c631878519e2159456641038816489413e81550282391495787570856038413b80cb13be125c05481bd02fa07743c2802d020615945be4103863621c441087c307fe14a435985a7052e17642a1833d068213641cd84c680af053c070824300221c64957810305da0c4c0c9929f155e1a1c02b8b4283270bb45578b4b04ca1acc46d8b42820740ec5ad8b4b1686169c081414f9302090c00883ff1336102c95783c5244a053c4d7850b032609943f38990829f102c912827d02aa4abc72287570196269c4ef8529015206f40be82590ede053a12cc76f1349090e10482158012385a104c009135507be2348e34802300440f681ef135907ee28384ae83e3002457341ef802207bc20c922b016649d40f681f10e1a49e433985d30a0e269c2a689a283e328dc20c922b0e2210fc0e081f10a6e49e4957824283e3106410a89ae83df00440f5c00903da26aa0c9c56512dd00460c980db15d607ac008819301b61d5c20580e1244a2dec3488fd509862caa0f5c19301b626b20ecc00916f1074e39680f301ea12c471380e30e5a03d44be850b2519064e00880d316b2405493a8a3702aa49e40558d050ce614dc05992df08321c4439683270382064c01586bb13be113c0b780f301c60ef414580cb05da12c471341938e1a26644cb85290b4a174c28384a482df485c8634011802205bc06d801082df05bc5c5410f80122e22008c0090022034c4368b5a81a700245aa40578aae2944712401196ae4abc5ae400983e2004402b8008802300440044057838e015a008c0110602071c3354009801209c2053c39b0ae900260048011060219aa004c1ef021e07ec0c980110602268c0088009014e0c04332903b0e32034c2ea85a1134e14a43d5820903b1043e0c98011001240ec0f581fb06021c6406985d50b42172441e887d021e074c12c41eb80220c040f589a684131c2c38e86b309a907ee0f780110602266a0c9c1ef0326256c0088502832707ec0c989ac83f708240fd82718326198a12cc011021108260c9899a83f700449338008821f004418089af014f0044053810f0c6107ae00884f483cb28f408d8a3a821f0044053810f00220cbc0048662821f064c087866283b300b40e9c5831311043e91c810e83270044053410f886a0044087840b08a6029c188410f8022002402b401183de064c08780110fe5064e0f581930cae00444a8419383de064c2068011078a07946a6845112b6231495c4193821e00440f7836c82ef02f40ec414f8aca263a087c1ef03e2043a088d027147602e455e410f821e00444cd410f821e04440b7865682230044335410f8022171414e816f0c3501568688e0703a5004608787d1029e043c08880111a9a0f14186830b00aa1d9c533855d0b8e05da0a7c10f0fa20444087814f1a9a064c405840d244a) (ReplayFast.packedGroup 6 0xdfe0ef895a86f707a44cd4373841216f40ef802b12b50d8e04e820906c60dcc55b908c86e70d8c4cd81e912a10d8e10484070782158c4008451135e2644219837312a2077c4ad85b50efa24cc1b189a686e7082420383c106e6114421989810ac626bc40085d3037a0dec2de89330afe1a742b686e7096e12421bdc37f13210dce2038373255a48948118433132226bc4c0837b06ff15944d4437b84120dcc956843307be0f746a683c1080e24cc2c0837b037e304c1ab804311e2317c333437b84120dcc9568433031a104c4d68ab712b616bc202898102fa05040ab837b03961b1c3bb437b841224cc2c092ad08660f7c0598c5e86e708244a881df1002256c965819485733a7c35641198232286c15c81e3155d0ae606d811914363e1c0f08974823304644e380db158600447c38aaf0b6a494c56685d30b9e146c2c38abd05722ad45608599090611a47b98f89091a1d0c17e8aca8233036c0f381e912ea3e1c55740078232001a11bcba90c9608da1b7c14100390c2e10a830b03e10db62198407063a11841ac428f88021d74147430b861608221b4c011259617521b1c50b0d4e26a21b0c93313510d6e54d867715c10d4e56687b716e90d262498a1a868b11d4423820886831fc411a8392867b389c0ed8e8086730c7493981610f3610441a442ef887609a4068841505de252a19bc20d078d014e0678052865b07ac194c1e301a50c9636e90e6849b06cc12642138982084a191c4bf008a11f20c9cae30aca17f204ec09d144e078c57e819303c23e1c4c44009801232d218cc00909a100ce0048032862f00241fb416b801205aa189c0090a310c160048c4085f700245bf4227801227ea102c00916e107560048b3282df00245b2409d80122c3c2da809d12662c3204ec009161e02749578b16813b0c144ea801103aa139c18289d500220754122816f15fa0bec58a87430e1a2c2c2d38205013907560b78afd05f62a7c57881d508322c543a181a51611075636c81850e1a0c144ea81d516162c242d28529099e1f8c113878510522d8c7b5416f80122c3c18289d500224abc2058803162e48940b78ace860b002417d8a9f161e16d40f481e715fa2624957840b06562c5c21785d10e9216f45678b0d01ce1594348818115e209d42188789205e1ec4173837e85f70024587924500aa26240f389d4840b081458442419ec2090477c42f383d228c2177c26919ba3fea119c6ef165d060e443878b110a1d6c073869104ea0cb428240bd8c1e218205cc53f187a14f2031c7150e2e018a00cc86d00320fbc32e865f058608cc06b82c307de02e4177896707de03cc4c88225017a0c540c180e71c350bbe161898083070bbc4cd40bd80120fbc2bb846b0bee10d4204868d0df2060c2ea40b98d0e0c4423a89811322259c1128ef105d225d200cc3ef0cba197c161823301f207b405e841305ae48ec54282fb062e0bb406c821b0982038c0798e0d1b7a006405c810c817b0bcc05e81ed01f2197c1618adb0aee17dc34685d515c2038c68c8c6285e702f41f7865d0cbe0b0c11980e101f216fc07982f300560c060f08a1085e7002407c82f1044a386c18a831108d610d420486f9246638741d1816a830748cc0b5836103060e8c21240bd87de0bca05dc0b9140602f450640b9817202ec52642fb8b7e0b5c29b8fe70dea1cda179c1e10bf90b0e16182c685af16cc16b42c78876482a161c64125890a6e1e9919c852f14a4237428b8012350a138c5af09bd09be173853505060a146e8425b80121a1c31b841307ee0c5a116c2c30fbd074e0c28fd70f9a074a106c00901ca13720f5c009148503960f180e524a616c42e9851b02b221b40bbca41144e291451d8a35147a11a424186b31ee614847cb40e5801a05dc2d985d30b9e141c28d858701ca05640f181ea840b046c58541eb948e1c345208a3b146a28f42678469090614a42d28f7307c2139482b844282ef00340f18a471482289c5228743083e17f41de827714761a1c6df8f63074a28420acd229091e43bc64881b881e3049c63b40e58d8a38cc2db400d83c6290400685b30ba6141c28d8a47143628ec51a870d082e19448168a3d0ce61694272400d944e05dc5228a3b001a1d0c523400d8b56291c50d841f0bfa0ef4078815901ca003400580950409039618482690fb208b4072825b004d03c63858a3d03ca03c20bbca3b148a28845238743148e16ac38584cf1872220444288870fc61d6c3c582750d22039c26b414383c628f2084ca5b253e1e6446340cb8e76032c7d084a71efd032e2558d6c814f05540c481b8812717c420a8fcf03a219fc34e4055802203b49658242802300240088ab71c2e00240088ab71355004600892b500aa024a04ec86f0de1015602a81ed1311024e57e805580224ad40f585b500aa0044049826f052e07ac02a809304e2029c95780cb02860422049c0a703d6277c02a92af013a40ec049820d0196050c0bb80ca814f07ac2da80550022029c137828b052f075494f83d318920c5c691428b83d601540538271255e174c2838b5b0e1a266c5ac8b4b16862abc29485a70aae02f425242718022405493c8fe706c63124018831706a5029e0f589df00aa4abc0e3809d2076024c1068b5b0e1a029c22c85fd16962d0c18d86d908520e6c294818506e61f543b4420d8b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x133c51885ad16a22b6c5ad8247067d09ae2d89253077a094e5ad8565164108e60f98169250a00ca0fdc0e103e605a401981bd02fa058c184830d04ee07ec28385b124a6075c11c9285001908e65ad8adb0d22133c073899504e907ee0f981690ba600ca0f9c1f3047204a42e981fa847307cc07083090472146c0df81b921b204bc1de9128847307cc0fdc3cf006507ce11c81f3001e002c0fd80e1037e06e41de9285033508e62d881fa83e707cc0fdc03301c241220f9c5cf0b0e32ea0f2ca7f0db229a20e3c58122bd06b65a38ad51682159458e41838d3a435a070c501018a0c341964053832605ac0eb81ad156e014c400832b077e408c956801d083610cc0f08a210bfa291c0708565148216f4499857f047203cc07a84cf0d22060c718873506ce3882029c19302d606b455b8053017300740f6805983c228c2029c19302d606b455b850703ae146c0a2841303e60164522870b0b56014c52083c308be120c0f28a3d100a207c2348529038e12b405c817d00fa3582029c40f0a364a1418f89330566160413e8053078606fc0de850d031a199c17c852501621b2c1aa81230c6501660eb819302d606b428d8145082607cc0f185ad16b207ec94285bd12660acc5a5857f0b0211a412983c3063e09f402981bd0cce143413580b101d2048c11c805914f509f60478095024e048434b829084a70ed40c781bd0e7e15b20fdc70b0a36141c0eb8b510906094c2d882b3169607ec23481c7076a3dcc0be90ef0379094e5a8870b03ae133c22f92530b9e07ec5ad858b0b1a0cfc7f88ada840b3fa421c41f3832605ac0d68ab703e6075c1028dbf03c6155a102c687032605ac0d68ab703e6146c28381d7078608141048a3116b216bc20280bf099e1c2c7e984eb23ba1abc40887810396050429c835d1696415c91b42098ab612e2102c1ad0a36064c0b58ab703ae04ac1028fe1028a075c0a18d9108d23e2c2228f52840b146c2838a3116b202fc2678fd30d5e17820f9caaf03c6286a0d6c19302d6085400e8317035a0cb406992730f3604a418286871f7e0f0c2ad41ad83ae085400e80650b560c5c20388010e920efc95681d500ae07c405283dd044a0b9c1868129188e0c1406d868703d602fc1328ddb051e05046a3419383be07a40f3801d032607ac0698317100620040f885fd00ae08940bf83a30409064e0d6819303ce00740f481df065628c49658b50835b077c0d685d303d506b60ef81e9032606b440085fd02fe079c00e84070e9207cc17d8a8d15ca4abc922825315861e0c13a41f383be07a40c981ad100217f40bf81e7003a101c3a481f30b7616d402b81f107460894102c3c1014a0c343438305252507ce0eb885b10e602cc86b831700ca015c0f8830501b6100c1d192cd0f421e9c3d687cd10ee1e941ba92770bee1cbc08741ad9462034c1be8b508327079c00e81e903be07cc0c981ad00ca08142098b58840b019420388010e9217f410292af0b6a316c5c5856515d508162098a4483e71df40f58a31065616c420388010e92449c2fe8a210aca291a0c9c1d9169628f4957840710021d240c98b7c835b075c2d5870b0302079c00e81e9035a034c0e380d7167906b60c0855903ce00740ef819d1002065440085fd0e32075c1e080a5061a046434386771d0a0e8c0d680571422356c0928e4483af05745a181d716ea07cc203820516de0f044078451165210cc2b28ae0840b08142de815d04fa2d0a0f9c09d00a205ac0f9820903ce0072104c15d168601440b581d716ea077c51d840b040a0cac2e885bd16de49144018abd15c213dc4078b2883e701440b582050b6a077c51d41d782ba2d0c028816b040a4abc51d81f31f0e00720aec05103d205aa028c20502ba027455b8051040a057404e8ab7041228ea0aec297087e081421081ed00a200749228abd054a2dbc9578b750e1a0b345b98743083e075c5948ae1048a10dc1de8b6b0b4e1c744378fd710fa3fa4934873309f61b546e2815d1c920f54082922a859b08149578b7516de14dc80a82fd0ba61aec093851b06e22d7c2468b290de6120c36c8f98854b0a5c21f80512596081214bc20516860a5c2de827d9f0e00ac13e4297852e2d0a13ec27d00390a5e5b782051f0e0074008827d83c228ea104c20903c20072104cf87040907ee5908b51169606140e3c529099e44f414b415b891a1f24321802482072adc0b54065862e096200ec20900ca254400e81fb12b5007603289510412056c1b1801d135209f44d681c70b62268c4d381510a524a6c08189750f9e1024197922512ce26044c89163054909f600e89a900ca25440ad840d04fa0edc4c0427d82b6082491d89af00ca254495b85651321071e104806512a2056c2e987190b5e0f142839253135e00744d4806512a2056c1b183271346133c19f8981065e259c2ae8975041625d40e389a308ea03643438554803b08242de85cf02b6082403289511dfe26b41b185b1134e268c94d8975081205446a685f7065e203c17389af12ce26044c8839b044a0c6c00e85f90f821f34166872f0cf507ee2da801106c1056e846806500aa2542032c37b041201944d792af06fd01961bf872d06e626a41b18327041207042da827d1c8a102c407899106360e7428b8485198a269c3e9815b04ce1e2c2c58c630a16037c219806503f5) (ReplayFast.packedGroup 6 0x1b8c352409785f6025c0178317001201441e283c3039e034c019833f00ae0bbc83680db1dea0c4c17a8e70805f088c18b8009072e01440ea810f005e0bec04b82a9078a115a04bc051030a0752017c02f0ecd02461e28008805f00241e2810f062e115c03280d307f201440ea842900120e5c196839f01b6046c43d87ef08920bd402b4009805e025c0f880d1018a0b3c10a801d0122034c004843b00661c4c0f181eb0382058420892730d2606dc063807506810346048802f042a0074019812524e60cb2062c091005e085400e8057065a01e4019831724e60c14343911b074208a204bc091042a00740178079056e0c3a048c02f042a00740198563001100be6a6832f003a3534196802f013a0c5c6a680d30f361df493981d903ae0c1434380cd012205bc23c84691e6a11047a9402f9a9a034c02881d507320ca40f5802f018a036c797809700110316032805103aa034480b841503a20dbc0ec409780a207541cc831b00ca0fe4385841d05d6046c0f8886f08764b3c3ee82fb04c6074a017cd4d01a60ca40f58317005e0e7c06283170d0d00be0048d4d01a60ca40f581f100a207541cc831b064e019420e80e7005e0afc17d814f0342111c1608f2c805f07c4032831700a2075420e868d005e036c0689017082a09b439c86e10dad00be1fc870b05d6383a004c02f05f60024008829c8013043c01782fb00a20754004809703ba159418540978012019401782fb00a2075408784290e1a1dec440877910e2025c0f8927d051241d404e86ed03d6036c18d85af01fe3f8c3a9827f03960cd42ba400980ca0c5c087802f05f601440ea80d308ae037c0ae831708ae034c03c80f50012044c7a7415d862e115c087802f05f6034c0ae81e303d5057602881d500ca0e7c06fc0db034a0572017c05103aa043c214870d012e07c4017831700ca037c069845707f20cb4349839f013a00cc06d831b07323cbc08d886f10ea21f43ee87c524d231bc13c411b80ca49dc0ae40df821e025c0f8802f00a20754214927d061610cc14492a120ea07741eb811b10de3f5c43e87330d1a09ec16e80df1a663dac0be878c823701940f585af062e0c1437f402f812e07c400e81ed01a60c2c219802f0539025e07382b7012e0b9c08d81dd001206620eec3171a9a115a0ccc0970332036c17480568333025c08d82b7021e03d461c8881110e1e2c173810f1ed605f40cc811301a5066603282b307be06ec301814104e207aa08dc01d05e2015a04bc11b0332025c12c8243021e01440ea84290e1a029402b8079044a036c164826508061ecc3d8920f0f1622147b5836b0e69066608d82b7021e034c0cc821508ae007407a82d91e9e01e406d4199862e0a2a08dc2b70011025e18b824280a30144113827500a242e400e809700660c34052409780a2064c1134051861a014410a801d062e025c01980a501a6115c19686e520d6066443983a7018b0c14104405180a2025e04b829d03ba00441478628812f0c3419c88010659014604e824300ca00cc3858355048a07642d3871d10de025c062857b00a2046c17d4097812e034c18b830d060a1a1c1044355848600cc6a6832c85170a2c00e433f81a607ac10681df044d0c3618683bb04e90cbe0f680d285170154145430d877a089a147c161031e11ca11dc23b02d50936047824c81c33ae4070828f1b390c26825904c854b11ec23c861d07c508ee0ba81a682670a9404d80070265082e1058d1c804716cc18b401f80462f7411d801e84df09bc61b414b83ae293c33b8a908293052c0a48a2285e737bc7c984e31ee50b1673182c51ccd0b3623b8e9f07650b1624d8e5e856b1ff42e7402380463bca159c07920090a9604d851b02690a3e24f8da481c312ac250407981c201e4186816b04eb07a4069426b856a297a130c01918d2009212ac01922650386070830d0493491406141f389622d6a09cc57f2361038603c816a8187077c179407984d6035c18480e103e609ac0eb830d00f22d2c59e8469248a28c456d8a7b02721d9c2bd8b21044a0924061809c8493054472a87511e0504e618480e103e609ac0eb830d00f22d2c2d28b3d08d249145188adb14f62d4429480c3013a054429f881f0f9a04e40df81bd027605e402687511d86366412a8f50827310ac1cb83bd16420894672407984d649140f9814303c601e407081f304d6075c9228a351422030e1e1846905663d446cc824904c209547818f7f22ae3b0a03cc30905ce03840f9826b248a01e41068139018612040eb809d24be0a3c15290d7019616cc23c86a9031e09d2152c421013a0fd428382a5072e11243f5881303c628840738466854b06fc0de813b02f2013414bcbfd0c090a3e18482e701c207cc135924500f2094c09cc20d24be0a3c8388138851f027492f905d08f211dc74f86a90c3a063c8bd827583c6291451085fd1a6e28f203cc26b248a07cc0708309061a09d410685bd126615fc2d9828f031e063431382970ad60ccc92f905d23ce11dc74f861d142e0afc22c82c500f2078c38d8a44852f1e5c82685e70bb61b4c384428f837215bc2b68c91229509d613580530ba509ae18680330f360cb2129c79723a2005c00581bd03720f0c0bc42398c3a0de20fdcadb04a62d420f9c1f302d200cc0fd816306120c3411c820d15b609ac5a8424783ae)) (q (ReplayFast.packedGroup 6 0x26c0c18121024e04ac1488095011e01541498571012e09f40ca91470bb600c410e8197028e021c53d414783c6051a0cbceaf1bc20cf40f981e31436301414381db1cfd060e2de81390546060a062c581018906563ec834a80ab002402a817d836a16d47e783d51fca049c0638139049900ce1ef83d3006505e624b8470828b12a40a241718a1205120b6c4a30289058624e814482bb126c0a2400181ae00020add1f50571052600c815a81f303e402a41018236081a078c61306450376209800881ab033c28640c1885a0b2a033c5b51fca0104431405b8bca176c192800d0d09014e2f18b80808f184c1d5402183d22d4200cc009259e208c00c86e3250a24cc2e981510d3a01dc82886fd1dfe1ce200cc0090b821b8c1f7805306a2006402385cb02720f2401040478dc6014c1a88019008e147a029c6e30bee4b3c17183dd07a6017c1ef88230826016c03386fd0e0a1b2c02988611fa2011c1764067803218e433086cb1049017e18780790629016e17183df07a60f74967882308260fbc2e0805b06be0d5c36586fb10c218847e88f41010e052a02dc2e307a60f7441186e300a6304c12a870480a70d3c37e8019240d011e41186e31266054406b8ff30d39004e02d81d6800718544b24001800208ac00180130a961322009c13b092a01dc38283c50345000e38383c507760f0402f80668003006400986f5000600042e984bb06d21bd491b85d30006014c37c9041045604ec1818179008e366c060907501ea040400e40c1803a0bdc07840018cbe1be437a801900be0304375838502da02dc218813b02e2101c709835913760a8483a800101ea165c47a40c180be019c0ca86b70b62436425d86bc80bf4b2c94481948027017c1e283bb07821bec03392cb0025019e0ba81970b621192031c0bb1bf9017e06a8433250641d406c87010456006432e813b00c6174c46584b502a2017c6cd801d20ea1a1c2199283026e0302031c0d508664a0c009814901ba035483a84332506004c0a4817508261a1c03387010b7a47e40058d9b21be018c100836d136e164c2c285971075052686c84b507d5018e32e865f00c63334830838d0d1e05d42a483e705fe19b48b94013816e004a06ac65d0456006409d85d3014a12d407a831108120b5c40780f302a217540cd80d50292007206ac0470026004406a41518b7a0ad20a4d22b0203040409ec1e10ed5017e6a691f9086641d495988cb246603643438b050baa0f541eb82670406162433881ab05aa0e3402f80f1223604de0f0834881e31a1c0a580c080bf0d1488d8fbd12d61b644b0401382760654944801302e1013682b8d91171a151c368847b0e9a3f82006c3170292146c026800d1dfe43ba006c4171116017c026815111560c5c0a4886d082e146c0cf8121024e05840a28507248a008c03c827702fa16243a7902d0e4e057404781b504fa055c8fc8137027a03c400683df04d207cc153844f071606b40d484691eaa37b479b8e371e0a3dd476280351fdd057618b805f248a104c0ba4151862e008c499405f862e3bfc0cc83170292013443684170a36067c0908161028a141c922802300f209dc81687270b9e161c2c481a1033a09f40ae81b3030e069c1348299042e113c6a3800d03e606b40a886f51f8206a42348f551e6e38dc7828f751d8a093c730833100be44ba0d4c1a915ad0546162808914ea282c0a88a60834f01340a483170046105c8168079082603c20aec08f012a06ec3aa815c834b030c0b541a1862e05ac0b0824883330c5c0a4804d082e008c0cc419f808a04ca0ccd02d0b9e022c8be404d882e222c026414f8fb20b7a026c14f062e491420b817f009a104c2ee823a82ff06fc0d3816a829f0c5c92c8417111605fa026c079009a053c211417f80460c5c0a4851b082e0b34922817d0b7a051420986fb20ba123c914815901a32f84068417d862e008c2e7416f837203420b0cf87062d057603c812708aa0aaa0a9c00f002e02820a7c079019e416c09840cb819613340a241498ba60c5a099d09b047211ea08dc5b30011044e0ce814880df01bc0898dd3050637c2089c281050a3b22055c4cb0155043e82e8144821711a40a240ff8e1e1c12070c9df0011037e7c3800881b713c400440d386860022056c4771d3e02b2068c19f02d503162c485ce815b1b0c8bd40ab81c20512048c139001101962e6800880af16f400440518ba60022019d23f053500be28d8132801300240328242801300cc06d805103aa0024113817f084e015c017831b0e16085400e81df03d6200c05681f0806700241138057005e0c9c10a801d0066077c0f587b5205d015e069800903d2089a017c009044e064c04e400980120f14055802f00ca1c2c18b8009072e01440ea83c50786034c04e803300ae10741fc809108ae4b3c21d82fb066e0e7c06d831305ea034435980c503b1034618d87e10bea098c0e987c0818b00cc18b8553060a0e02048c009078a00bc048832c812f026c248810a8123002402b83c3013a0f14069805103aa0e7c06d82f502363fb414a402f80a207540f8802f00120f141e1803300ae0c641128eec805f00bc048876705f50246032809101a60fe4017831900a2492c955800902a6015c0f882230e160e5c0ea83c3013a00cc18d83b9045a0cf2017c02f0012014404b85c10466) (ReplayFast.packedGroup 6 0x21cc06b81d70d0e16640858106803327e480a8a3725be031c0aa829101ae49e417e8673091a439c0804003800607a400c80df16a200249658026809f3bfc0044047a50a0022016d0150d0d006600c819300050066001801903d206040da802d00f21a1a016c0090ab2174c28d8e91245213cc7c94027836e000a00cc009004e16dc06b8018804f00b401380090b66000c06f80790b52044c0ce81751ca6077c086402d83d2000a013c009252e405200cc00900f20d0c343400381be00240b580030032009c01680510a3604ac091805f0af6083402380750202410c0274101821e426c02d407581be017c00481b510da01d441380ad021d01d621b804f021e11ec0e88132809f1f248ac92292001011e005848f021e013c1de817e805b00242e9800901be146c091833300be10dc1f783bd20fa31ec172822f0cc218442f040278012037c2da802d24563f940a683d502be0ef402f8be30fb2009c0628014805b0dc4004811f024a04ac04a808f245605340e3802707ae02c200cc00302d60064047812b024a047c00480790272071c016829102ae0842016c3b5063a02c41a583df07ae30c40d78bf8803305ac00183b50012040c0de817f1fc2063c0c58019005a45044db815702ca01e4055825b0c7e08840808075032e070a016c17f00f2002428d922904b6037403a81c280330ed400481bd031e3f8406f80190a363644914810f0666064402f4019876a05fc0b28fe101be0064055805f086e4184262833280330ed40de818b02fe05940c78fe100f2006496c81cf08fd006603c819e8007000c004816b0032040c028851b0252048c0048fe502be48ac8e483d707e60f4c03c90150d0e4a7c3a881b1028205f42da839701be0b9c02f92af02b20ccc499903d038600b40da814b051a0d4c02380530db213b40c28119050e3732023c31b083a15d4023844882b300242da810f20860b944999158808f2b0c10587ec8033002406b8009008e3bfc0238003001205ac06f8019250a0564199825302a10566004928501be006403c868702b201d40e2415981be006403c868708f211dc00585db209a01d402dcfb11f2605b46d34047800605ac0e9805b001201440ac845d00f21a1c09580df07860cdc0da804703b2070c2a581d483b306e411a82a483ab13c437e83e30bbe0eaa023c6fb008e0f8c838415980f2014434380df02560f0c19b81b5038a40f40d4405b83a6002402d80ad868602b202dc00902d6000c0e98051025605642d9810f0df61824330805b0e4505661e1834302b1067e24783ed033d074e06b8008839f176c81a913b033d07166d38f81028a3ec20e1c7510353369c7c081611f2501d603c81c2800705ac03a80090ba604bc0048eff0b7a037c02f812b037a05fc0c68003046e0b4488f81a9059e189c2f385db07d218fc38185910b260b4c3694003801204ac0bf80791dfe1a1c0e28003039e070c88d41c5825601e434381c5039f037c306412fa596002203ac009252e04bc03a414d82aa3f92097c501001101d6004816b037a08d406f805f02fe04ec3ec812f0a36066c03a814d0bc2073c081816324564abc26d83d303a30f5c80482e4839f01e4004817f0bc22fac2a581bd0276066c03a8077029a037c02f81d10d960b0c0e781d503ba07640e986f5052d07763438353223611642798f9c83b31b640f186870692446c50441d580a607fc0f18a0e83a71a1c0e08fbc839f01e434380df039d074603c800902fe2fac2a581bd0276066c03a8077029a1a1c06f8c91041a13c40e7c1ef036a0ccc88d8fbd03ca29da0a6c00901ba174c06b812b02520d0c0de817f202a0532019c2ad022a00ca0e5c02d013a29ec546841f1525071611481c3836a07060f18348836f037c06141b581be01e40d9caaf0aae075a09ad1f5055a04d207fc57d0afe03fa0d6cd8502c23cca0d5cf3f1e66057479c41a9a0821e320d3ce351c72057471f40ed9bd205746f74011802203b20d1c3e300110686098847a809b146c004402f805e01320cfcd8b025d014e0298b508333101c1df8036832f1a8496c4191886e0aea0bbc3c5003102a634e893280b307140e180a880ab16f42e985cf096e2c0a00cc05500b200640f68a3080b3015400c81f900b1006600c801c827f38546f440e592aa07b4505409783c2078c4b14033808a11e4011c5b119750066004809b0066008c00680190df618248bd80310cc100660048019012e0ef4019800d027e008c2e785870ba60484093812b018a01541e180e50dfa1b0c35d8247069609341ea83dd07ca0d34816413f8bbe1bdc8bd80310d0a17b437940338012174c00483bd012e01541e1801901ca025404d81b5024e048401984d3027e0a441a58246827f16c4152852c806743bc090812702562d641238177006609a41bb40978786026c004886d09e204fc04b86f9004a0b1c11f413f8dee00941638738812f02540da809b00120a9492985810afe13c400c805121de0484093812b00aa0f0c072886d16b216fc0d986fd22261b8404b813f07aa0f741f2873d05b609b40bbc1d702ee0274557929b1695025e0908127052209f405891930d0e09cc31181908033006404d80090366060c0cb809b001206d42de808f0366414491a904305261a743178096832f00242de81b30ada15fc4994195881e0ac204bc1b30012))) (q (q (ReplayFast.packedGroup 6 0x41342ed8031043e086c024812d0536048c098400f8006003a011d04d0bb600c423b81c50046064c02780288047000c4214015802a00248268647015100560c68165192200240b2800302c605a40238837041a35340a481fa801f04d4065400b82862d2a004c009000e02b40874009802a001c0879057001205fc0de8751075644c47158fe10bb6016c005814b0d4642dc11b400b800e06f40bf813b00060abc03c80d50d2a0acc10682370d31002601780090006001c087815b008e0404007800b0d520ef40cd40098006001c087802f02b6065c092858720ae02ac33982af00f20474888804b019218748048023001201840d8807b07061bf2017c0031a9a001c343805b002a00a60e081b2802b001c08781c7253e058c888861d0345004e118901480130454011400780a2023c04d800500ae123c09285890afa161c0bb8095057a049c8848007001200a41a582910066069c0098a3116a2076c2798015035e04540858e88802b008c085813e8027004c106818720650026093809501360af400480148053001c0bb80052212023c04d8057091e04942be8003039e083401781ab088e1104094401383ae000c38285df08f632fc0d5802900620822003c1d702ee00148848127012a026c15e8057024a1624001916901be059c00986610c7e18ec16f800703f608240868029888e110440c8de68027184403f8700800f049c04a809b057a05dc8aa83910162061c148400582ee026c04a808f000600140ee8007057a049c828904309220c84050803101120abc9168a7b14be293c6e182eb1809001e002809b0006061409a80070026026c001803c800f05dc00380650236000c04d8005012a023c890904309220c8401485db0bca032490f8689010e052c91681d702e238f201ec031108100a62478667030500160bb8003014a025404d802903b205b4093929f057a05dc00180051e72077c7938e23041a021406f803c810b06ac79f808b20ae0abc75780b504ae292a002c095013600a40ec816d024e4a7c0ba80850882028c5a884f30009021609381770136000c042808b20ae00bc13782af041a2aba051c44114f62d4412e81128053026c0bb82ad010a077401440859eb23d440ae8f6102ce3d8c04281d68053026c1568003005206ac22080a3029a3dfa051c09b055a000c01481e5035500a604d82ad02da025415e8003000a037c01480a303cb1104085416d82ee026c0018185026a0794052816c83cb3d647af84991ea105b6001813503ca11040b68f7902172d2c08581d683cb3ce479e84991e65077e04d845e83b3076429581af004507760018d4c829b097453d4009829a0022050c0a1001100ce0198008815b02b4004405580aa00220ecd12b001102a605480088107020c0044023804600220ead175001100be017800880030004004406780ce00220c1c183001107464248008818b0314004415182a200220a4c1490011040e0818008839f091c00441cb858e00220e3c599001100ae0158008804b009400441c3a2f600220dcc46b001106de1f58008836b48ac00441ad9c8a00220cfc9330011065e133800883270cac0044191a48a00220c5cfe5001106163458008830348ec004417d8aee00220bac5b1001104962df8008820f173c00440218b6a0022002c127012a026c001916902ce00147a08ddf020e3cc2002c09b02ce000c0bb80a5024e025415e8441000a117c63f82af00de2aba002c09b02ce000c0bb80a5012a45a45a58005236a01bc5538a4b0216093c76040058012026c0b38021000605dc052809522d2023c0028763055e0a6c22d866104c217fc03081250c7607cc7ba8f091f3e0d9c35c416d82e2075a0b3c03121cd05960dd8177037104ce79981451b0900c6018800d0db903be86c800881af18f482190db05bd03364368008804f00249228aaf03ae146c0018027024203ac08e80e91fca405491580ef0aae1a1c1e983d70b320c240d440278012491455781d70a36000c01381271fca405491580410aae1a1c1e983d705c2035c2cc847b09e24022013c009248a2abc0eb851b000604b406680270b32477c8a2847b015a13c4804855705be410c02d40278012000c09680b3248a2abc2da81d7099e146c28392530032410c190883710560b7c03b8eff208a155c0134019801216d49298b5b0e1a491455781d700322d2c92d85570265006600485b50b4a042c1f085291266006204bc09701c9043e264810e82b3190c00dd04d000601b400d4155a0b22e920a7c1e702d504e60d78c5c802b005414840fb81f6084c32e8237223503ee07d821902ce176c5d441338d0e06a2060c4cf05d20302095c529040904a67b68f5702ba3d72092c40f05620a6c6c382f8824709a434082da823f000c0a7411389e63e42086c0031e4e11147a4410789c6075a010c6390041035e06b84c101bf18e400480218cc241f403f802081af17ec02680c6814312442ed90ef00da010c90f821f01420c7c062827c818f3e047d8815d1f2501e61e98d5280eb05847cd405f9f0a3e5c0b08daa80a706b479c40279c82076c7484021804a0b1c50b401980323e1c0104019a55e16d4439810313f22b0c04e80191702009c122929f0eae2cc40eb80b316a2014c1cc867724ee0f3417a81ca804f27e400c8b8116ee16d44398ac3255e000c6a680530b6a) (ReplayFast.packedGroup 6 0x64c0058015005a030a00bc00b009a006a007c00f0c92013482180310bb6004c004801508ee0eac23d81b7008a00fa00ac04d001205ac0c9800b0032031a007c003002a003c0908b6c801f004c00a82b7001e05ac01885db00160134001812d03420082007c0310bb6064c005804d00060674004800700e6122c096800f020604c407b847b015e07140208195028e007c06681b2802b004c0c9800b009a000c00a819d001201cc245800f0206148c0058003000e04b4026800900e6122c00780e902ae412200ac0310bb6004c0c9800b009a05ac00b8121002a03ac074802108ee118c06140218326002c02681c50033030c80a803c802b048401885db0326002c0268adb003207140fa8a210322405400a4019809a068200bc0310026075c00182df14be0064572864d00060b7c0098a5f009a000c0439057002d0066005804d000613cc043905705e6005e0508d6f0081004e00980310c7e18ec31e81d7001601340018017024220e416f8b6d05e613cc0a88ae4802f064c0098017006218ec31e85db03ae002c0268003003211dc1d5817502fe041c2c3803a803305440d480430072014c2238b5b16a213cc3978df309c63dda00bc63b0049004e026801303ee0092009c0130006002c02686610ec6007c30a8613002e04b430580710031007e0c981d70a0e2d6c56d8aaf018229ea00cc03900a609ac223801e802f013433086110006002c3b186150c26448402681670326002c001800702d6054c00b8761016a046200bc0670185004e0098003009a035c00586610c261d8c308801700060b7c005812d175210dc17083d7036a064c00381a4802f01340b381c30326002c001812101d603a4029805f035207040a5846305ea0cec56586b3007a040c04e40138006013406b819300162d6c013870d1462004c090801702ce19843098763036606a200bc19303ae0134006804f01ba034c5578b51013a01745a54013832601340138a310006035c16f9157032601340eb800b0006059c33082af0c222abc0e180bf00de155c70284fd1b8d002e0268507000602cc08e81270096002c0928057002640f40298043088e064c0eb8b5b16a213cc2678019039e005c01c82df0e5e455c1998a7b1d9609446cf401780160134092907d0027002c02b81250096049c08e804d000601040878055088e456441b819315b607cc01a400b820e05d4010804b024e0134009800b002e010a005c193020e004c0ba8021024e013400580178f2e474412980d08017005c00981750042046c2cd804b024e013400180530352111c5ac81d70216002c385871b099e017c09586fb0dea03fc5a840178026046c0268324802705d4010811b0096049c026810f00aa004c0188687091a4134067801700ee05bc0b98c910786035202acdad1f6e05147c44013809a012c09381c5000601040ba80210236166c22381d70326042c0d98b591696033c064870b0e36030c267812b02d62d44333801280733e5401c8f82807b00f40c880c2802706f41e18013001d012e8ef804d23ea0154024816b222205d48a2804b0c3a049c080819301861c8c0c8803c80ab47d4023845c8093013400440439f1201d46d6404182663cfa01fc0b702dd00b60c8802c807b07a40d9403b8df6074201cc1611b5100d60738e42800b015c00280e0806704dc23a402b81c60072014c02b00520142017c311053e1d3a015c05700d201b4041857f020d00a60bb8057000a00ac04c803f0086010434f80291cba3adc0c5802f1eb2447c3278de3048207244aa80fd1ff238b2017cf6122423d62014c177005601040dd803f0316026434f804300ae00140ce8029223e15a4890802f006600d401c8f0f047a28241b38fb4807307246fd403584ae1e5421f81e301c900ce01a82571cd639541b38032806b39b472b8367047a00ce4b081e1141100be0c58dd51ca63a840e48ecf1dae092c1b38a088053010c76380411cc60cc404c803f0d3e00a412f8033005e07246f74033847a3c1a017c177008200fc0c5804300ae00140728a07080e0d5c1ee92328053010401f818b0132010c0148057000a3e44076819d1cc63b1c0e4825701ca10fc3ca402b80ae001404f84b7098200bc7c880291ee606740bb81af1eb2015c002809f0c02398c01d802b1e0e18b4125803308da3b1c5d2884b109e40ac3ed81790a763e5c8df8327076211147cd40338c020552015c1af00ae001404f818f02ee3d64731860100b241045d4891b0c4a176c0158ec704ae055401c402b82ee00a47ac8ceb0056015c002921f043e024c83a840f012e097402787031e720d1c827402f80ae001402a809e8057015c002817501de14ac3a5874d03aa04e404f402980ae001401480ef0e96466a014d1f100ae00140158ec700ae001401581771eb203c402b8005005601140ce8f91005e398c0d780831d1a024425e919b23ea21140358def1f2e00a4783402f80ae001401580f11f22095c0228177028200e4531905303f900ae022806d0966027a014c03506ca0eb2011c057000a0072009c057031a05940158c90801f002402b80052086000c0119147001e41340c88013014e04240188105038e06b40c581c50366057c0a5811f1d4600561ad8aea801f1a7c00a8047001d008e0048057000a000c014400f8312002403b80070006003c0118029a086)) (q (ReplayFast.packedGroup 4 0x2c008800f81e603d409e802b1c8500360058d4d000a0004003801102ee05f40dc818120464a9432d85fb039a102428f800701b21a1c25e831123260adc01982190176380c6f88deb1bb6083c45e400b8002001c00e4009806637f2002c00500060382002c00503a60f140044005809e00040038029090205dc02380511a9a04bc774800500161a1c0cc9193001a00cc07d400d81b21a1c0a580630039002e0008005013205dc0148481033e15fc04181890caa011c0d7818d00a2353477487050dce2ea4062812f000e01f4204907505f248cc079802301620f7401780b306ae0c0407982e70a0e00ac08b8d710ee61de404e908f07360ff42fe4005800a00061e281bd037e000c02880010a3d00266a680510a3e084c0df80010379000e0288009001e01340018045055a11ec06d90088007004c0078015001a013402d800b000604b40049057055e02b40a587751afd002600b80090027004c0074017802a003a006c00f009a000c01890fb208a10ec0e5800d224a1a1c046811b02f60f5c004920901010036026800f006243ec822843b0006003405e88610c3200248218122802b002c02681588027013406f400f802a004c0078017009205ac02690570326002c00180c3032200b405a81e9155d0056007801700260026026800902d6) (q (ReplayFast.packedGroup 1 0x140008007002205dc0068009081a1144219800e8013002c0028001000e00440098409022203643438008802700340008177000e353401b8307000a) (ReplayFast.packedGroup 0 0x140018001000e03e405c40018002001e0a7800580060072000c0510016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30626 : (runProg 6 (evenMask 217) (s30626,get4 s30626 0) p30626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h79 h80 h84 h102 h103 h108 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s30626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5056,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z6120,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z1107,(R (R Z5373 u84 84) u102 102),Z1107,Z1107⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R (R Z2781 u102 102) u120 120),Z7339,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),Z4382,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1225 u56 56),Z5607,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6602 u44 44) u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7587 u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4822 u56 56) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5858 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6819,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R (R Z7749 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R Z5111 u56 56) u120 120),Z934,Z934⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6156,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2558 113),Z7103,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4036 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1134,Z5441,Z1134,Z1134⟩,⟨Z1825,Z6462,Z1825,Z1825⟩,⟨Z2893,(R (R Z7494 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z386,Z4546,Z386,Z386⟩,⟨(R u93 Z1292 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z6648 u44 44) u108 108),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z3183,(R Z7626 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z567,(R (R Z4864 u56 56) u120 120),Z567,Z567⟩,⟨Z1419,Z5986,Z1419,Z1419⟩,⟨(R u45 Z2332 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3527,(R (R Z7797 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5179 u56 56) u120 120),Z993,Z993⟩,⟨(R u16 Z1623 16),Z6218,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2612 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z4142,Z268,Z268⟩,⟨Z1161,(R (R Z5490 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1863,Z6512,Z1863,Z1863⟩,⟨Z2979,Z7522,Z2979,Z2979⟩⟩,⟨⟨Z459,(R (R Z4714 u56 56) u120 120),Z459,Z459⟩,⟨Z1332,(R Z5719 u102 102),Z1332,Z1332⟩,⟨(R Z2159 u44 44),Z6727,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3267,(R (R Z7668 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4952,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1452 124),Z6030,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2420 109),Z6893,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3563,(R (R Z7828 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1009,(R Z5341 u84 84),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6359,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7253,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4272 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1198,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1198,Z1198⟩,⟨Z1940,Z6560,Z1940,Z1940⟩,⟨(R u124 Z3030 124),Z7557,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z497,(R Z4787 u84 84),Z497,Z497⟩,⟨Z1359,(R (R Z5770 u56 56) u120 120),Z1359,Z1359⟩,⟨(R (R Z2210 u44 44) u47 47),Z6795,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3351,(R (R Z7712 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z5003 u102 102),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1491 93),Z6070,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z5076 u84 84),Z883,Z883⟩,⟨(R u93 Z1528 93),Z6130,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z7056,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z165,Z3886,Z165,Z165⟩,⟨Z1116,(R (R Z5389 u84 84) u102 102),Z1116,Z1116⟩,⟨Z1801,Z6426,Z1801,Z1801⟩,⟨(R Z2785 u102 102),Z7353,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z363,(R (R Z4454 u56 56) u120 120),Z363,Z363⟩,⟨Z1230,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1230,Z1230⟩,⟨(R u39 Z2031 39),Z6610,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z542,(R (R Z4834 u56 56) u120 120),Z542,Z542⟩,⟨Z1406,(R (R Z5865 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6828 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R (R (R Z7753 u44 44) u108 108) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z959,(R (R Z5134 u56 56) u120 120),Z959,Z959⟩,⟨(R u29 Z1566 29),Z6182,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),Z7116,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4058 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5457,Z1140,Z1140⟩,⟨Z1834,Z6474,Z1834,Z1834⟩,⟨(R u113 Z2933 113),(R Z7500 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z395,(R (R Z4576 u56 56) u120 120),Z395,Z395⟩,⟨Z1309,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3208 u128 128),Z7637,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4890 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1427,Z5994,Z1427,Z1427⟩,⟨(R u45 Z2336 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3533,(R (R Z7801 u44 44) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R Z5313 u84 84),Z997,Z997⟩,⟨Z1628,Z6254,Z1628,Z1628⟩,⟨(R u113 Z2616 113),(R Z7162 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z4162,Z276,Z276⟩,⟨Z1170,Z5502,Z1170,Z1170⟩,⟨(R Z1868 u108 108),Z6534,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2986 124),Z7534,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z471,Z4733,Z471,Z471⟩,⟨Z1343,Z5732,Z1343,Z1343⟩,⟨Z2172,Z6737,Z2172,Z2172⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R (R Z7672 u44 44) u108 108) u128 128),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4967,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1470 29),Z6038,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2456 u44 44) u47 47),Z6897,(R (R Z2456 u44 44) u47 47),(R (R Z2456 u44 44) u47 47)⟩,⟨Z3569,(R Z7836 u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R Z5352 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R Z6374 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u113 Z2713 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,(R (R (R Z4297 u56 56) u84 84) u120 120),Z329,Z329⟩,⟨Z1202,Z5580,Z1202,Z1202⟩,⟨Z1947,(R (R Z6574 u44 44) u108 108),Z1947,Z1947⟩,⟨(R u124 Z3034 124),Z7568,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z501,(R Z4797 u84 84),Z501,Z501⟩,⟨Z1370,(R (R Z5785 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2235,Z6803,Z2235,Z2235⟩,⟨Z3357,Z7718,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5010,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1495 93),Z6080,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R (R (R Z5084 u56 56) u84 84) u120 120),Z907,Z907⟩,⟨(R u93 Z1532 93),Z6138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z174,Z3978,Z174,Z174⟩,⟨Z1120,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1120,Z1120⟩,⟨(R Z1814 u103 103),Z6434,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u39 Z2807 39),(R (R Z7378 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z369,(R Z4518 u102 102),Z369,Z369⟩,⟨(R (R Z1250 u84 84) u120 120),Z5645,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2039 39),(R (R Z6630 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7613 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4845 u56 56) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1410,Z5958,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R (R Z7776 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),(R (R Z5144 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),Z6194,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R Z4088 u102 102),Z244,Z244⟩,⟨Z1145,Z5463,Z1145,Z1145⟩,⟨Z1847,Z6488,Z1847,Z1847⟩,⟨Z2952,Z7506,Z2952,Z2952⟩⟩,⟨⟨Z402,(R (R Z4657 u56 56) u120 120),Z402,Z402⟩,⟨Z1321,(R (R Z5694 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2133,Z6668,Z2133,Z2133⟩,⟨(R Z3234 u47 47),Z7643,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z594,Z4910,Z594,Z594⟩,⟨(R Z1439 u60 60),Z6006,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2356 109),Z6871,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R (R Z7818 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R Z5327 u84 84),Z1001,Z1001⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6268 u44 44) u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7204,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z287,Z4172,Z287,Z287⟩,⟨Z1179,Z5526,Z1179,Z1179⟩,⟨(R u109 Z1917 109),(R (R Z6542 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2992,(R (R Z7547 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z478,(R (R Z4747 u56 56) u120 120),Z478,Z478⟩,⟨Z1349,(R (R Z5739 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2185 u108 108),Z6744,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3320,(R (R Z7690 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),Z4980,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6054,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6948,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z6394,Z1736,Z1736⟩,⟨Z2731,Z7308,Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z4314,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1207,(R (R Z5594 u56 56) u120 120),Z1207,Z1207⟩,⟨(R u39 Z1978 39),Z6582,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3044,Z7573,Z3044,Z3044⟩⟩,⟨⟨Z506,Z4802,Z506,Z506⟩,⟨Z1382,(R (R (R Z5807 u56 56) u102 102) u120 120),Z1382,Z1382⟩,⟨(R Z2239 u108 108),Z6808,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3376,(R Z7729 u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5027 u102 102),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1499 93),Z6088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z7004,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),Z5096,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),Z6148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2554 113),(R Z7094 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z4008,Z182,Z182⟩,⟨Z1128,(R Z5422 u102 102),Z1128,Z1128⟩,⟨Z1819,Z6452,Z1819,Z1819⟩,⟨(R (R Z2836 u103 103) u120 120),Z7393,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z380,Z4534,Z380,Z380⟩,⟨Z1254,Z5652,Z1254,Z1254⟩,⟨Z2048,(R (R Z6638 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3158,Z7618,Z3158,Z3158⟩⟩,⟨⟨(R Z563 u79 79),Z4852,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1414,Z5978,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (R Z7780 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5159 u102 102),Z988,Z988⟩,⟨(R u93 Z1592 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,(R Z4126 u84 84),Z261,Z261⟩,⟨Z1149,(R Z5475 u102 102),Z1149,Z1149⟩,⟨Z1854,Z6502,Z1854,Z1854⟩,⟨(R Z2970 u60 60),Z7516,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4678 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,(R Z5708 u102 102),Z1328,Z1328⟩,⟨Z2146,Z6696,Z2146,Z2146⟩,⟨(R Z3259 u128 128),(R (R Z7653 u44 44) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4917 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1445,Z6014,Z1445,Z1445⟩,⟨(R u109 Z2362 109),(R Z6880 u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3546,(R (R Z7823 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5331 u84 84) u102 102),Z1005,Z1005⟩,⟨Z1659,Z6280,Z1659,Z1659⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7231 u44 44) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4256 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1193,Z5536,Z1193,Z1193⟩,⟨Z1930,Z6550,Z1930,Z1930⟩,⟨Z3018,(R (R (R Z7551 u44 44) u108 108) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z489,Z4763,Z489,Z489⟩,⟨Z1355,(R (R Z5748 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2189,(R (R Z6772 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3333,(R (R Z7698 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z722,Z4995,Z722,Z722⟩,⟨(R u93 Z1487 93),Z6062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6963,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5368 u84 84),Z1096,Z1096⟩,⟨(R Z1760 u102 102),Z6408,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2755 u56 56),(R (R Z7325 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z353,(R Z4336 u102 102),Z353,Z353⟩,⟨Z1215,Z5601,Z1215,Z1215⟩,⟨(R u39 Z1989 39),Z6590,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3087 124),(R (R Z7581 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z510,Z4812,Z510,Z510⟩,⟨Z1388,(R (R Z5843 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u45 Z2306 45),Z6813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3452,(R (R Z7741 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z5043 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1504 29),Z6102,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),(R Z7015 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5073 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z6124,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z7022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z162,Z3883,Z162,Z162⟩,⟨Z1108,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨(R u39 Z1770 39),Z6418,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2782 u120 120),Z7340,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z359,(R Z4386 u102 102),Z359,Z359⟩,⟨(R Z1226 u56 56),(R Z5608 u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6604 u44 44) u108 108),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7590 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z522,Z4827,Z522,Z522⟩,⟨Z1395,(R (R Z5859 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6821,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R (R Z7750 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5116,Z936,Z936⟩,⟨(R u29 Z1557 29),Z6160,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R (R Z7111 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z192 u84 84),Z4048,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1135,Z5443,Z1135,Z1135⟩,⟨Z1828,(R (R Z6466 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u49 Z2895 49),Z7495,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z389,Z4550,Z389,Z389⟩,⟨(R u93 Z1293 93),Z5661,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6650 u44 44) u108 108) u128 128),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3205 u128 128),(R Z7629 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1421,Z5988,Z1421,Z1421⟩,⟨(R u45 Z2333 45),Z6858,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3528,(R (R Z7798 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R (R Z5183 u56 56) u120 120),Z994,Z994⟩,⟨Z1624,Z6238,Z1624,Z1624⟩,⟨(R u113 Z2613 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z4146,Z270,Z270⟩,⟨Z1164,(R (R Z5495 u56 56) u120 120),Z1164,Z1164⟩,⟨(R Z1865 u108 108),Z6516,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2983 124),(R (R Z7524 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z460,(R (R Z4716 u56 56) u120 120),Z460,Z460⟩,⟨Z1333,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1333,Z1333⟩,⟨Z2161,Z6734,Z2161,Z2161⟩,⟨Z3268,(R (R Z7669 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4955,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1455 124),Z6032,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6894 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3564,(R (R (R Z7829 u44 44) u108 108) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5343 u84 84) u102 102),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4276 u84 84),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1199,(R (R Z5568 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨(R u124 Z3031 124),(R Z7560 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z498,(R Z4788 u84 84),Z498,Z498⟩,⟨Z1360,(R (R Z5775 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6799 u44 44) u108 108),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3352,(R (R Z7713 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5005,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1492 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R Z5077 u84 84),Z894,Z894⟩,⟨(R u93 Z1529 93),Z6132,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),Z7082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z166,Z3888,Z166,Z166⟩,⟨Z1117,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1117,Z1117⟩,⟨Z1811,Z6428,Z1811,Z1811⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z7355 u44 44) u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4470,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1235,(R (R Z5634 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u39 Z2032 39),Z6614,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7605 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z546,Z4836,Z546,Z546⟩,⟨Z1407,(R (R Z5871 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6829,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z7762 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,Z5138,Z960,Z960⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6184,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2578 49),Z7119,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4060 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z5458,Z1142,Z1142⟩,⟨Z1837,Z6476,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z7501,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z398,(R (R (R Z4605 u56 56) u102 102) u120 120),Z398,Z398⟩,⟨Z1311,(R Z5678 u102 102),Z1311,Z1311⟩,⟨(R u109 Z2110 109),Z6658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3209,Z7638,Z3209,Z3209⟩⟩,⟨⟨Z579,(R (R Z4894 u56 56) u120 120),Z579,Z579⟩,⟨Z1430,Z5996,Z1430,Z1430⟩,⟨(R u45 Z2337 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3534,(R (R (R Z7802 u44 44) u108 108) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R Z5316 u84 84),Z998,Z998⟩,⟨Z1643,Z6258,Z1643,Z1643⟩,⟨(R u113 Z2617 113),Z7163,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4164,Z281,Z281⟩,⟨Z1172,(R (R Z5504 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1869 u108 108),Z6536,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2987 124),Z7537,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,Z4740,Z472,Z472⟩,⟨Z1344,(R (R Z5734 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2182,(R (R Z6741 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩,⟨⟨(R Z696 u13 13),(R Z4970 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),Z6046,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6900 u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3570,(R Z7845 u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R Z5353 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,Z6378,Z1733,Z1733⟩,⟨(R u113 Z2714 113),(R (R Z7276 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,(R (R (R Z4298 u56 56) u84 84) u120 120),Z332,Z332⟩,⟨Z1203,(R (R Z5582 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1948,(R (R Z6576 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u124 Z3035 124),Z7570,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z503,(R Z4798 u84 84),Z503,Z503⟩,⟨Z1376,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z6805 u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,Z7719,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z5017 u56 56) u120 120),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1496 93),Z6082,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6996,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5088,Z908,Z908⟩,⟨(R u93 Z1533 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z176,Z3980,Z176,Z176⟩,⟨Z1121,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1121,Z1121⟩,⟨Z1815,Z6436,Z1815,Z1815⟩,⟨Z2828,(R (R Z7379 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z370 16),(R Z4520 u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1251 u120 120),Z5646,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2041,(R (R Z6632 u44 44) u108 108),Z2041,Z2041⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7614 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z560 u79 79),Z4847,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6834,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,(R (R Z7777 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R Z5148 u102 102),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R Z7127 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,⟨Z1146,(R Z5464 u102 102),Z1146,Z1146⟩,⟨Z1848,Z6494,Z1848,Z1848⟩,⟨Z2965,Z7507,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4659 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1322,(R (R Z5698 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2136,Z6674,Z2136,Z2136⟩,⟨(R Z3235 u47 47),(R (R Z7645 u44 44) u108 108),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z599,Z4911,Z599,Z599⟩,⟨Z1440,Z6008,Z1440,Z1440⟩,⟨(R u109 Z2358 109),(R Z6873 u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3542,(R (R Z7820 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z1002,(R Z5328 u84 84),Z1002,Z1002⟩,⟨(R (R Z1656 u80 80) u128 128),Z6270,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7208 u44 44) u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z290,(R (R Z4174 u56 56) u120 120),Z290,Z290⟩,⟨Z1180,(R (R Z5528 u56 56) u120 120),Z1180,Z1180⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6544 u44 44) u108 108),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2997,(R (R Z7548 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z483,Z4749,Z483,Z483⟩,⟨Z1352,Z5741,Z1352,Z1352⟩,⟨(R Z2186 u108 108),(R Z6747 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,Z7692,Z3323,Z3323⟩⟩,⟨⟨(R Z719 u80 80),Z4986,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z6056,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6950,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R Z5363 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1737,Z6402,Z1737,Z1737⟩,⟨Z2734,(R (R Z7313 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4316,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1209,Z5596,Z1209,Z1209⟩,⟨(R u39 Z1983 39),Z6584,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3051,(R Z7577 u128 128),Z3051,Z3051⟩⟩,⟨⟨Z507,(R Z4804 u102 102),Z507,Z507⟩,⟨Z1383,(R (R (R Z5812 u56 56) u102 102) u120 120),Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z6810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,(R (R Z7734 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z5038 u56 56) u120 120),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1500,Z6092,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z7007,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R (R Z5098 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z7095,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,(R Z4016 u102 102),Z185,Z185⟩,⟨Z1131,(R (R Z5427 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1821,Z6454,Z1821,Z1821⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7394 u128 128),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z382,Z4536,Z382,Z382⟩,⟨(R u29 Z1255 29),Z5653,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,(R (R Z6640 u44 44) u108 108),Z2074,Z2074⟩,⟨Z3169,Z7620,Z3169,Z3169⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4855 u56 56) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1415,Z5980,Z1415,Z1415⟩,⟨Z2329,Z6844,Z2329,Z2329⟩,⟨Z3500,(R (R (R Z7781 u44 44) u108 108) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R (R Z5161 u56 56) u102 102) u120 120),Z990,Z990⟩,⟨(R u93 Z1594 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z7142,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,(R Z4128 u84 84),Z262,Z262⟩,⟨Z1154,(R Z5476 u102 102),Z1154,Z1154⟩,⟨Z1856,(R (R Z6506 u44 44) u108 108),Z1856,Z1856⟩,⟨(R u124 Z2973 124),Z7517,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4680 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5712,Z1329,Z1329⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,⟨(R Z3260 u128 128),Z7655,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4937 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z6016,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2365 109),Z6888,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3547,(R (R Z7824 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z5333 u84 84),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7233,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4258 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1195,(R (R Z5538 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1934,Z6552,Z1934,Z1934⟩,⟨(R u124 Z3026 124),Z7552,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z492,(R (R Z4764 u56 56) u120 120),Z492,Z492⟩,⟨Z1356,(R (R Z5749 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨Z3335,Z7701,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4997,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6966,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1101,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1101,Z1101⟩,⟨(R Z1761 u102 102),Z6410,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2757 u56 56),Z7327,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,(R (R Z4354 u56 56) u120 120),Z354,Z354⟩,⟨Z1218,Z5603,Z1218,Z1218⟩,⟨(R u39 Z1993 39),Z6592,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3093 124),Z7582,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z511,Z4814,Z511,Z511⟩,⟨Z1390,(R (R Z5848 u56 56) u120 120),Z1390,Z1390⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6815,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3454,Z7743,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5047 u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1505 29),Z6108,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R (R Z7016 u44 44) u108 108),Z2522,Z2522⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5074 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z6126,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),Z7027,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z163,Z3884,Z163,Z163⟩,⟨Z1111,(R Z5381 u84 84),Z1111,Z1111⟩,⟨Z1789,(R (R Z6422 u44 44) u108 108),Z1789,Z1789⟩,⟨(R (R Z2783 u102 102) u120 120),Z7348,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z360,(R (R Z4406 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1227 u56 56),(R (R Z5613 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6606,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7593,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4829 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,Z5862,Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R (R Z7751 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5122,Z941,Z941⟩,⟨(R u29 Z1564 29),Z6164,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7113,Z2575,Z2575⟩⟩,⟨⟨(R Z193 u84 84),Z4050,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1137,(R (R Z5450 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1830,(R (R Z6468 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u113 Z2921 113),Z7496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z391,(R Z4553 u102 102),Z391,Z391⟩,⟨Z1304,Z5666,Z1304,Z1304⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6652 u44 44) u108 108) u128 128),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3206 u128 128),Z7633,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z573,(R Z4875 u102 102),Z573,Z573⟩,⟨Z1424,Z5990,Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3530,(R (R Z7799 u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R (R Z5188 u56 56) u120 120),Z995,Z995⟩,⟨(R u16 Z1625 16),Z6248,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2614 113),Z7158,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z273,Z4148,Z273,Z273⟩,⟨Z1167,(R (R Z5499 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1866 u108 108),Z6518,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2984 124),Z7527,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z465,(R (R Z4718 u56 56) u120 120),Z465,Z465⟩,⟨Z1335,(R Z5723 u102 102),Z1335,Z1335⟩,⟨(R Z2162 u44 44),Z6735,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3274,(R (R Z7670 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4957 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1458 124),Z6034,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2435,Z6895,Z2435,Z2435⟩,⟨Z3566,(R (R (R Z7831 u44 44) u108 108) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z5347 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2705,(R (R Z7265 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4278 u84 84) u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1200,(R (R Z5573 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1945,(R Z6566 u128 128),Z1945,Z1945⟩,⟨(R u124 Z3032 124),(R Z7563 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z499,(R (R Z4790 u84 84) u102 102),Z499,Z499⟩,⟨Z1368,(R (R Z5779 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R Z2212 u44 44) u47 47),Z6800,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3353,(R (R Z7715 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5007,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1493 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R (R Z5079 u84 84) u102 102),Z904,Z904⟩,⟨(R u93 Z1530 93),Z6134,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z167,Z3974,Z167,Z167⟩,⟨Z1118,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1118,Z1118⟩,⟨(R Z1812 u103 103),Z6430,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2787,(R (R Z7363 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z365,(R (R Z4498 u56 56) u120 120),Z365,Z365⟩,⟨Z1241,(R (R Z5639 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u39 Z2034 39),Z6618,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7607,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z547,Z4837,Z547,Z547⟩,⟨Z1408,Z5954,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6831,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R (R Z7769 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5141,Z979,Z979⟩,⟨(R u29 Z1568 29),Z6188,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z5459,Z1143,Z1143⟩,⟨(R Z1840 u44 44),Z6480,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2942,Z7503,Z2942,Z2942⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1315,(R (R Z5689 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6660,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4899 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1437 u60 60),(R (R Z6002 u44 44) u108 108),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2338 45),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3536,Z7808,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R (R Z5318 u84 84) u102 102),Z999,Z999⟩,⟨(R Z1653 u80 80),Z6260,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,(R Z7166 u128 128),Z2626,Z2626⟩⟩,⟨⟨Z284,Z4166,Z284,Z284⟩,⟨Z1173,(R (R Z5505 u56 56) u120 120),Z1173,Z1173⟩,⟨(R Z1870 u108 108),Z6538,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z7539 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4741,Z475,Z475⟩,⟨Z1347,Z5736,Z1347,Z1347⟩,⟨(R Z2183 u108 108),Z6742,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R Z7681 u128 128),Z3318,Z3318⟩⟩,⟨⟨Z714,Z4972,Z714,Z714⟩,⟨(R u29 Z1474 29),Z6050,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6930,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z5354 u84 84) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,⟨(R u113 Z2719 113),Z7281,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z4299 u56 56) u84 84) u120 120),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1204,(R (R Z5583 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1949,Z6578,Z1949,Z1949⟩,⟨Z3037,(R (R Z7571 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z504,Z4799,Z504,Z504⟩,⟨Z1380,(R Z5800 u102 102),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6806,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R Z7722 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z5022 u102 102),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1497 93),Z6084,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6997,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z5091,Z926,Z926⟩,⟨(R u93 Z1534 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3991,Z178,Z178⟩,⟨Z1122,(R Z5417 u84 84),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z6440,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2831,Z7383,Z2831,Z2831⟩⟩,⟨⟨Z372,Z4526,Z372,Z372⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5648 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2043,(R (R Z6634 u44 44) u108 108),Z2043,Z2043⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7615 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z561 u79 79),Z4849,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1412,Z5964,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6835,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R (R Z7778 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),(R (R Z5153 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),Z6200,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,(R (R Z4106 u56 56) u120 120),Z255,Z255⟩,⟨Z1147,(R (R Z5469 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1850,Z6498,Z1850,Z1850⟩,⟨(R Z2967 u60 60),(R Z7511 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4660 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1323,(R (R Z5703 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2144,Z6676,Z2144,Z2144⟩,⟨(R Z3237 u47 47),Z7647,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z605,(R Z4912 u102 102),Z605,Z605⟩,⟨Z1442,Z6010,Z1442,Z1442⟩,⟨(R u109 Z2359 109),Z6874,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3543,(R (R Z7821 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3806,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R Z5329 u84 84),Z1003,Z1003⟩,⟨(R (R Z1657 u80 80) u128 128),Z6272,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2651 u56 56),(R (R Z7220 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4176 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1181,(R Z5533 u102 102),Z1181,Z1181⟩,⟨Z1925,Z6546,Z1925,Z1925⟩,⟨Z2999,(R (R Z7549 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z486,(R Z4752 u84 84),Z486,Z486⟩,⟨Z1353,(R (R Z5743 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2187,(R (R Z6757 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3325,Z7693,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4987 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6952 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R Z5366 u84 84),Z1091,Z1091⟩,⟨Z1753,Z6404,Z1753,Z1753⟩,⟨Z2742,Z7320,Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4333 u102 102),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1212,Z5598,Z1212,Z1212⟩,⟨(R u39 Z1984 39),Z6586,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3080 124),Z7578,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z508,(R (R Z4809 u56 56) u120 120),Z508,Z508⟩,⟨Z1384,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1384,Z1384⟩,⟨Z2241,(R (R Z6811 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3417,Z7737,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z789 16),Z5041,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1501 29),Z6096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z5104,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),Z6152,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z7096,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4022,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1132,Z5432,Z1132,Z1132⟩,⟨Z1822,Z6456,Z1822,Z1822⟩,⟨(R (R Z2838 u103 103) u120 120),Z7489,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z383,(R (R Z4538 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1281 93),(R Z5654 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z6642 u44 44) u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3181,(R Z7622 u128 128),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4857,Z565,Z565⟩,⟨Z1416,Z5982,Z1416,Z1416⟩,⟨(R u45 Z2330 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z7790 u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R (R Z5174 u56 56) u120 120),Z991,Z991⟩,⟨(R Z1604 u79 79),Z6210,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2604 113),Z7147,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4132,Z263,Z263⟩,⟨Z1155,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1155,Z1155⟩,⟨Z1857,(R (R Z6508 u44 44) u108 108),Z1857,Z1857⟩,⟨(R u124 Z2975 124),Z7518,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4694 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5713 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2157 u44 44),(R (R Z6724 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3261 u128 128),(R (R Z7660 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4943 u84 84) u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z6020,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2409 109),Z6889,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3550,(R (R Z7825 u44 44) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1007,(R Z5334 u84 84),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2662 124),(R (R Z7241 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4260 u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1196,Z5540,Z1196,Z1196⟩,⟨Z1936,Z6554,Z1936,Z1936⟩,⟨(R u124 Z3028 124),Z7554,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,(R Z4784 u84 84),Z495,Z495⟩,⟨Z1357,Z5752,Z1357,Z1357⟩,⟨Z2205,Z6793,Z2205,Z2205⟩,⟨Z3337,(R Z7704 u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4998 u56 56) u120 120),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1489 93),Z6066,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6971,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1102,(R Z5371 u84 84),Z1102,Z1102⟩,⟨Z1762,Z6412,Z1762,Z1762⟩,⟨Z2769,(R (R Z7336 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4356 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1222,(R (R Z5604 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u39 Z1996 39),Z6596,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7583,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z512,Z4815,Z512,Z512⟩,⟨Z1391,(R (R Z5849 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R Z6817 u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R Z7747 u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5052 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z6114,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z6128,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z7047,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3885,Z164,Z164⟩,⟨Z1114,(R (R (R (R Z5386 u56 56) u84 84) u102 102) u120 120),Z1114,Z1114⟩,⟨Z1800,(R (R Z6424 u44 44) u108 108),Z1800,Z1800⟩,⟨(R (R Z2784 u102 102) u120 120),Z7349,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4408 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1229,(R Z5620 u102 102),Z1229,Z1229⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7598 u44 44) u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z541,Z4831,Z541,Z541⟩,⟨Z1405,(R (R Z5864 u56 56) u120 120),Z1405,Z1405⟩,⟨(R u109 Z2318 109),Z6823,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R (R Z7752 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z944,(R (R Z5123 u56 56) u120 120),Z944,Z944⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6178,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2576 49),Z7114,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4052,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R Z5455 u102 102),Z1139,Z1139⟩,⟨Z1831,Z6472,Z1831,Z1831⟩,⟨(R u113 Z2928 113),Z7498,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,(R Z4556 u102 102),Z392,Z392⟩,⟨Z1307,(R (R Z5668 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2083,Z6654,Z2083,Z2083⟩,⟨(R Z3207 u128 128),(R (R Z7636 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4885 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1425,Z5992,Z1425,Z1425⟩,⟨(R u45 Z2335 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,(R (R Z7800 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R (R Z5189 u56 56) u120 120),Z996,Z996⟩,⟨(R u16 Z1626 16),Z6250,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2615 113),Z7160,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R Z4156 u102 102),Z275,Z275⟩,⟨Z1169,Z5501,Z1169,Z1169⟩,⟨Z1867,Z6520,Z1867,Z1867⟩,⟨(R u124 Z2985 124),(R (R Z7532 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z466,(R (R Z4720 u56 56) u120 120),Z466,Z466⟩,⟨Z1342,(R Z5724 u102 102),Z1342,Z1342⟩,⟨Z2170,Z6736,Z2170,Z2170⟩,⟨Z3280,(R (R Z7671 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z671,(R (R Z4962 u56 56) u120 120),Z671,Z671⟩,⟨(R Z1460 u84 84),Z6036,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u16 Z2455 16),Z6896,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3568,Z7833,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4280 u84 84) u102 102),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1201,(R (R Z5577 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1946,Z6570,Z1946,Z1946⟩,⟨(R u124 Z3033 124),Z7567,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z500,(R (R (R Z4795 u56 56) u84 84) u120 120),Z500,Z500⟩,⟨Z1369,(R (R Z5784 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2215 u47 47),Z6801,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3355,(R (R (R Z7717 u44 44) u108 108) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z5008 u56 56) u120 120),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1494 93),Z6078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z6991 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,(R Z5082 u84 84),Z906,Z906⟩,⟨(R u93 Z1531 93),Z6136,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z7084,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z172,Z3976,Z172,Z172⟩,⟨Z1119,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1119,Z1119⟩,⟨(R Z1813 u103 103),Z6432,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u39 Z2801 39),(R (R Z7377 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z366,(R (R Z4500 u56 56) u120 120),Z366,Z366⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5643 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2035 39),(R Z6626 u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7612 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z548,(R Z4840 u102 102),Z548,Z548⟩,⟨Z1409,Z5956,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,Z7771,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5143,Z980,Z980⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6190,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2587 49),Z7122,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R (R Z5460 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1845,Z6484,Z1845,Z1845⟩,⟨Z2946,(R (R Z7505 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1316,Z5693,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6664,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3216,(R Z7642 u128 128),Z3216,Z3216⟩⟩,⟨⟨Z593,(R (R Z4900 u56 56) u120 120),Z593,Z593⟩,⟨(R Z1438 u60 60),(R (R Z6004 u44 44) u108 108),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2339 45),Z6869,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3538,(R Z7811 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1000,Z1000⟩,⟨(R Z1654 u128 128),(R (R Z6266 u44 44) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2628,(R (R Z7181 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z285,Z4170,Z285,Z285⟩,⟨Z1175,(R (R Z5517 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2990,(R (R Z7546 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z476,Z4746,Z476,Z476⟩,⟨Z1348,Z5737,Z1348,Z1348⟩,⟨(R Z2184 u108 108),Z6743,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3319,(R Z7684 u128 128),Z3319,Z3319⟩⟩,⟨⟨Z715,(R (R Z4975 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1477 29),Z6052,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6947,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z5357 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,Z6386,Z1735,Z1735⟩,⟨(R u113 Z2720 113),(R Z7286 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z4300 u56 56) u84 84) u120 120),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1206,Z5587,Z1206,Z1206⟩,⟨Z1950,Z6580,Z1950,Z1950⟩,⟨Z3042,Z7572,Z3042,Z3042⟩⟩,⟨⟨Z505,Z4801,Z505,Z505⟩,⟨Z1381,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6807,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R Z7726 u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1498 93),Z6086,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z5093 u102 102),Z927,Z927⟩,⟨(R u93 Z1535 93),Z6146,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,Z4006,Z180,Z180⟩,⟨Z1124,Z5420,Z1124,Z1124⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7391 u128 128),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z376,Z4530,Z376,Z376⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5649 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2045,(R (R Z6636 u44 44) u108 108),Z2045,Z2045⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7617 u44 44) u108 108) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z562,(R Z4850 u102 102),Z562,Z562⟩,⟨Z1413,Z5974,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6838 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R (R Z7779 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z5156,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),Z6202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z7133,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,(R (R Z4108 u56 56) u120 120),Z256,Z256⟩,⟨Z1148,Z5472,Z1148,Z1148⟩,⟨Z1851,Z6500,Z1851,Z1851⟩,⟨(R Z2968 u60 60),(R (R Z7515 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z406,Z4668,Z406,Z406⟩,⟨Z1327,(R (R Z5704 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2145,Z6690,Z2145,Z2145⟩,⟨(R Z3258 u128 128),Z7648,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4916,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),Z6012,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2361 109),(R Z6877 u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3545,(R (R (R Z7822 u44 44) u108 108) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,(R Z5330 u84 84),Z1004,Z1004⟩,⟨(R (R Z1658 u80 80) u128 128),Z6278,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2652 u60 60),Z7221,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4254 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1184,Z5535,Z1184,Z1184⟩,⟨Z1928,Z6548,Z1928,Z1928⟩,⟨Z3015,(R (R Z7550 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z488,Z4753,Z488,Z488⟩,⟨Z1354,Z5745,Z1354,Z1354⟩,⟨(R Z2188 u108 108),Z6767,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,(R Z7696 u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u80 80),(R Z4993 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6954,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z5367 u84 84),Z1095,Z1095⟩,⟨(R Z1759 u102 102),Z6406,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2754,Z7321,Z2754,Z2754⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4334 u102 102),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1213,(R Z5599 u102 102),Z1213,Z1213⟩,⟨(R u39 Z1987 39),Z6588,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3082 124),Z7580,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z509,Z4811,Z509,Z509⟩,⟨Z1385,(R (R Z5839 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6812,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3451,Z7739,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z790 16),Z5042,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1502 29),(R Z6098 u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2520 113),Z7012,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),Z5109,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),Z6154,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4034 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1133,(R (R Z5439 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1824,Z6460,Z1824,Z1824⟩,⟨(R Z2839 u103 103),Z7490,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z385,(R (R Z4540 u56 56) u120 120),Z385,Z385⟩,⟨(R u93 Z1286 93),Z5656,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z6644 u44 44) u108 108),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z3182,Z7623,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z566 16),Z4858,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1418,Z5984,Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z6854,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,Z7792,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5176,Z992,Z992⟩,⟨Z1606,Z6216,Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1158,(R Z5480 u102 102),Z1158,Z1158⟩,⟨Z1860,Z6510,Z1860,Z1860⟩,⟨(R u124 Z2976 124),(R Z7521 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,(R (R Z4696 u56 56) u120 120),Z455,Z455⟩,⟨Z1331,(R Z5718 u102 102),Z1331,Z1331⟩,⟨(R Z2158 u44 44),Z6726,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3263,(R (R Z7667 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4948 u56 56) u84 84) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1451,Z6024,Z1451,Z1451⟩,⟨(R u109 Z2411 109),Z6890,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3551,(R (R (R Z7826 u44 44) u108 108) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1008,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6358,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2668 124),(R (R Z7250 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z300,(R Z4270 u84 84),Z300,Z300⟩,⟨Z1197,(R (R Z5547 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1937,Z6556,Z1937,Z1937⟩,⟨(R u124 Z3029 124),(R Z7556 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,(R Z4785 u84 84),Z496,Z496⟩,⟨Z1358,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1358,Z1358⟩,⟨Z2209,Z6794,Z2209,Z2209⟩,⟨Z3339,(R (R Z7705 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5002,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1490 93),Z6068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6973,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z1105,(R Z5372 u84 84),Z1105,Z1105⟩,⟨(R Z1763 u102 102),Z6414,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2778,Z7338,Z2778,Z2778⟩⟩,⟨⟨Z356,Z4378,Z356,Z356⟩,⟨(R Z1224 u56 56),Z5606,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6600 u128 128),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7584,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),Z4816,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5853 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u109 Z2314 109),Z6818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R (R Z7748 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5053 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z6118,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30626 ok30626)
