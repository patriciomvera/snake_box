import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25664 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11275468816) (lf 90119) (lf 90119)) (node (lf 90673421238059478307602444) (lf 9371810779537410097204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 1130534361507938372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549861) (lf 9445840948013237714992) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 7084324429206577840156) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 698134917183275016) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 8707529810309797806088) (lf 16577650887) (lf 16577650887)) (lf 9445881521099734106302)) (node (node (lf 117659959279767) (lf 9298023791147809767454) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 6051198666989325418510) (lf 15101321431) (lf 15101321431)) (lf 3359023)) (node (node (lf 99517413531813) (lf 17047027838) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 1130538757407031332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 936857584211197974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 7527082309176361648144) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 7896125297933001785398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005647) (lf 138005085470836) (lf 6376005647) (lf 6376005647)) (node (lf 17114783927) (lf 9445669815625443835960) (lf 17114783927) (lf 17114783927))) (node (node (lf 44533509398541) (lf 100066027552796) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 108862054137864) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 8707655911099364409352) (lf 778323) (lf 778323)) (lf 17249050849)) (node (node (lf 1286299) (lf 954857690277511212) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 108862054236180) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 9445804900524521013262) (lf 827427) (lf 827427)) (lf 3506487)) (node (node (lf 100617059377319) (lf 105564659515436) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369576645) (lf 1098969578946330662) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 7674638258362913259556) (lf 15906726059) (lf 15906726059)) (lf 3277175))) (node (node (node (lf 42333143932939) (lf 112159850332176) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 1130534363923857512) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153056760913526968) (lf 8707800059272789360708) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 936828446616682632) (lf 9371900838335818137628) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505339063) (lf 698139315498287116) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 1107994369112064008) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 86441664369572064459407374) (lf 1144013272673927220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 1130504671606538262) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 891813891221684244) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 128104447402121) (lf 7527082325669036064814) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512069) (lf 1071953478740197424) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598604) (lf 9002947946860493013028) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506559))) (node (node (node (lf 13758603405) (lf 8264852999531353325596) (lf 13758603405) (lf 13758603405)) (node (lf 97318524526761) (lf 123158993305676) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416787) (lf 1130538762775740532) (lf 16443416787) (lf 16443416787)) (node (lf 141304224719085) (lf 1153049061244272744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147990677) (lf 7527055295275178770462) (lf 12147990677) (lf 12147990677)) (node (lf 1405158271937331252) (lf 1062934733606715404) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980353237) (lf 6789194529629104635916) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 532509) (lf 963880282695057480) (lf 532509) (lf 532509)) (node (lf 12953575599) (lf 792723704772952100) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 9002947938064399990804) (lf 7449944167) (lf 7449944167)) (lf 3359063)) (node (node (lf 8560118009301034107016) (lf 9371864819434403758126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 1071957876786708536) (lf 1663051) (lf 1663051)) (node (lf 139654017630382) (lf 891820490170597424) (lf 139654017630382) (lf 139654017630382)) (lf 7379400270195359711248)))) (node (node (node (node (lf 1155209) (lf 7084324422609508073488) (lf 1155209) (lf 1155209)) (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1130538759554515012) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443416757) (lf 8707746009480191049784) (lf 16443416757) (lf 16443416757))) (node (node (lf 44531361898509) (lf 94568469331996) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 1130484879457419272) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 891795198718427144) (lf 135804116066455) (lf 135804116066455)) (lf 2105473)) (node (node (lf 3825393685) (lf 112160789856286) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 1071941932995690510) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 7231862345302922264590) (lf 14967038111) (lf 14967038111)) (lf 3211569)) (node (node (lf 15369314469) (lf 95669054717996) (lf 15369314469) (lf 15369314469)) (node (lf 1153027620231119024) (lf 882796796832153638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621353597059760200) (lf 1153030366325374998) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 8264961079325340647440) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 123157516910646) (lf 61026184060943) (lf 61026184060943)) (node (lf 1504262754050588686) (lf 1044949473161969744) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2023669) (lf 9003074058645175894072) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 7896071240443822080028) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 1044920334828765192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 614427) (lf 7674674271766769500168) (lf 614427) (lf 614427)) (lf 1157564759124213952)) (node (node (lf 33537050976269) (lf 819750800967778350) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1044920335634071572) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 7674521155976508391444) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 126455515512999) (lf 109962706092076) (lf 126455515512999) (lf 126455515512999)) (node (lf 14362935495) (lf 1153059504457252902) (lf 14362935495) (lf 14362935495)) (node (lf 9224444023324234301610) (lf 8781478931584518651940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375485))) (node (node (node (lf 42334217805837) (lf 117657408552976) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 9371954901322555981888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329702032) (lf 1153059508886437992) (lf 123159329702032) (lf 123159329702032)) (node (lf 2072827) (lf 9076861041537218084932) (lf 2072827) (lf 2072827))) (node (node (lf 936845489248239752) (lf 138548935098396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 100617327796375) (lf 747682759690207244) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 8781695088973470040072) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 999903581552459926) (lf 1008906383364194358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 138001998069782) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 891820488291549204) (lf 6778560549) (lf 6778560549)) (lf 3457357)) (node (node (lf 101716168319113) (lf 8264961095818015064110) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 1153018272033013808) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 9445525690541763067942) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 94569274638371))) (node (node (node (lf 1171471) (lf 774711505353801756) (lf 1171471) (lf 1171471)) (node (lf 97318524493969) (lf 117661971955796) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443416773) (lf 6789032397843495747592) (lf 16443416773) (lf 16443416773)) (node (lf 9445872513899808129212) (lf 1153052359779156078) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 116560313417877) (lf 7527082316872943042590) (lf 116560313417877) (lf 116560313417877)) (node (lf 106115288719529) (lf 1107970729880502284) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 7674674273965792755724) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 532497) (lf 1144024267790205000) (lf 532497) (lf 532497)) (node (lf 12819292319) (lf 882795697320525860) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 9445804903823055896596) (lf 7449927719) (lf 7449927719)) (lf 3490135)) (node (node (lf 15772000427) (lf 9371909855430677545006) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1153022670079524920) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 9076680886557006659632) (lf 16577896691) (lf 16577896691)) (lf 9371648630159615164432)))) (node (node (node (node (lf 1220749) (lf 9371720687753653223440) (lf 1220749) (lf 1220749)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 138002669551696) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975162423) (lf 1062958376059502648) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3288473615) (lf 95667980976156) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 747682759421771784) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 8781325793804024987656) (lf 1761481) (lf 1761481)) (lf 70926889394241)) (node (node (lf 172041) (lf 117658348077086) (lf 172041) (lf 172041)) (node (lf 2056383) (lf 738675560972320788) (lf 2056383) (lf 2056383)) (node (lf 12987084341976450695248) (lf 8781442890692871716878) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3391797)) (node (node (lf 1026919682631073957) (lf 98967589650476) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 936839992360697894) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 8781713111068560949270) (lf 15638257865) (lf 15638257865)) (lf 3342697))) (node (node (node (lf 11342585993) (lf 7822284257551779889168) (lf 11342585993) (lf 11342585993)) (node (lf 91276186993368266130636814) (lf 7822338327135587500096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436448841) (lf 1071971070926241872) (lf 5436448841) (lf 5436448841)) (node (lf 16577798329) (lf 9076870042139403075640) (lf 16577798329) (lf 16577798329))) (node (node (lf 97316511015049) (lf 7527172387765978988572) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 9445561702846107680776) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 121508719730837) (lf 11678318638) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107741) (lf 1130537656821645332) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 9076473705580984451092) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 101716168335525) (lf 9298077842039919706156) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 108863463579696) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 9076680879959936892964) (lf 68726792233005) (lf 68726792233005)) (lf 3473789))) (node (node (node (lf 9887797121271134814221) (lf 9372080975723843518480) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 35737416622125) (lf 112163608428616) (lf 35737416622125) (lf 35737416622125)) (node (lf 133055269994707) (lf 1108015261108060268) (lf 133055269994707) (lf 133055269994707)) (node (lf 2072701) (lf 1044949476047650896) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 864783498035593246) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 882790748511567884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 9003083039456151584776) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 4362330141) (lf 900825489865244736) (lf 4362330141) (lf 4362330141)) (node (lf 8523358271) (lf 1130531059885998102) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 936857584076980244) (lf 15638241445) (lf 15638241445)) (lf 3408207)) (node (node (lf 128105521225897) (lf 8265006131814288850990) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027399365) (lf 108864000450616) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 8781587019075087368230) (lf 69826438291503) (lf 69826438291503)) (lf 783720897659125804))) (node (node (node (lf 3154370575) (lf 864783497901375516) (lf 3154370575) (lf 3154370575)) (node (lf 106114751766673) (lf 123159664394326) (lf 106114751766673) (lf 106114751766673)) (node (lf 1540295950055694418) (lf 5534689829625983565832) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 69826975227999) (lf 9076861061328427384936) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5838921751) (lf 100066161770526) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 738675560569667598) (lf 12953526453) (lf 12953526453)) (node (lf 8523620447) (lf 9076680866765797359628) (lf 8523620447) (lf 8523620447)) (lf 3260711)) (node (node (lf 303139) (lf 1135019267558703180) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 138001998184484) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 8560081966206000955414) (lf 15638257863) (lf 15638257863)) (lf 3473755)) (node (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 138001998446660) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 1071965574777389104) (lf 16577880243) (lf 16577880243)) (lf 7084261372214724771856)))) (node (node (node (node (lf 1613973) (lf 95667175669776) (lf 1613973) (lf 1613973)) (node (lf 8707709976289488486564) (lf 8265006136212335362102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 138004548599916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783987) (lf 8560226100085774745656) (lf 17114783987) (lf 17114783987))) (node (node (lf 26939175837705) (lf 98966515908636) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 828747552714588168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843401) (lf 6789194527430081380360) (lf 1843401) (lf 1843401)) (lf 141304359002305)) (node (node (lf 1261038683465875464) (lf 783720904437121068) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1400987) (lf 792718756500865044) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 9445669792535699652622) (lf 17248821469) (lf 17248821469)) (lf 3359031)) (node (node (lf 10847144912193109418018) (lf 100067101294636) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953940565910847266882) (lf 1062940781927301158) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 891803996690628644) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 109962438246537) (lf 7527172381168909221904) (lf 109962438246537) (lf 109962438246537)) (node (lf 97318524477583) (lf 9298077853035035983936) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 1153059507275825232) (lf 5436416017) (lf 5436416017)) (node (lf 2007225) (lf 1071965576119566404) (lf 2007225) (lf 2007225))) (node (node (lf 114908697043081) (lf 112160655638556) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1044943974328762376) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 990895282651873420) (lf 918833291304992820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 738675561106538518) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 8707601874500905631764) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 97318121824393) (lf 123156845821996) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 1044931880975925296) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 1071965573972082724) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 6715326497336932417564) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 138551887888456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509879364) (lf 1130537662861443182) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852675792889672658419772) (lf 1153035867104739408) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3557007381) (lf 6420241643651337650206) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558581) (lf 936833944040112140) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 5534689831825006821388) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 794655) (lf 12886278208) (lf 794655) (lf 794655)) (node (lf 4228243487) (lf 1130534358420930582) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1107994369917370388) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 8560118009301034123428) (lf 7822338317239982850094) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399305) (lf 1044936279022436408) (lf 14027399305) (lf 14027399305)) (node (lf 139654017663206) (lf 891813893100732464) (lf 139654017663206) (lf 139654017663206)) (lf 6346382602065745772560))) (node (node (node (lf 10604380303) (lf 11275567132) (lf 10604380303) (lf 10604380303)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1540295950055694358) (lf 7231790284410349322248) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 115457138711704186097745982)) (node (node (lf 118209782210711) (lf 7822284265248361283614) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 882790748645785614) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 8707800028486463782924) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 1351717) (lf 15033761888) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 1071946881670430756) (lf 8657575993) (lf 8657575993)) (node (lf 16040911015) (lf 891820488425766934) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 90673421238059478307651620) (lf 7527136372163099492404) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1130531062973005892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329415221) (lf 8707908134668730171440) (lf 68727329415221) (lf 68727329415221)) (lf 810740301567524880))))) (node (node (node (node (node (lf 548871) (lf 1134999474738790416) (lf 548871) (lf 548871)) (node (lf 130304007577771) (lf 7527172400960118521908) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 1098986071620747332) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549845) (lf 891820490707468344) (lf 16980549845) (lf 16980549845))) (node (node (lf 9346855575561) (lf 7379472334386467536924) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 1130480481410842632) (lf 12282405043) (lf 12282405043)) (node (lf 14430036119) (lf 8781316786604770230280) (lf 14430036119) (lf 14430036119)) (lf 9445881521099733975230)) (node (node (lf 117659959279767) (lf 9371810767442782191646) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548467) (lf 1130531059349127182) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 6051207674188580175886) (lf 17114603743) (lf 17114603743)) (lf 3457327)) (node (node (lf 11611218085) (lf 1144052855092527228) (lf 11611218085) (lf 11611218085)) (node (lf 9445602264933595545776) (lf 1153059504323035172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 1044943975268286486) (lf 1908841) (lf 1908841)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 7822230214356251344912) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 7449747471) (lf 138005219688566) (lf 7449747471) (lf 7449747471)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 7379562406379015110684) (lf 3288473609) (lf 3288473609)) (node (lf 6936804533563976614036) (lf 138001997955080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 8781442887394336833544) (lf 778315) (lf 778315)) (lf 17249050817)) (node (node (lf 1302683) (lf 1008900885806055468) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 138001998053396) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 6789077440436839301140) (lf 843843) (lf 843843)) (lf 3211577)) (node (node (lf 127005875314855) (lf 9371810775139363586092) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867589) (lf 1130537658029604902) (lf 14295867589) (lf 14295867589)) (node (lf 16040943819) (lf 891813892295426084) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 9298077826646756917264) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 9298122889031309770816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085524113) (lf 1099005862830047336) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 8781587035567761784900) (lf 2056315) (lf 2056315))) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107859607) (lf 698140415009931276) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 1153030365385850888) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 105014031999119) (lf 864791195288076342) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 882790749182656534) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 7674674278363839266836) (lf 7315693605) (lf 7315693605)) (lf 3457353)) (node (node (lf 101716705222821) (lf 8264952088618760306734) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 1098975076504469552) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 9076734923155465437220) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539327))) (node (node (node (lf 13758734477) (lf 86871887822876) (lf 13758734477) (lf 13758734477)) (node (lf 106114751783085) (lf 9298167931624653324364) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 1153059509691744372) (lf 14295916693) (lf 14295916693)) (node (lf 9445872513900345131228) (lf 1071986466974711916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295474325) (lf 95668115193886) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719541) (lf 1130533258238197772) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 891809492638236684) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 794653) (lf 1008916278968844360) (lf 794653) (lf 794653)) (node (lf 12953575583) (lf 1130500274499485732) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 8781695095570539806740) (lf 7986815079) (lf 7986815079)) (lf 3408215)) (node (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 1130534360702631992) (lf 630859) (lf 630859)) (node (lf 1144045712696983726) (lf 7674728336952530599984) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 7822122127965194256400)))) (node (node (node (node (lf 1220745) (lf 7379472327789397770256) (lf 1220745) (lf 1220745)) (node (lf 130304007577765) (lf 116560312827956) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1153029265336860699) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298262528114529304756) (lf 9076680890955053170744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1140973577) (lf 9371720694350722990108) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579237) (lf 698140414741495816) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101255893) (lf 7674521149379438624776) (lf 15101255893) (lf 15101255893)) (lf 70927023841377)) (node (node (lf 188425) (lf 9298077834343338311710) (lf 188425) (lf 188425)) (node (lf 1564851) (lf 1130534357884059662) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 891802895702589454) (lf 17114587295) (lf 17114587295)) (lf 3244337)) (node (node (lf 12148121765) (lf 7527082324569524437036) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620096901296) (lf 1130511269750145062) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1621353597059760200) (lf 8560226081394077073430) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 1130531063778312272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17249001705) (lf 9076861034940148318264) (lf 17249001705) (lf 17249001705))) (node (node (lf 79724190736521) (lf 8265006121918684200988) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 1130531058946473992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 8560117987306438590472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 51129237020685) (lf 864786797241565230) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107765) (lf 1062934734143586324) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 8559964871516177481748) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 126456052383911) (lf 7822338316140471222316) (lf 126456052383911) (lf 126456052383911)) (node (lf 15436677319) (lf 828759098861748272) (lf 15436677319) (lf 15436677319)) (node (lf 1941613) (lf 891820489365291044) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 9887652997286160605194) (lf 123154966773776) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8781505959783715618958) (lf 138551351017536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229187940496) (lf 1071986461069115419) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089211) (lf 9445795923012080205892) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 792718755963994124) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 8781713103371979554824) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 999903581552459918) (lf 12215189558) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 936833944711200790) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 7674728321559367811092) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 128105521160357) (lf 100067235512366) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 1153059505128341552) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413527748780) (lf 8707691956389057855526) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 112161460944931))) (node (node (node (lf 25840603766799) (lf 783718704608559132) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 123159530176596) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416725) (lf 7674476113383164837896) (lf 16443416725) (lf 16443416725)) (node (lf 9335178535360133824700) (lf 1153056757825667190) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1153059502712422412) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 8707691942095406694412) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 794641) (lf 963882481718313036) (lf 794641) (lf 794641)) (node (lf 17114325175) (lf 108862657298459) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 891802896239460374) (lf 7986798631) (lf 7986798631)) (lf 3359067)) (node (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 1153059505665212472) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 936857585956028464) (lf 16443662547) (lf 16443662547)) (lf 6346391609265000529936)))) (node (node (node (node (lf 1351821) (lf 7379481334988652527632) (lf 1351821) (lf 1351821)) (node (lf 130304812884133) (lf 138550545711156) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 127556637646952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826975031351) (lf 1071965575314260024) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5435957263) (lf 7084360458003596869660) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864357) (lf 1130494775062216712) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101239497) (lf 9445408580458776805384) (lf 15101239497) (lf 15101239497)) (lf 1729453183732547648)) (node (node (lf 466965) (lf 123155906297886) (lf 466965) (lf 466965)) (node (lf 1466539) (lf 1130493676355878932) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 9445525677347623534606) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 1368103) (lf 9297969755648862617644) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 1130517866820010022) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257833) (lf 9076861016248450646038) (lf 15638257833) (lf 15638257833)) (lf 3195245))) (node (node (node (lf 13490069641) (lf 105562780467216) (lf 13490069641) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 7896125303430559924288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223437) (lf 1130534362313244752) (lf 6510223437) (lf 6510223437)) (node (lf 2023609) (lf 936857587298205764) (lf 2023609) (lf 2023609))) (node (node (lf 114908697059465) (lf 109961632350236) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 1130534357481406472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 891820487486242824) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 819754099502661684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 1107970730417373204) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 9445408587055846572052) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 92919941079177) (lf 8265096202707324796972) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 138001998282800) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944845590572) (lf 936857585150722084) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506557))) (node (node (node (lf 10537279629) (lf 756691609286066204) (lf 10537279629) (lf 10537279629)) (node (lf 26941189365777) (lf 116561655005256) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 1153051255569743899) (lf 1744981) (lf 1744981)) (node (lf 70926889558125) (lf 1071971073811923024) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946329107) (lf 900812295054622750) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1130511268005314572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 6051171644292049518604) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 6509813789) (lf 918839888374759488) (lf 6509813789) (lf 6509813789)) (node (lf 4228309039) (lf 1062934734277804054) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1044943975134068756) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 128104984289417) (lf 105564793733166) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012101) (lf 138001998348344) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 9076861025044543668262) (lf 8523735087) (lf 8523735087)) (lf 810742495423397932))) (node (node (node (lf 81604190059559036492267526) (lf 900812294920405020) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751733905) (lf 138552827412566) (lf 106114751733905) (lf 106114751733905)) (node (lf 1540282755446358038) (lf 6051198663690790535176) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 69826975227967) (lf 9445795942803289505896) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 30238650327059) (lf 9297978755151535980574) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622761) (lf 747682759824424974) (lf 12416622761) (lf 12416622761)) (node (lf 6510338079) (lf 1062958373106712588) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 319523) (lf 1144026466813460556) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1044925283906158628) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 891813891355901974) (lf 15638257831) (lf 15638257831)) (lf 3490139)) (node (node (lf 59926672416805) (lf 7084369478396991160372) (lf 59926672416805) (lf 59926672416805)) (node (lf 59929625468997) (lf 936856485035114564) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 1107994371796418608) (lf 16309182643) (lf 16309182643)) (lf 86871082516496)))) (node (node (node (node (lf 1613989) (lf 6715425569931664982032) (lf 1613989) (lf 1613989)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 130855172530286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 8707800052675719594040) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 7084369465202851627036) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1130504670667014152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159665344712) (lf 7231916385199915925512) (lf 123159665344712) (lf 123159665344712)) (lf 17249067233)) (node (node (lf 1269787) (lf 864785697729937452) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 1130500273425743892) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 8707908115977032499214) (lf 17248821457) (lf 17248821457)) (lf 3408183)) (node (node (lf 10847144907794593103878) (lf 7527136367765052981292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565911115702338) (lf 1130533259983028262) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449976939) (lf 7674593222366639472676) (lf 7449976939) (lf 7449976939)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 7822320286348798918672) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 9371864829330008408128) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223377) (lf 1062977065811017832) (lf 6510223377) (lf 6510223377)) (node (lf 2105577) (lf 1098987173883838532) (lf 2105577) (lf 2105577))) (node (node (lf 114910844559501) (lf 9371864809538799108124) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 1130538755527983112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 1062958372838277128) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 954862088324022324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 747682760361295894) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 6789194534027151147028) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 128104984289447) (lf 138550008840236) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477237857281671176) (lf 1130531061630828592) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 139104127590605) (lf 1107994370991112228) (lf 139104127590605) (lf 139104127590605)) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 7084261378811794538524) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 139651399532616) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544200348022960848916) (lf 1108016360619688046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672658288700) (lf 1062977068696698984) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704491029) (lf 7084324430306089467934) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 1130517865075179532) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 7674512144379207122956) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 6509813777) (lf 1135012670488936512) (lf 6509813777) (lf 6509813777)) (node (lf 8523341871) (lf 1130538756467507222) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 1153030366191157268) (lf 16443547813) (lf 16443547813)) (lf 3473749)) (node (node (lf 8560081976655523119240) (lf 8265060175009817395246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1130531062167699512) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 7674674293757002055728) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 6420169578360718196752))) (node (node (node (lf 11678122127) (lf 1134999475544096796) (lf 11678122127) (lf 11678122127)) (node (lf 864788446912512144) (lf 139654889193596) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16577650899) (lf 891794099206782984) (lf 16577650899) (lf 16577650899)) (lf 115457101795695841518534718)) (node (node (lf 12215107735) (lf 7896071241543333707806) (lf 12215107735) (lf 12215107735)) (node (lf 516147) (lf 108862054187022) (lf 516147) (lf 516147)) (node (lf 1040479) (lf 8707908114877520871436) (lf 1040479) (lf 1040479)) (lf 3457325)) (node (node (lf 1315079681447600162) (lf 1135030262674980960) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8657575985) (lf 1098968479434702884) (lf 8657575985) (lf 8657575985)) (node (lf 16577781959) (lf 7674728322658879438870) (lf 16577781959) (lf 16577781959)) (lf 3473761)) (node (node (lf 90673421184014633310388236) (lf 7822284277342989189172) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 1062957274601717828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329169461) (lf 9076861030542101807152) (lf 68727329169461) (lf 68727329169461)) (lf 900812294115098640))))) (node (node (node (node (node (lf 155659) (lf 6420241635954756255760) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 109963242962996) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 1130537660042870852) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549813) (lf 7674728341350577111096) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 7527046286976412385308) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 698136016694919176) (lf 16308953267) (lf 16308953267)) (node (lf 16577650839) (lf 6789077433839769534472) (lf 16577650839) (lf 16577650839)) (lf 9445881521099197104318)) (node (node (lf 188437) (lf 109961766567966) (lf 188437) (lf 188437)) (node (lf 1548459) (lf 1062927584632987662) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 891795199121080334) (lf 15101321375) (lf 15101321375)) (lf 3506479)) (node (node (lf 12148088997) (lf 6641611587432091074604) (lf 12148088997) (lf 12148088997)) (node (lf 1153027620231151800) (lf 792724804284579878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 1062958373777801238) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 8264952072126085890064) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 116560447045686) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262754990161994) (lf 140750777180288) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 140204310421687) (lf 8781695115361749106744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5435957257) (lf 7527136358968959959068) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 936833943771676680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 7231952413996934955016) (lf 778267) (lf 778267)) (lf 141304224555201)) (node (node (lf 1286173) (lf 11544100908) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 936833944576983060) (lf 8389140541) (lf 8389140541)) (node (lf 942115) (lf 7231799298206673846292) (lf 942115) (lf 942115)) (lf 3359035)) (node (node (lf 127005875364007) (lf 7527172396562072010796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964864197) (lf 1107976778201088038) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040943787) (lf 7674674287159932289060) (lf 16040943787) (lf 16040943787)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 8265096187314162008080) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912656949392) (lf 1130537662458789992) (lf 114912656949392) (lf 114912656949392)) (node (lf 1024123) (lf 9445669822222513602628) (lf 1024123) (lf 1024123))) (node (node (lf 936845489248256140) (lf 9298122869240100470812) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669479) (lf 738675560435449868) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 8707800026287440527368) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 855771350710796430) (lf 900819992307105846) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091037) (lf 1130511268676403222) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 8707691946493453205524) (lf 7852564549) (lf 7852564549)) (lf 3375437)) (node (node (lf 97318121808009) (lf 98967723868206) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 1130537658700693552) (lf 14027399367) (lf 14027399367)) (node (lf 1067481769849749676) (lf 8707908128071660404772) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178881))) (node (node (node (lf 112711552966797) (lf 9297870667660967264284) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524526737) (lf 138552156323916) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443482325) (lf 1153059509825962102) (lf 16443482325) (lf 16443482325)) (node (lf 9445872513900345131196) (lf 1108015263993741420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136348821) (lf 6715425577628246376478) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974313) (lf 1071941932861472780) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353229) (lf 7674638245168773726220) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 6509797393) (lf 13423149128) (lf 6509797393) (lf 6509797393)) (node (lf 17114341567) (lf 828752501791981604) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 9003074038853966594068) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1130537659237564472) (lf 15772262603) (lf 15772262603)) (node (lf 1990771) (lf 8707746005082144538672) (lf 1990771) (lf 1990771)) (lf 8264843985735028801552)))) (node (node (node (node (lf 1351817) (lf 7527046280379342618640) (lf 1351817) (lf 1351817)) (node (lf 130304812916909) (lf 9371900851529957670964) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1153059506470518852) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 936857586492899384) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854089) (lf 7084333436405832597532) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 1130485978969063432) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761493) (lf 8559964864919107715080) (lf 1761493) (lf 1761493)) (lf 70927023841345)) (node (node (lf 466967) (lf 9371864810638310735902) (lf 466967) (lf 466967)) (node (lf 1564843) (lf 1107970730014720014) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 9445480641351349747726) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 108862792491046) (lf 565315) (lf 565315)) (node (lf 197919140266056) (lf 8781587010278994346006) (lf 197919140266056) (lf 197919140266056)) (lf 3260777))) (node (node (node (lf 4899086345) (lf 7379562399781945344016) (lf 4899086345) (lf 4899086345)) (node (lf 34637770711055) (lf 139650191573046) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504262754990161934) (lf 1062963871671484496) (lf 1504262754990161934) (lf 1504262754990161934)) (node (lf 2105591) (lf 9445795916415010439224) (lf 2105591) (lf 2105591))) (node (node (lf 97316511015053) (lf 105563585773596) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 1062934733338279944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 8707691939896383438856) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 900815594260594734) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1071941933398343700) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 8707538824106122330132) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 126456052433063) (lf 8265060173910305767468) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200129735) (lf 882802294390292528) (lf 126458200129735) (lf 126458200129735)) (node (lf 68726792478797) (lf 7674728330355460833316) (lf 68726792478797) (lf 68726792478797)) (lf 3416479))) (node (node (node (lf 9887797112474236461066) (lf 138548129792016) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8781505959233624260750) (lf 139650862661696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1071986464089030764) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 9445804930211334963268) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 774711505488019486) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1130500272888872972) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 9003074032256896827400) (lf 8389402717) (lf 8389402717)) (lf 3244303)) (node (node (lf 253981) (lf 1135007172930797622) (lf 253981) (lf 253981)) (node (lf 4362592303) (lf 1130517865746268182) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 8560172037099036901396) (lf 16443580645) (lf 16443580645)) (lf 3539277)) (node (node (lf 128104447385737) (lf 9371765740242601426990) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512009) (lf 882806692436803640) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 8781478932684030279718) (lf 1957999) (lf 1957999)) (lf 1376291))) (node (node (node (lf 2080514063) (lf 810740302372831260) (lf 2080514063) (lf 2080514063)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 8707493781512778776584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 9076861048134287851600) (lf 2089087) (lf 2089087))) (node (node (lf 3691241495) (lf 7084369466302363254814) (lf 3691241495) (lf 3691241495)) (node (lf 12416639145) (lf 698139315632504846) (lf 12416639145) (lf 12416639145)) (node (lf 6510338135) (lf 8781478918390379118604) (lf 6510338135) (lf 6510338135)) (lf 3211559)) (node (node (lf 794689) (lf 1008918477992099916) (lf 794689) (lf 794689)) (node (lf 12819226783) (lf 108862658273316) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 7674584207470803320854) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 128654538801323) (lf 9371954891426951331886) (lf 128654538801323) (lf 128654538801323)) (node (lf 59928820162629) (lf 108864805756996) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 1044943977013116976) (lf 16443662515) (lf 16443662515)) (lf 6420178585559972954128)))) (node (node (node (node (lf 1613965) (lf 7527055287578597376016) (lf 1613965) (lf 1613965)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 138004280164456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13798732086116386390070) (lf 1107994372333289528) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 44533509398543) (lf 7527082315773431414812) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 792718755695558664) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843413) (lf 7674584199774221926408) (lf 1843413) (lf 1843413)) (lf 17249067261)) (node (node (lf 3825377289) (lf 138549069316126) (lf 3825377289) (lf 3825377289)) (node (lf 1466523) (lf 747682760227078164) (lf 1466523) (lf 1466523)) (node (lf 17248821471) (lf 891820487888896014) (lf 17248821471) (lf 17248821471)) (lf 3473717)) (node (node (lf 56628540203047) (lf 9371756731943835041836) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918762827842) (lf 1044926383417786406) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15638241449) (lf 9076870023447705403414) (lf 15638241449) (lf 15638241449)) (lf 3244397))) (node (node (node (lf 13490266249) (lf 9298023783451228373008) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943850287122169870) (lf 8265060184905422045248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 1130537660848177232) (lf 5436448785) (lf 5436448785)) (node (lf 2105589) (lf 1044943978355294276) (lf 2105589) (lf 2105589))) (node (node (lf 114910844559503) (lf 7822338307344378200092) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508503) (lf 1098963530357309448) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 8707745983091911983112) (lf 1827027) (lf 1827027)) (lf 3449251)) (node (node (lf 990878240020267148) (lf 864790095776448564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 1130538756333289492) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 891802896105242644) (lf 133056612319460) (lf 133056612319460)) (lf 3522881)) (node (node (lf 128104447402149) (lf 116559775957036) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 936845489918836784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 1044943976207810596) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3539325))) (node (node (node (lf 11611021453) (lf 6420178592157042720796) (lf 11611021453) (lf 11611021453)) (node (lf 35737416622097) (lf 117661166649416) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 1153051255569866860) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558109) (lf 1098992671576195152) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 29139004465171) (lf 11275583518) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 108862054170636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 8707502790911056789516) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 253969) (lf 954868685393788992) (lf 253969) (lf 253969)) (node (lf 4228309023) (lf 1130533258909286422) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 1062958373643583508) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 128105521160329) (lf 9298023799943902789678) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 936849887965347896) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485231) (lf 9445804913718660546598) (lf 140203773485231) (lf 140203773485231)) (lf 5829873768000938803216))) (node (node (node (lf 96217938927759) (lf 918826693429919772) (lf 96217938927759) (lf 96217938927759)) (node (lf 7084346957107568115856) (lf 139652339056726) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 6493920521460625080328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457138711704186634747966) (lf 9076870070726705397868) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 47830836371463) (lf 9371765731446508404766) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526441) (lf 792718756098211854) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 1071965572361469964) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 352291) (lf 14228455508) (lf 352291) (lf 352291)) (node (lf 4362543153) (lf 1062939682415673380) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 8707691947592964833302) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 59926672416781) (lf 8264961099116549947444) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1130517868833275972) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 1153030368070205488) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774711504548495376)))) (node (node (node (node (lf 882795696851353736) (lf 7084360451406527102992) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 8707709976289488486540) (lf 9371810780636921724982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 138004682817646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783975) (lf 8781587028970692018232) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 7527091322972686172188) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573461) (lf 882790748243132424) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 891809492369801224) (lf 761931) (lf 761931)) (lf 17249067201)) (node (node (lf 237595) (lf 900814494748966956) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 1130504671472320532) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 8781713106670514438158) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424567)) (node (node (lf 10847144912192639614982) (lf 7896071249239915102252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758963909) (lf 1071947981182058534) (lf 13758963909) (lf 13758963909)) (node (lf 16040960235) (lf 6789194542823244169252) (lf 16040960235) (lf 16040960235)) (lf 3162487))) (node (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 116561118134336) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 1130533264412213352) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105529) (lf 1107994373138595908) (lf 2105529) (lf 2105529))) (node (node (lf 114910844559497) (lf 7896161312436369653788) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 1153059502443986952) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 1071965572093034504) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 1302559) (lf 1008905283852566580) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 1130494776001740822) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 8781442893991406600212) (lf 7047258181) (lf 7047258181)) (lf 3227973)) (node (node (lf 101716168335497) (lf 139649520484396) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532530700077006856) (lf 1062946279485440048) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127590573) (lf 8560226089090658467876) (lf 139104127590573) (lf 139104127590573)) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 7526983236581629083676) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 116561923440716) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12544308438262509879316) (lf 1130538762373087342) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672121417788) (lf 1071984267951456360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704687637) (lf 7527046288075924013086) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 1044920335097200652) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 6789140486433576091660) (lf 16980386013) (lf 16980386013)) (lf 3473695)) (node (node (lf 6510092319) (lf 1144019869743693888) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 1153059503383511062) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 8560226080294565445652) (lf 15369543845) (lf 15369543845)) (lf 3490133)) (node (node (lf 8560118005452542083208) (lf 112161863598126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 1062950677531951160) (lf 15638012041) (lf 15638012041)) (node (lf 131407344877742) (lf 8707691961886615994416) (lf 131407344877742) (lf 131407344877742)) (lf 6641530507245635469328))) (node (node (node (lf 95668115996815) (lf 6420241642551826022428) (lf 95668115996815) (lf 95668115996815)) (node (lf 864788446778294416) (lf 138002668584987) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134423) (lf 7674512142180183867400) (lf 14430134423) (lf 14430134423)) (lf 141304358953199)) (node (node (lf 14362591383) (lf 8265006123018195828766) (lf 14362591383) (lf 14362591383)) (node (lf 417835) (lf 936833944174329870) (lf 417835) (lf 417835)) (node (lf 778271) (lf 8781713105571002810380) (lf 778271) (lf 778271)) (lf 3506477)) (node (node (lf 1315106069726666786) (lf 1144037461929738336) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 96718788228421268288241712) (lf 1130537657895387172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 8560172038198548529174) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 90673421238059478307651596) (lf 8265006135112823734324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1130533261996294212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549875) (lf 9445795912016963928112) (lf 16980549875) (lf 16980549875)) (lf 918826692624613392))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 6641602564839673528336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 130303739125901) (lf 8265060178308352278580) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1107993270875504708) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547829) (lf 8560172056890246201400) (lf 16443547829) (lf 16443547829))) (node (node (lf 26939175854093) (lf 7895981168451274506268) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053122248883) (lf 698139315229851656) (lf 133053122248883) (lf 133053122248883)) (node (lf 135804116164759) (lf 7231799291609604079624) (lf 135804116164759) (lf 135804116164759)) (lf 9408965512754617893054)) (node (node (lf 1543675913) (lf 7896125284738862252062) (lf 1543675913) (lf 1543675913)) (node (lf 1548443) (lf 1062934733740933134) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 6789140487533087719438) (lf 17114587351) (lf 17114587351)) (lf 3178801)) (node (node (lf 125906229469349) (lf 7527055302971760164908) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151792) (lf 1130504672680280102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 197919140266084) (lf 1071965573032558614) (lf 197919140266084) (lf 197919140266084)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 117659958689846) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504253957957566478) (lf 140754334302336) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 9372058511608756486326) (lf 8781713129760258621496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44533509398537) (lf 7822284264148849655836) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 1130517864806744072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 891813890416377864) (lf 680011) (lf 680011)) (lf 17248821441)) (node (node (lf 1946329101) (lf 810743601713020974) (lf 1946329101) (lf 1946329101)) (node (lf 4094074925) (lf 1130517865612050452) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 891795199523733524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 100067236446375) (lf 7822320301741961707564) (lf 100067236446375) (lf 100067236446375)) (node (lf 126458200129735) (lf 1130538757541249062) (lf 126458200129735) (lf 126458200129735)) (node (lf 15772246187) (lf 8707691955289546227748) (lf 15772246187) (lf 15772246187)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 116557896908816) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 9298167925027583557696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734800) (lf 1130538761970434152) (lf 123159329734800) (lf 123159329734800)) (node (lf 1040507) (lf 8707908145663846449220) (lf 1040507) (lf 1040507))) (node (node (lf 936845489248256136) (lf 123155772080156) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669463) (lf 1130493675819008012) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 8781587002582412951560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 999886538786652302) (lf 918834390816620598) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808193998979228) (lf 108862054252566) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564517) (lf 8781478922788425629716) (lf 7852564517) (lf 7852564517)) (lf 3391821)) (node (node (lf 128104984289445) (lf 7527091332868290822190) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 1107982275759226928) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 9076861023945032040484) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 774698305241579536))) (node (node (node (lf 918828892453732493) (lf 9371657643955939688476) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751783081) (lf 139651667968076) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832803989) (lf 6493884492663606050824) (lf 14832803989) (lf 14832803989)) (node (lf 9445872513900345000124) (lf 1153051260267528300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14295670933) (lf 7084360459103108497438) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 1098963530625744908) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 891813890684813324) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 6510092317) (lf 1135017068535447624) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 1130504672546062372) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 9076861015148939018260) (lf 7986864231) (lf 7986864231)) (lf 3473751)) (node (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 15705145547) (lf 1130538758749208632) (lf 15705145547) (lf 15705145547)) (node (lf 7986913395) (lf 8781532981377116962864) (lf 7986913395) (lf 7986913395)) (lf 85771570872336)))) (node (node (node (node (lf 1613961) (lf 94567664025616) (lf 1613961) (lf 1613961)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 114362498113616) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826975260727) (lf 1044943977549987896) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361898505) (lf 7527055294175667142684) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 738675560167014408) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843415) (lf 8707538817509052563464) (lf 1843415) (lf 1843415)) (lf 70927023611969)) (node (node (lf 3825393673) (lf 116558836432926) (lf 3825393673) (lf 3825393673)) (node (lf 1564827) (lf 698140415546802196) (lf 1564827) (lf 1564827)) (node (lf 8657838161) (lf 891809492772454414) (lf 8657838161) (lf 8657838161)) (lf 3375413)) (node (node (lf 15369347237) (lf 8264952087519248678956) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 138001998200870) (lf 1613893) (lf 1613893)) (node (lf 197919140249672) (lf 8781695096670051434518) (lf 197919140249672) (lf 197919140249672)) (lf 3309929))) (node (node (node (lf 1188989885118226438) (lf 7527136352371890192400) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 61026049777679) (lf 109964048269376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1130533262801600592) (lf 1712209) (lf 1712209)) (node (lf 2023657) (lf 9003083065844430651448) (lf 2023657) (lf 2023657))) (node (node (lf 114908697059469) (lf 9371810766343270563868) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 1130533257969762312) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 8781478916191355863048) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 103914386137229) (lf 918829992770109486) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 1098963531162615828) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 8781325800401094754324) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 97318121824421) (lf 112161729380396) (lf 97318121824421) (lf 97318121824421)) (node (lf 15436792007) (lf 1130511270421233712) (lf 15436792007) (lf 15436792007)) (node (lf 68726792478765) (lf 8707745998485074772004) (lf 68726792478765) (lf 68726792478765)) (lf 3441021))) (node (node (node (lf 9887797121270329483274) (lf 139647641436176) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1450033) (lf 9372081002112122585152) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 9445840959008353992772) (lf 2056427) (lf 2056427))) (node (node (lf 5570207763) (lf 819747501761806366) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 828747552983023628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 9076861008551869251592) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 2080612369) (lf 1144014372185554998) (lf 2080612369) (lf 2080612369)) (node (lf 4362592287) (lf 1044920335768289302) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 9076680871163843870740) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 101716705222793) (lf 7822284274044454305838) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 1130511270958104632) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735147) (lf 1062958374851543078) (lf 8523735147) (lf 8523735147)) (lf 783720896249823267))) (node (node (node (lf 3154255887) (lf 819747501627588636) (lf 3154255887) (lf 3154255887)) (node (lf 97318390276241) (lf 139652204838996) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 8781280757807751200776) (lf 1761367) (lf 1761367)) (node (lf 70927023792239) (lf 9445795929609149972560) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 5838725143) (lf 7527091324072197799966) (lf 5838725143) (lf 5838725143)) (node (lf 106115288703145) (lf 698140415144149006) (lf 106115288703145) (lf 106115288703145)) (node (lf 794719) (lf 8707745985290935238668) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 6510092305) (lf 13691584588) (lf 6510092305) (lf 6510092305)) (node (lf 17114325167) (lf 108862658011172) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 891809493309325334) (lf 16577798375) (lf 16577798375)) (lf 3440987)) (node (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 108864805494852) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 1062958375522631728) (lf 16577880275) (lf 16577880275)) (lf 6641539514444890226704)))) (node (node (node (node (lf 1351829) (lf 8264925050528321617936) (lf 1351829) (lf 1351829)) (node (lf 6936768500368374268044) (lf 7527136373262611120182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 129755660902508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13798700558169410289718) (lf 1153030368607076408) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1140957193) (lf 7822230220953321111580) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 1130500272620437512) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745097) (lf 8781388844198808289288) (lf 1745097) (lf 1745097)) (lf 141304359002337)) (node (node (lf 466953) (lf 139648580960286) (lf 466953) (lf 466953)) (node (lf 2056371) (lf 1130494775867523092) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 1062958373240930318) (lf 15101305041) (lf 15101305041)) (lf 3506485)) (node (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512800755778) (lf 1130531060959739942) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1049465172316979368) (lf 9445804904922567524374) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 9371810759746200797200) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524510351) (lf 112163071557696) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223433) (lf 1130538760359821392) (lf 6510223433) (lf 6510223433)) (node (lf 2007273) (lf 1062958376864809028) (lf 2007273) (lf 2007273))) (node (node (lf 97316510998665) (lf 7896125283639350624284) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258023) (lf 1130537656016338952) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 936857583271673864) (lf 1827019) (lf 1827019)) (lf 3482023)) (node (node (lf 990895282651873428) (lf 900818892795478068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 1153059503249293332) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 101716705222823) (lf 117659287601196) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 1130517867491098672) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 1062958374717325348) (lf 139104127639757) (lf 139104127639757)) (lf 3359103))) (node (node (node (lf 13758505101) (lf 6641539521041959993372) (lf 13758505101) (lf 13758505101)) (node (lf 35737416605713) (lf 123158724870216) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 1153059509154873452) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 1107999870830952528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46731190509587) (lf 1144006674933071902) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 138001997987852) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 8781289767206029213708) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 532511) (lf 1008911880922333248) (lf 532511) (lf 532511)) (node (lf 8523341879) (lf 1071941933532561430) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1071965572898340884) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 6789194545579406164104) (lf 109962840309806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15638077641) (lf 1130517868027969592) (lf 15638077641) (lf 15638077641)) (node (lf 140203773452463) (lf 7231952435987167510576) (lf 140203773452463) (lf 140203773452463)) (lf 756690508969115664))) (node (node (node (lf 95668115996815) (lf 954855490448949276) (lf 95668115996815) (lf 95668115996815)) (node (lf 864788446912544936) (lf 138553498501216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1540295949585891350) (lf 6789068426640514777096) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 115457138711704186634616894)) (node (node (lf 47832447049751) (lf 7527136360068471586846) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992488) (lf 828747553117241358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523604055) (lf 1107994369380499468) (lf 8523604055) (lf 8523604055)) (lf 3375405)) (node (node (lf 417827) (lf 14362673238) (lf 417827) (lf 417827)) (node (lf 70922862534705) (lf 1130533259848810532) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911047) (lf 8781478923887937257494) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 59926403915789) (lf 100067638165556) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1044942876092203076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 9445669811227397324848) (lf 2007157) (lf 2007157)) (lf 783718703803252752)))) (node (node (node (node (lf 1006706695) (lf 7379508356586416799760) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436432399) (lf 134153707413620) (lf 5436432399) (lf 5436432399)) (node (lf 17114783959) (lf 9002947957855609290808) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 7822239228152575868956) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 1130511267736879112) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 7674638242969750470664) (lf 761883) (lf 761883)) (lf 141304358772929)) (node (node (lf 253979) (lf 918828893258481708) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 882790749048438804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 9076861011850404134926) (lf 843877) (lf 843877)) (lf 3473719)) (node (node (lf 88859811120685952352403462) (lf 8265006130714777223212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295834821) (lf 1130534359494672422) (lf 14295834821) (lf 14295834821)) (node (lf 15906726091) (lf 891809494248849444) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 24740957888523) (lf 7822338300747308433424) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971407) (lf 9371900858127027437632) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724066449) (lf 1071984265065775208) (lf 114912724066449) (lf 114912724066449)) (node (lf 1908921) (lf 1153030369412382788) (lf 1908921) (lf 1908921))) (node (node (lf 792713258540826760) (lf 116558702215196) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669491) (lf 698136016963354636) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 1098987169857306632) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 2080563215) (lf 12080971828) (lf 2080563215) (lf 2080563215)) (node (lf 16980091061) (lf 792718756635082774) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 7231952420594004721684) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 128105521160359) (lf 7084360467899201519662) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 1130533260654116912) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127393965) (lf 8781587017975575740452) (lf 139104127393965) (lf 139104127393965)) (lf 3473791))) (node (node (node (lf 11611119757) (lf 7895918118056491204636) (lf 11611119757) (lf 11611119757)) (node (lf 1369129474381414416) (lf 117661435084876) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916741) (lf 1153059509289091182) (lf 14295916741) (lf 14295916741)) (node (lf 114852565098911132447113276) (lf 1108013064970485864) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46732801187861) (lf 94568603549726) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 1130531059214909452) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 891802895568371724) (lf 15101304989) (lf 15101304989)) (lf 3490079)) (node (node (lf 237585) (lf 918844286421270600) (lf 237585) (lf 237585)) (node (lf 12953575607) (lf 747687708499165220) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 8781587009179482718228) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 8560118009301034123400) (lf 9298077843139431333934) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 1130533261190987832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654017663150) (lf 8781478938181588418608) (lf 139654017663150) (lf 139654017663150)) (lf 7084252365015470014480))) (node (node (node (lf 11678236815) (lf 6641602571436743295004) (lf 11678236815) (lf 11678236815)) (node (lf 1466419) (lf 129752774959212) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 8559955857719852957704) (lf 14967038103) (lf 14967038103)) (lf 9445881521099734106334)) (node (node (lf 14362787991) (lf 105563719991326) (lf 14362787991) (lf 14362787991)) (node (lf 94905178124558540946620442) (lf 1130517865209397262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 9076861010750892507148) (lf 8523603999) (lf 8523603999)) (lf 3522861)) (node (node (lf 1315106070263537698) (lf 16912810108) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 141300197695665) (lf 1107975678689460260) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 8707745990788493377558) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 90673421238057828838834188) (lf 105565196386356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1071964473856475204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662517) (lf 9445804919216218685488) (lf 16443662517) (lf 16443662517)) (lf 954855489643642896))))))
set_option maxRecDepth 524288 in
private def p25664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37042b1853b0bce161c3c387a50dd61e746df86c3075a11bc24186171ada0abc15c8ebf1b351b0e1d886c29b7f15fc2bb8d9b1b7e1e8e0b98f628ecb12ac3b287a30edd3ed601180211b3635b47d9c2c31d7d3ec62b28f709f5f14f42b085889b4b325408b8da49ef715f47bd467d8b3a19f23bacc951b7a093c2c181db03c218cc31c82ed1b8236cc2bf8fa51b7a370c2b1853b0b0e1dd47c0c4831f011dd6361802101fe35b2361c78f0eea1b0c7d6c0a3005d3d4e3628f530b113eae7a986c49f5315c47d2446388c6131a7d3c48907593e961d883aa9f4715b42cb47938f4e1e4a365c7a50d953e860fa854107ea3e427cfc5030a391c963dc872505fd3dc60b98f709f3b152c7be4f9b8a6617727bbc457127536f67bb8c951b7a36cc7ccc571079e0eaa7cbc4e302693e5629585dc8e0f1c1c3754f779eee36f27c9c2b103393dde08b8f769e8b05cc7a24f918b3616d273dc59b1cf53e3e2b883cb1eb93e3611c8eee9f170af418f4f898ade0f2c7784237846e080c0f64f878c3214d27c2c3c30b2d1e0e3d387830a4d3e0e3d2879c9f03042c6b64f7f82e6008c7a2c56b1e893df62ce85c49ef70b140d54399871a0e627bcc59d0bb93dde31f8da49e7307ac18f473b9e721cea7bac5711ee70f2c1d54ef78ae63bda7b8c22503353dbe111807e9edb08ec7774f6b839e00e27b4c7870b113d9e1b8850b02913d7e7af86f49ecb12dc209447f8a72162a23ec47f08fa131a7b1c22703353d8615c82ac9ebf1cbc3c885869e2f1dd4361479f82e23c5a156c17305591b360b98225033601cc377879f0d993d7624183ac855b1594014819c81cf061407382a9855a0c0c1544f5b864a0c84191899293073d6c348868f13053d6e4bd868d12f93bce3108ef28b97158c29d85e70b0a1e1c3d2879d0c29171e2e5852b0b8d3d6618483010d2e1a127abc7b10df71e6c37d46ff8e6e1bfa160c1e50469052e18383010a0a052a15fc2c1057e0c7a7aac36906da06b2742c2350c8e3a127a9c72f0f2105f60b881f702f93d460aa816b12253d3e2be81ac88030d842004f4d82d2055447f47c385ea0e22396c7c305fe1cdc3964f4b85761ef438ec7a30e393d260aa816b02d223f27a3c15f02d222b209cc12102713c160b58f048cfb19f42ec4f45856606727a1c5790a693d062f086bc9e7f11f42284f3d837a3cee2bc81a88dc700bc3718f398f4e1afa3c5c78b0e171e7c3854f378b12066c79ac5e10f0d1c1e3d287069e670ee45514f3183ce090a797cbe505222cc2796c7af0eb31e8c3ac4f2b8a6a19342f784c69e3f3c7c784c15f1e113ca61a6837c8cb30c9432c4f27871a0e5a792c2b312893c8e517815712093c860b8817c8cb3191432c4f1f90663c760b087e699cb025c05280a319c93c6e088810b022e348a2f5c64d0bd53c661c6853d07660e5a2f5c5eb098d3c5e148853f02fd3c560a4837106da177a789c50b06e21a12788c3650c96186434e86829e1f0cbc2d8865c8293048c0a446698c960d94281869f0d0615d419c84dd0cd23c362ce838a893b140c786440183ce098c12443fb87f612742004f0d8c961a7c785c3650d093c260aa88629e0f291453c868d14ed3c160af816911553c0e27286688717192433386690bd2154c29a4005800a0fbc026438987160c041c446b1800e1ac43574f018b460f9a77fc7b70eed3a761318e9c9dfb0dbc3434efb8a9e0e9277cc551036a165a77bc2c3037e06aa77ac53f02f93bce1b586809de312041d64eef8ae606ec0d44eed8ac21632775c28305a11c8e77287228d0f192c3434ee9878a0eaa585cee70b152c265858b09098d3b9e77287888e7f1dd439f4ee58f4e1b8a771c483078a0ea21e3c3c71dc315c41d546e989060f141d646b38d661ba276fc045008e222276ec5771db715fc1224ed99d5e2bd276bc4271d131adc36e47539d121d4a76ac59d0bb13b4e2b18eb49da3192c0d685790afa1a1a767c57f07553b362be81aa8dab137c36a4ecb8afe0eba75dc1211d753b2619b83869d8f1cf4364c79f0d913ae60908eb88e9f1ee43a747958f3e1e52762c4db08293b0e32486689d831e9c39d4ebf8afe06aa001c0030a8216d41cb87950f3e1cf23b0c7b90ec13a9e75387608d6f1adc3a946f98f5a1be23b4c77f0ed11ad635a87649d7b1da43bf87209d5b04847564ebb89ce3ae619b81389d6f1cfc3ba86e69cf3139c73c4e7b8a4e39ec39c4ead89d23ab2340c64b0d013ad6001853d072e3ace2c58eb18e761e9c3c44eaf824601e2756c34502713aae7508ea98b3a170a389c7130f461eba753c7b90e1d3a960f382449d4714c429985d89d4314a429585d89d3f1edc3d44e9d866a0e0274dc06102713a660f3821c9d1719147454e8d86963a32368c7ad0da13a5e748837c8303060419d82168e231eb43884e95889e1172749c44f08e93a463d587329d1f05840b487e09d1b0a0415d4e8b89ae196a3c0c6e10bc31e9437545df8bbe14bc2f047358f860df435dc6bb0e691ab635687810a4d3a1674286789d131e6c3df4e87846a3a163df87038f361c0a380c7b90e013a0e091814a8f571eb43d546d98f721b62740c7c10dbf1dfc36f47b78f721eda73fc2ef1cfb0ccc1c04e7b8f4a1e0273cc12100ca1b561a081388d731ae436a4137824204da73bc3e5082516a62d48319098d) (q (ReplayFast.packedGroup 6 0x74c738853f0442073c71580b112c2002c7368d670f3e1b9c39f8f2707d2111279ac0351d8f02c46d580388443157c2b282211ba536d629f858a9b570f34732496180123a3467f471b8aca258220ec71b0575105e20b84af0839369612085790359368e1208f3a88cf0da4169446388ce118a684c5fd0a69081e10385a18b4207b21eac1eb0a6904ae29785c0800b00141ea8da302561abc1d88d090459368e1e683dd1b6936661b183869ad715b47bc4d358a8200ec0fa804f1d8e3c9a685c3ed1e310f561e683d48127024c01d83ef1f2534263c48ec11eb2002466f4d079d46189a681c4dd0cc50af615e80fe9a0300a47a74cd38aee0eba5b7c53d1f790f561ea8daa92c33cd47d348d39d8220ee3c4822c8f730dc42c6c50b1d0504ae1e68004809b1e3c1164005800a16340268d0311a606f4669404d8b1a01340e0803900121e943dc86ae809b16343d286af1076003c004800b007202046da8dab19be3d641f7803b0e7a1b24095804c907700142c6883b0f4a06f44b0483b8f4a35aa40fc54507311636002883b16de207c3d0858c903f07543d0881e96df2dbc1d48d0a99a704346834b6f99a6234e1d4883b000a16366b58b6f0b1a234a669c3a91076001466986af1ad6024c6da8d991f62367c2b2813f19be00ec3664cd3875200140e7881e92c304346d148d392c203bc4694b6f92c203c44a247b9818a3db43dc481f903e368a41dc83b0c7e0ea46d183a9000a207a41dc3a910752dae25b851c90771abc0078fc0903f04346b54609866e04da2c7c363028916361b481448843139c09a441f83721eb2116c58f0a3e1632115c505028d04ae66f81271a6904a60e085730b2d039e5b68b71098d033e1f78f26819b152c2cb4005800a002c00780fd01fe0da474184b5095a141424d863708d90016004800f0d5e039c7e183a901fa03fc01c8369000a36946da8cdf1b5636ec7ac85631d821e242c64005810204f40058009001e1abc0028cd31a1234041f78e83095a12dc0938135082a22c2002c41f084236d45b58b6f19be36ac69a8d9900760e347ac8173004e1ce439e80070d961b2406780cd000a01cc0958129045608b43ce40e78752342c1d486af001e002407f8fc30062002c6da8cdf1b5634d4044803b07de3d6439e86c9009a036406d881f10760b9430480e69e6b3cd47b84fc387523f066da83b31b553ede7b8853d0f123b041cc4fb19b6a342c6cc8d9f0aca3e9c2f087871ee200546d54fa7804e3ec27cbc56503353dc629e85889eb30fbc78c4f378b2a18bc31b8f138bea14d2787c56d0b2e1a6c7504f0b86d23c0e2828e829deb1a9c1c44ecd89be0cf409c4e9b86d23a0a746c3ef0a7a3acc78c4c9589be04d23dcc4231b711eb611d8f3a8f4f14e42c347a58afe0eb23d0c57107591b3601386cc8f37159479b4397871a0e5a3ccc5651d991e160918c948b53193c2d4477f80463dc23bec1711de91dce3228f0e8cd319a424e477189ce3a6a32fc6450cbd05ee0b8817a82ff05c40bf412d823a04b21c9c38d07250e561c6839487370e341cd473785b23a320a0c11f0281067e0b9819e832f05cc0cb419b82e6066a0ccc173033119d632386748cf7191c33d46778c8e19da32dc6450cb51976322865c8cf3191c33c46d78e6e1b5a367c7370d9d1cae3bf872a8ebb1dfc3be474b8efe1d72397c77f0e951b1639786c48e931e6c3a447438f361d0a394c7ad0e511aae3d686aa8e8f1eb43a3476b8f721daa38cc7b90e311dbe3cc87a08d8f1e9c36340078f4a001a293c7850a4d12ae3b784aa8edb1dc4255476b8ed612aa395c77309551ca63b684aa85ff1cac17f47278e520bfa355c72705fd001e35580069df304847cb4e9d8aee0e9a0bec54302f93a2e2818f589b8719247814dbf86c23a726dec64b1e1536ce2b98ef88dab048436a45f58c9a17d233fc64b0cfd1a0e32586828d0b192c3424133824204ca09ac121026904ee090813a8ccf192433346658c921992331c6490cc5051e0918146828b048c0a2466b8c9219aa6d6c3311d15366e2bd8fa68d87192c78946af9b661b0c6d086ae8d870f34361419d8aca05cc6df819c844306e411c81a88437086c18282208d5f1b0c3578db31adb15fc1e683aa8d5f35b43578d9a8f3b12ac17f8fb70ee51abe3618db31b7a15947dd8dc3057236b47af82ac8a4b1e243c387a70f4a1abc3ce80070a4a185a7dfc57707553ef62b18dbf1ec13eee1e687909f7316742e04fb78efe1caa7dac5790bb136b63618dbd0a7a003c6d64397808e0e5a7c9c12700993e0605880789e6f05cc1138f369e8b14ec2c24efd8a0e3bf2778c5750b3a14d2766cf451b7f3cd42c54da5859a3b3269bc62d071132567aa81448d8732546de86c3076e36b400c8d368f1b179c30b87a10f321e342c34d378d8636cc1d88d371b43120c1d44d37992a34dc0838d6c8f2315ec77847578f5a1d5a3bac5eb0deb114426346c3992a36cc7c08db30d86368464a8da50dea008c7da81b71b351bd66d28dbd0eea35b43c88dc30ac636f407f82af0586366c0b986f503391e463ba8d6d1b4a0b1c07f46f58dea1cbc3c8858b0a7636fa7b1c17303393d3e0b985651f2508de2d082369b83025c0174dbf8c7237023bac10b1929020e041802e8dd70b347a746c3992a36f43ba8db31b4a18cc31c8fb51b86) (ReplayFast.packedGroup 6 0x29ec2ef88c91fc21dac0248cd685ff123c2208fe303fe0ccc37f874d0b8e0bc41c48385016a02ec1b183651d72177c4ba82ff136a27942d88a0485ff0bfc2698645160a16c44cc89b707c613ec5364b0589a6191417f83e309f628144e589e714db113c3b28744940b174c68e8cfd00e23f9a4bac917137a27c4465807119a91dae2e989ee8e9b0ccc396c6050ccd07fe0ff83390d4a1374333863907120e1405d827306c63ae47f646038c06199a387c72d0cf51bfe13586d386c20e1a230c36104910fde23084c683ff3f8c2208ff507ee07fc5118a0914ca299c14086a71ffe1bfc369870f0ec2125452e8745091e297a3a2c4fb0c26113c23846ff8bf6125452e46d3864e3fec14d88b901a219de26f860883ff0fdc7fa84410b8e3f8c1f181ff1456284c53d8281064e19dc46484df066e04e409b80af01760344369870f0d4e0c9c53d838707120d841b182d713de177c48a82990ba601c468881f31a391b4e1ab86470d4e0e1c1b0836313de24540f2811f0e4919de221842f024a1b4c24a8a6c88ab184c33b41ff87c60fdc7fa842f0c8a134c2d8832f03fe285427d86ff1132047402483fd0e8a1d343a4876b0dae1ec4096865f08aa125450546ff9fea0fdc0ff85b109a60f8c22085c7085e137c19b8139007a02bc05d83fd0e921ec43b98689070e0d841b18fe511d507fe1f184410b8e110c21781ff0da60f8c37f832f0b62134c02483fd0e9a1b5c06c812c8dff125445f42ff823a047c43141ff865e16c42698645085e137c19b8139007a02bc05d83fd0e9a1d2439786ff0f62197c3b98689070e0e241a483610bbe0bfc17e828f03fd0bfe4ba81e505fe07f46258229160925d617a893087ef3fdc1b285030d3e1a0c306849d0aea3fd422085c71fc6110c217861f074e125475383f714da16c47ee8e1105ea25d21fbc3e3099e1b4c50288991426283c1c8811d0c8a16c427a844f0eda0fda369c4cf064e1b4c2d885fb0cbe1ec43d987490d720fdc800839111651b4e2678a5911920e4402490010da60fe27eec44306ca140c34f8683093a15d41d382d7071202d4139826b1e0625fc46a8fdd0b62345a800c327099e012406f812c9d4f288c45c8a0914ca297c14084f51ffe29742fd844f1ff63a9c2384fff85ae0e24139896e9ffb01d47814ffb865a036414d4ff984e60e227fbc69f06ca137c19b813901760e1a7fac9250f8709cc35387c29fe701d41244ff19d423e8a369c7490da53fbe3b487c09fdb21e40a688d49fd7016409c4fe98a66170273ec35f05c639f27f1cfe305d63bd27f3c8df0092218a7f2c5df142a27144c88a1300e2174c2d88d1c9fc70d7c05a82731e06235405d8eb904e6053443c4fe180e227ba7efc55103213ae626f8eb899ab01242d88cd49fbb01c44984fdb89be04e27ecc5490f153e162a78f848f3b113c3ce4fd78f16026437147278a7e1afc35e8ee50bc21df40bf8f97064e07943934fd581321b8c6e94fd18a1205227e7cda5048203e403f47278aca008c7cb8f6305020d4c11a87030e4d3f261f48d669ccb140c3414027804e39942bb8fbf09220eba7d9c0c90ff9207e22b881e9f3715942c54f538e4a1bdc0fe4e75851203a2738c5311f3539b624183ae9c93142474145ed8bda0a1a715c2c3035537ee0178f170f1e3dc26e9c53f0f15013678b804c9b8f1c2c12d4dab8a7e3d4a6c9c5a503d933fe1d7849107552c2e29f856116161e2a041c01f0105009e7e48026999f06c47d940279bf6364c6d58dc719fe39d47158e710ac2009c6678fcf0046374c7328fd11cda3a347248fd389060f043d24fd18afe1ba27e7cdab004e333c6e38dc119fd3f266d58e751c563f247384fcb8ac2026c7a9cf53005d36ae6d58dfb1b2536ae7158e71004e333c1dc8dab1cd9371e7158e71004e333c6e383b7002a39226e3ce2b1ce2004c6e3853f1cea15847e78f531f953f3e7328027199e00840118d931ba63f362418eca9f97009c667802f004e333c7e580a51cd93f2e7328027199e042c7718d929f933c5c3c78eec9f8f0ff43b6c7490ed93f160f8825a8f4715a43d14fc185263f027e1c5491e4d3f062a3817e819f15240674fbd85060b4a715ce2b004e045c6674f93805e3d040cd4f6d817609f27a7c5710b2d38ae31f8e2a9d8f15fc0d44dfb804e042c6674dab9dc639926b3ceb31e4d009e0138f6c8f1707c47904027804e37ec3c58dd30aca39941e68dab0b0e1e1c2f08d67005236846c94dab8a7a3b1a6b3c5650336089c7c944ab88ba1d642554d1f8abe161a3c5cdab1d9e399220fc25b0f1608b2110c529075507163a086b302fd009e73280271ba606e40e280bd079200e20e2c2211a3e39b420f80279b56009c0e280bd016e39b467f8d671c56073c0078e49082e3cd61f7895e9acf002c0898d66838b00e47b58e2b004e002c6b381d3038a39c46e385650f3e14fc58540278442347c013800b1ace0ec479a8e6d017a3dac715800f1c9200346e38549052205fc37085e10072074c73885651e9e066c6c98e65045e1ba42bb8e749f63074c01c4f939f7e39d279acf351edb39c40058d670c7e044c7154f3587663b1e0078e4892c33b943c48586883f374c20f84231ce9088676381d3039e39c4715800f1c9208841d98e6d1cca002c6b38ee30212364a110cf35001e392476381c51b8e))) (q (ReplayFast.packedGroup 6 0x1c1e8298ac516f2026412d87090f263e845b48019162215360918115020e2d948118b38829f0c1c18c821d0f2e414c832814f0a9a1f4c547809910fa1c1c5af487d8f2e053c3e9854d151e0c1c18c821d20ca414c43e88d9035a24640df8b65130f043c59c8f8f16d92466547809911b207845b982c31672008448c802f076e041c5b48019162124662b08539098a12ec25984c11e2e1e3c2c483b10756039a46cc57f16d921f60918919045201fc57847d38a9a053c1838319043a1e5c8329053024605f4372870b20da1f4c03f8a848fa715341838319043a1e5c832905302fa1b943ca870b20da3e840a781230fa601fc57c47d38132414c00c812300fe0c1c18c821d02422bb405f81270fb116d682e80be8a9b053c1838319043a1e5c8329053096612ec26284c10b522b1454085431e421b842f085b50a9a2b242f2c0230f4515362cd8ac50a863c8477287890dc205c4183831510fa2b742b981bf035a2b3c3e98ad1071a236435685e50a6a153457382a50526264246cc56715d23e2456a47d3959e2b140b88307062a00642a78ac1054614d414885e50fa6261435685670ba22ba4312899490fb15842c483b715a22b5400c8fd31582041c56145b5860e0c6410e812320c224620a7c307063208743cb906520a6261c5628543001e166c09081231e421b943ca870b0b6a416482a8abf045221f446c814f04b541560919054930f12cc262800f08360c1c18c821d0f2e41942cd90530246261c2a1817d0dca1e543858fa10b6a4164836905515f141b6114808704b5261e007812316d20fd44c3891f045200c403b8af0a0cb414c5bc854315ca05f4373873f20ca003c00c8ab120d70444596506980fe2c22832cae5098a0484259841b17fe0fd44428f2707364194558800b01b62cb2832c3b5076e306c61883c7187d1e5e1838319043a131409084b30036005c20d879717fe2b9459683f503ea418e09388848f2f12cc262801b0836005c0068307063208743cb906303ea24923cbc017001a006c0c2906503ea1e5c54e8b1f013241a45c48707844e15a4011825b0e0e066a834c01b036204545e6506789020b4a3cbc1f502420fd42a08fa1130e22144c58797044e1cfc793839b01be2c5454381b5076e2ca2832c017001a418e5408ac1024601fc55f842315aa041c56c8ee315854186114807f157d414e830905315c141860f881f516e9417e82f8229044a2e7282fc4c5097612cc2608af3044e2c2282ec12300fd416e5c4822515f13e4e091807f1d5e088c0408f92a0b341641f883ed15a1416656c83f517e5415e0598eaea0ab02cc03b505383e62b120c8c561032141460408eae8323006c568800d002e2a0456083b71f6e115c573855b022a2b3c0d8829f0321413e32785a3098d41367568011206d4036265900c85f3079403782f8a0970da428480f90291109e21386b70ecd0be6129820186b6174c74241fb84020be40fd5049876a329a823c4d10bf6197c7968e94a08b167c1f34f23868a199a23dc47b098d20f641e8f22a0831a6c342501389d2404a81bc4e9206d1dce191825120811cae39587728497187c2838682848f092c1868246a087132c7448772a08307940fe472b87c61caa81fc5030d3640f61b78684a077016c756503989ba140c34b851ca06f0d1409b5035868a3ab42078dc2a06701c42e98234a063016c09a502f8e921b72812c4dd20493a1e2e98e870cf540b619c8ec29f3f13fc1ae86131f3d40ae6cd87a505a1401680287aea0530d7427f867885170a2c392502786ca1a641c2500186c209ac1c046d7865a40042fd86d70f6a4052812c6a51d8517be2f784509fef137c7fb8904a0470b0c07d45f18be20a1a7cfc0f70cf63a040a049058d3e3e7a41ec905107a1a9c0ac8a56907b24140aa883d1ff22592810c2f107093fe617a8ff8a03f1884341501d8dbe1c1280dc1a10489406619b83848d731bf435c812ca02f016c75d50158b62134c32f5013868a3b0a808c4d30ee5403e2fd8fe6a01b0f8c1fe500b8a021472804c6a10e59401e2a98f7ca00b1d6422e50038f821d747ffc4330a213ff619585fb0cb53fee7f784748f670a0c153472b8e561eca7fac37d1d2219727f4c3430d4213743334fe786561c4c32d4fe589be04da7f1c34109be3faa6cac4fd1b293f8675684e9041e3b0a369c33504c61b4a7eec0591d593d5e1f1842a9d4f14b47f44e898f661d742884d9580e20502688c3651a0f1a741c34cd79d1210aa66ac5751a0d312e1af82eb07012c167ab81f88e1f191c30982810e1d29b61af82eb0709281619c86fe92eb0db47fe476b89f60f8c50241ff8a2e1a9c0ff43498ba619e20ffc1ff066a3fac13889751fc6110421786ff0ed60e1c1a48a6d14ce28b44f8891707c601c4582848f14e92c1627e80f71dae0502536c33512ea177c1c4848f02022c140a6863314d92c1608088f111c624442e9861301e218cc6ca4a6d91421d3446180ed0c263652389c7130535281633c8753085525d61b2869f070d07fe35381fe81cb039409b476b86c60e1c05a8f0283ff125428b81fe8e9b174c44842ff8b6223220ffc1ff06661bfc7f18441091e0bfc51189dd14ba297c1a984f505e20e141b28a670ba61d143098fef0cf50bfe0ff83330dfe1d3417f89bb05e20e241c280b501760d8c1b28eb9122a) (q (ReplayFast.packedGroup 6 0x2f0c155863b0c5e0a5c5e48685178e19bc50a45438a960c54260859d1e6e165a1dfc63b0ccd08762b88bb082fb18fc5d5400380062ef456583bf175a006c5b081f700322c640078a9502fa1b9437386c91e2e08745dc8543176a0fc404d83b9009e00040174543952a150c5d8866b8dd220322a1cbb916c205f477287890a86347a10ec01b159600641838319043a2d845de81f716320c1c25983150c6e18ec3358bc305562f2414b8653132520360838b3e877f000c5658bbd077e07dc5b08017163200340888a94877f12cc262838f0836000c5658bbd07ea0c1c18c821d077e003400b8a951632203408a8baa901b203458c829f179a262a406cb19071e12cc2608bc308da261a1dfc4b3098a0e3c20d800315962ef41fa8307063208745b083bf003a221440682a10cd62f0c4d886530c7a2f22442cb6107ea15040be891f0dce078439f8f2707623b845d8480d87ea150409080e908a60e6c3a086b302f90efe09088850016049c58c400380060efc60b47c781420fbc40643d1824620f21dfc003060e0c6410e819117f60efc556800d20a612cc262841b15c20f442f28b07010e3efc01983c9101a0fbc61645e582463efc019807887a3000c1df8aad001a2dd4829819117f62b846268fd907a21b9438585e518760ecc616906d20ae2c1a2f2c003077e2ab40068b7515c231347d483d182462c2c61d83cf10790efe001819117f62b841df8b75002e0f4461d83b71336305c3e38c4d1f5e26ac3c3857f0bc217945cc47c7a0ba09043e38b98935715847468ee91859266e001819117f62b841df8b75002e0f4461d83b70a7a2c1c04186bf0d7a3c5c76085e10f1e3d647d38c2d173216242b18c51182e12041e287a487a32cac0838b531f1e305a1dfc3d118760efc60b43d19fb21b9c78b8099076e020c0178b0b160e008c626905d04822e621dfcfd90dce1cfc7d480cf078e30b20c8c00f00322ab40a8c1111655034e09089ab01b62212020c03b010e013a001c30706320874001804101a607d426284b3077e054420c8aa507e202840c8415180820c1c18c821d0006034c0fa84c509660f441c783f50836048c46e8121110a0c1c187815302a226b44cd8be18a360e1a1e8c307063208740018041077e2a741e887079f7e2a821dfc0d303ea0484007800b077e2c7c04e81270fb200c443443bf89661314007841b03ea1c1a0a7c12120c5034e540800f001a002c5689053158a034c56e863715822b14568830709660c542608ae7055611b40a740d38efa1b9c39f8d0b15b20f64026cfbf15a90106001804115aa15dc0698add0a720efc0268ee507561e241d8822c877f15dc00d83bf132b15dc77443bf95a20edc29c8ad91a163b043c485890ac60ebc2408ae881a7000c0208ad50aee3dca026d0531e422b12020c003060e0c6410e80d30082013404c81f518260efc376870904b6088c4ca80191642417457d8fa7171a041c08a8579035a2d1c5b2c2c317a1265626284b308361c1c5f643bf8a72131425d84b309823b04772817d01ce006c5f683f5076e3c9a026c1f5098a12cc091857707560ec41df841b009a265403f82410e0e2fdc3e38b88932b07d457c870787ea26ba026c0990e0e2fdc02680828083034c04c81f500560c1c18c821d098a12cc20c899507e24164614801b0d5e05c46e986e10dca1c2c12d822320ba030c57e801f0081265626284b3083202640fa802b060e0c6410e81908f8f008c2b28f9287870ec41dc8fbf18250646064880c81a7000c0c88b6507860ec47df89948083048440687d90f8e0fc482c80410032001c0698b248787150c3c586e50d9202640fa8fd70002013c1f89059181e0f0c7df4b65878e265618381f506320874187863b0c7e30941c1899517a12cbe7df8c0e932b0ddc4d0419183ea0c1c18c821d032226545b2801b002e06140e58637165d2f3609080d911092cbe25984c508360c1c09084c10cd611b45e6898b110a26c44d585fb01be2cba5e6c3f5179a300c58f829513212d960158b578c7e075a57bcf270e7600ba4cac1f5060e0c6410e8924930f115c4d5419183ea0c1c18c821d124a06d40c847978246090403f4191930e06440da81bf16c90646001856d01320c1c18c821d1b4606ac0c8801b1fbe36cc17383b115ee2f34383c3f51a69064631f8b64829f115c14b898c80070c64187814f0492088c183821d0246000c0c887070f2e2a04007800d15a2414c562854104b63c8446ccee50e111e5e0fa825b0e121e4c7728fa102fa1e5c00d800f151d1e5e54e800d16d11c1e26284b315ca2ac40fa800f08362ffc1fa891f00622032001c319061e053c12282230006414c38385431e421b94385825b06320c3c828824880070c64187814f048a0924183821d098a12cc091801b0836000c0c8c08100f1000e00b801b0446048c001879703221f4c0fa825b0e121e4c7d08b1f020e045443ecb4320462f320c8c01b005e1afc3608ec10e16096c0fa8ad11582207c57381910c6e2b723cbc22315ca2ffc0fa83f5123e06d461f83b7083d000e00d87970042006c091887d000603f407d88d905862466590811517a1236601084830007166c5618b4303ea0fd4001487d80422cb460d8b57022a333c5f0479787621f4c3cb8ecf18351f4e1d88ecf15a91e5e0fa825b0e121e4c7d08ecf17d9) (ReplayFast.packedGroup 6 0xc1c18783808b6b102c00e880d0b6a4174183830f1075203682e801d017e261a383c01d06320c3c21f8707049220344358987903220cc4c2c251101d21ae00e880d06320c3c12483071077206482f8573035206fc1c0482380061f461df85c68f9f0f1c5504707887e3aba2ccc78103350efe18384b3077d150e2ec8695203d102e06a840b132a304a205c62f0006167425d830f02e218ec34141718ada176206ac00306320c1c0b880d50816166400d82170a8516661d88fbf15420edc44b440b81aa05c41d8870702e203541d883b9165d03560b880d50816006c292c525076e0ee45f94525954a0ecc54e440b81aa05c400e812308162a045588a8f154a07c46e980a10dca1c2c836825b150a088c064807688170edc1dc888517e62b6461886af181e07c46e986e50e16096c1138b911fa62d2c00c8107164903560b883b1003a000c18c83070a4a085c41183b701aa2b4456a8019130d03562cc80d517fe006483540d58cd603545b487cf15f103563358307062a15542058019074a11a415580d516222bb43e7c1f11ba6236483640d586320c3c33582490b06048406a81f115e208a4360804901b22702360c6c110d5035604c883b0d8e3b946e98af10076007c114804b0f9e1f444c280d50d6120ee04c8709020e41b412d8aef1fa6417a2ccc4c5097612cc26080e70b32306a411c525003a2a045588a8f0b33158429f89611ba514960b883b10b322a045588561154219ac5428017150e00ec00d8a9d0a7a0e343c88ee307520eac55c8a8b08de15fc01280cb1522161c15c85248b33006c1d8801d076e2fb42cc866b86320c3c091807f1db60eaa2ccc017163e2ffc18c8121061e092457c8229126222440c280d9138905c600e85990cd6263441d8993107616640b88319061e048c1e28823075615fc122807f017d266e00f80210dd22bba4c9c0990036048c60d8bed1f5e1e3c78b802f0046008400b88b1971a2d1c59080fb022a2d9241dc1710cd616644ca883a912f26545f645438aaa150a335c171003a16642c1866b14060f144b286c19d9e076a335cac50a7e2b544ca8ae51046158404085891f56225a0b8c01d0b3222143608ad5131a2b1429f88971e2e1e3c2c4855f0ac619ac0b846c1932622c426284b31326006c20a80030aae166400e8885135616742e281ef0306266c360870b003a200412d80c31597088c82e49ab803a166444289ab1325283610e8b42932700742cc88851406264c00e859914061abc5068b790ac23a345b483c107a1283600e86af0b322214501899b0d7e3b047ac8b6907823efa501c583098a12ec25984c101ce3f545858023003e008460d8b8d15f62d1c6d18da505860782458c583098a12cc00d841507be2fb4607812107de257c4588185002e280c06c8b209357264c00d8017141a2ffc58f8eed0f123b04083821d1355283656587891d8228347ac8107043a2d2a565cfaf1ee2157c2b1866b18b5283600d8017164a3d6458f49ab96722d2c00d8f591685266e041802f0046008410e8b3b0f2e2bba4c9c1f11ba63f54372801f00421c2c12d8223043a41745774897805e008444b498d95aa005c4c3cac1020e225e10e8ac2910b029c04c8ad89077005c0888b2090473abc1e2801d06320c1c1878315049220343fd881320be15fc0d687a50dd2120416981b105d2085c4168251101520360468099157d1666550801d0b322a7454084c509662034552841507de02840648840901b048c1e2883c8cd712041d745999502007400d8a8f1ba63b9441d454388163df20b8cae916fe3f545858023003e316c5d287971619040e2ce8f42803b05c45dc801d00060c6418381030a862a541db83b9175a2ed45d8801b0032102c10b8b190cd6159e29785c48a87002c58c8bb1043a041459f421d8246120c07e410382e22ee42cc8acb098a04842598103001e00340058543175a2d8458c8bb5082a3d641f787410d6605fc06c8875006a22c2081c171177216645658a950206370410e85671755166629e853f175a006c5b045678ace18cc5e345679e2e1e3c1cbc5630b15087678b878f0d7e3b94760821d175a14f47ac8bb50b1615845e089951761087600d801916c21e7c58c41038246008c0108bb1170a2cfc2bf8fd30dd2120c08182cd175a2ed45e383ef1da500760b88bb91596000c18c8307024614dc29485550aae154c5d6821716c22f0c2b38a95003a0edc1cb845307321d0436286b31f822eac04b802f0046008410e439797722a541db8b61024216641cb86e71cea05fa1cbc1211e2e1cfc0678f27176a0e5c017802117621ba459f4397872e01144344599952a048c0f081db2046042c59f456797862d845d68307024212cc18a84c100162c6423682ab08ae0a5c49d8897131a00c402188228a87048c1ec883c877f18dc1df45278a5e172210ecb3f20462e120b8c21d101a2eb41c680030a960c6418383150982221400b821716c205c42a485431782261c31b85970c5e18fc79b8bc3178e2eac2cc85e70ace3f0435985268a87152c26284b30b3a150c2e283d70829221600188850a86261e1e58bb0910b20345e08b19175a0c1c25d830f09660c5426086370c7618bc31f8bc308da2f243428bc717560a9c22b866f052a2832406c003003600641e9821d0a862f0458c8b61060e12ec18783150c6e)))) (q (q (ReplayFast.packedGroup 6 0xe541df8f590e7a1d0436486b31ba62bc40498b10877f003409080d301ae24721cac3b301a6249204ac00300821314259803f001e105406f85790356025400e803306320c1c5fb83ef001a002c10b8b73165207c40a740958af2167425d830f012900ce02080df0af2000c2ce84c5096600fc007841509760c3c1ca81ab00662b7404ac54b0a861702019c01d0082037c1ca8da3007e00340078ad107662afc04a800f15a2002c56080331ef62ba42b18fb708ae18e4573403380162b045628307062a2b3c1518291126e00cc3fc4395807e01040078ad10246070456e83b3006a20f206fc01d007e010406f81b308160efc262801d007e0104259800f082a0e5406f8307063206cc10b83dd0a42102e2bf803507550f7656c8bf3186230a43578fd90ac214f44b040df872a1314259803f0082003c20a801d06320c1c09083dd01be2b64614840b1d8e088c00682170d5e374c434891f0dca01146e3440b981e037e01f800d003a00fc020839507ba1314259800f082a0c641838217001617942bf8ec70446037c050840b0f8e00cc1d5440b97ee2da420588d91ba5037e56e8ad10766037a2f2c4c509661054290cad517da0fbc3e38033134a0ecc60943dd801a35b41df40df82422b1456e8ae5158215242b08fb71f5e1e2477283cd02fe037c43943d795b207c435740d381a62b421cac03f07ba01042b9803f0382033400140c381ba411a020c04101aa01047578041003a00fc06183070632085c1ca85e5077f131425d84b309822b540f880e6872b048400585e500622c840288ad480830c640618041007e0074001830f04860efc1ca905f1ad60f5c2908dd30dce1cfc0078f5920b51486580822517290f5e5af822515e10e56020801d077e0284187831904860e5401f43bf861e0c641218041007e00745648abf012a08941ca439f8d2a199a1cac4c50966003c20a8395102a1fdc218803510250e560198031125a10c4497417b90721f84024880a81af00d401987d70ffa01243fa40d586320c3c3e940d383e22da2061c00d007d010601f800d01862b6400e8eaf15fa021c02040c395b200fc00e8319060e085c35781f10242002c0188b2500a3049c434404197222b6401f801d06320c1c187824315fa089400682170d5e07c4402403f87ae030c607803f018601045f683ef15a9010601f8041086200741eb888507d203540618c130006131418c8307097612cc260801b042e3e7456a80e7183607c402887090e1a1b1c7728f1702f600bc000804b01b20064590403f807e01060618aa0807f000c00e80d507ae030c609854b098a0c6418384bb09661304442803f076a2b545f6801900362c8410b80e703e201040288c1b0b3a0efc2e14051824641b412d8f6f15f5010638486c71dca014406c817a807f030c56a801d018601042da8bed007e0104183831902f2085c06180d7134a00641cf80d31641035e183831902f2085c061812100320e741d18883134e036c59040418186131425d84b30982039c01f801d07ae221400180d50186304c26284b3003610541ca81b5171a008c01786bf0d7a1b1c2f080410f46035a1cac121123e21d400b818b1642036449c40d7836a035c0c18f9c81af131418c84bb061e12cc2608123048a41a201fc3950d7a178435f801d03e20f5c00180d50186304c3838ec103e207bc262812109662db400d841517da3e741c68f27183614843d18b8d002e06d45908875007e035a383c01d07ae221406a80c3182613142598023171a2db400d81b5082a3eca1cac01d03e203540618c13072a008c0108b8d16da2d1c77b801712310e5600e83d7110a00ba06bcec10d62035c1ca40c381aa030c7ba8aa90efe00645948fd30e0d1dfe00e80d501863dd456e8aa907ae30a45fb85b516e6005c5948ecb09061c1e0838b4e8ddf17f433345b5876a0f0a205cfc516d1030e7ba80c287873f6475b80ce81870f5c06a801d06320c1c56e8aa918522e5404c8023081630fc2da8bf70036085c5b981db03e21fd406183c31fae147c7c945b5804602641f783b5005e1afc35e8ec10bc23c9c28f877f03362b2c580440b8046026411387a30dde1bcc3858f1704b600bc0f883b516e6006c5fb43d781aa007420583d715ba30fc55485b50e0e208c5ca80230f461bb47728019002e2fdc7ec8b72904715fc00c801717ee2dcc7ec86e71e2e208c58083c50cd5208e7d280828e0f16d406a83d71552007456e8099081630fc18c8307061e0f143358249160208a4383801b042e2dcc0f880bf10091c1e00e80d507ae2aa42da840b078a19ac56e8b01187e2ca45fb87071d9e2e52383c38d0076007c0b987a30dda1ac477180cb169d16d606a8c1307af0c1c18c85b5042e102c00e830f0e0e092441d83d7104636cc82f892c9077102c00e8707060e0c642da821700060ec46d9905f061e09242a583150c7e208c2cb85710ade18ec168818b07062f44495892705b224a2411c307063216d4406c183042d1f4e122905c8f9f152c18384b30b2e14bc31b863b0cce1702383c307063216d410b840b06320c3c091807f048a0f5c6d945b5803a1f3c051840b00061f3c41187070a96007418c830f024616d412282490ae636cc1e38597037e203431d8eaf088220f409081230fa62db40f8883b133e22040a988da90770dd41bd8be8901b) (q (ReplayFast.packedGroup 6 0x23c0098011085e00ac001812101f63c641f480c700ce07bc0a786bf1e2e3b943c7877d1f5e3dc45888563103e039a0a7c02f003e044457640fb82461d0476086c50f1200bc7b8801f0042158c5778b0d059a03ea08dc0dd02fd039e5bc8b7f16f6037e2ce85e90aa63d0a028c051011f0204053808f1db1014603b8051005e008c010821d1675014600e80130022005403b8f170f1e037c073802300a1039e78b878f0d7e3b040018b8901122c542ce8577103e3dc45d085630aa62e942f4853481bf2da45af853d1f3501de00e80df1762000c2ce801501ce046c1f4805700ee3b040678bec81cf004c26284bb096613040f7805500ee3b943be80e680ef01dc35f8fac80ef048c011801f171a2bec12080768237004c00880150242048c033808102361afc0178023004222c208dc0031dca046c58f8b690a7e05fc2e282970aa6300a08dcec11642045440f8bd10c72307a06fc01d01be2ec404080a70006048460d8c0f081e0054033801317da07bc5b68faf1dce1df206fc01d0246037c60d811b1f5e1e3c78b802f00422d1c07d82c317a204540088b20823700545f640f3815e3aba06fcbb1171a306c01187a30de63c5c01740d789760c3c18a84c10bea198434140d387d2033e29e8f26819708bc57a4089972a2e747d78b88810718e404140858a963d3a041c63d0ccd01ce18384b30b8e17142a98666800f15d42ee4003982e000c00383c51859000e1838121062a01cc61d808315c2000c044819117f63abc58383d1076e2ab4005800d1ed62cac5ba8bdd0546049c04282910fb90256403804910410226041800300e630ec0038c2d024602f4556883d076e2fec00c8150810701cc61d8123002a2fec0048aad076e20f2039c007185a0f1c60b404f817a00e2003c089009e2dd45fd854901062c1c0038ae100e602040048aad076a007c01786bf1d823b941cc817f002203745954073885e2fec0418b07009e2dd40038ae100e607bc0048aad011e0ed400f80938a921b8c7904083809e2dd40038ae1085e048c0418bbd015a01cc0f7808900ee2fec111823d047215246268b99001215a455680230b323c82044c007002a2b82041c04f000e2b842178319060e093c10c807301562ab4008815080e7131409084b300ce0054209404f800e004c5704007807a001c583804f010602245cc404f80e6013c55683b50125020e039842f098a12cc01e84190242025461d80030036071c5fd83ef10ea005c0414095809e2ab404d8023005e1afc76080731eb2024e00d8bfa80e7013c556809b000e29fc08d8b7500e630ec1dc853f01262e640118fcb005e3f543934093800e2c1c01e8089800608e482e407396ea02245fd80930a9e013c556842f098a12cc01e841909760c5426083b100e63bec60b85a90ae23e242348f128127048c1e9883c8113013c556809b000e2c1c1da85b5019e2ef43a08f8d0d8a2e64043c023005d013e0038b07007a048c7c08002800f10bc26284b3007a106401d8089000e2ab42118c4d182e15dc00783ab17f60f3c1f78c3b1eb21cf4364804f03de048406b4083824e2caa003c03d003a021c04a8bdd000e00f40398093035e06ec0418b7518761afc7608ee5019e1e7c5fd8019165502560038095010d028616181a6812b06dc049c23b1d8e305a043c4231899001e01e8423189a01cc0418f41000d01ce21784c5096610641d883b9076a305c61d8bfb1df6123474e40078076022400f8b99084631340398b5302e610bc26284b3007a1064187831501061afc35e8f171d82001c3c78225182e2ef42bb80871ec60ab4291856b18761ac401380cb0c622cac167809316ea071c7c2894707de2fea049c0cf00322fea043c2b1032a0ae45ee80270c6230ec7ac8bfb003636d45ba40738846313460b85771cd9001e0b986cb0bc2066c0cb80730a4603cc0034051877215946d5404d8a4a37ec5f9404189ae0cc432e403f9ba6236412d40358cfa0e2a019c5771ef10076019803f07b200d418c8307101a00fc006803f006600d400e830702420c3c0918041013a01340f8803100162c4409387d502b2055c3f28be10fbd0136018812102461fac0a687d8808300cc01f801d009a415455f805101220102028c03f006200d2026c319061e0134124866b15a9010601f8033003a0c1c1879055157e0104114822515ca2b2479e8381130d010609081230fb605343f64035806600fc00e84c5024212ec25984c1024600340058035158a2c4404e812710a61f5c0598af1027e2ce410e80e6806b00fc1838319001a085c020800b003a00d40f88ac0806b0c1c18c803f001a085c00e8121006a2b5410e8105158501060908123119a0534434403583e20142019c03f001a00cc56c801d0082037c01a8da315fa021c01f800f17e6000c2ce84c50966105418c83070242130410b83d7123e002c06b891d07221714490855308d900d601f8041001e00cc56c84c50966105400e8319060e06f40d9821707ae1abc5ea830702420c540058031164a0a8c0a7829110fe01144034033898a12cc01f8041001e105400e8319060e048418a80330142024c0e081bd0366085c0058031006a0a8c0bd80950766034c58f87d901b2201a04acbf716e607c43e34093803a025402084c5096600fc007841501be368c01980a106320c1c006800b042e) (ReplayFast.packedGroup 6 0x1716309867a855b0a0c30385ff055916fe3278f388b5314bc2e141ab8492090c2bc81aa873f139419f8605073d0a86150814e8a4b13a480985250b3a1b0a2d0c6050d2a053a2ccc4f70b1b184c079844f01e23fea2b4c4fb1d0d07b60f6831e8953168418f43fd83fa3d4c37e84a90e5e0ff206fc35b0e02037a2a6c69d084d11d627a874f0ec210ae21584a708e9151e1b18e8285430a8481b454383ce098410c452581aa1b0c2ba838a8a470d8c1c2452186160e12259c33b01c2017c09944a58012002c09943138626085a23fc2830c420b42234c26d0711119e00582a888ab3a0481444278c420352211c60f0c221ab47b444118a160dc4768440f861a087a1a4c4fb06910f5607582d283d3193c0f4831e81bf037c119406580ca0f52205c37100d21632204c5291f290f7607f814887b3187c77e43d78c5a0cc21eac4e702750f4e19e817c83db0f940f643d1802204e21e7c3d5063d0e5e1a68396879704e41dfc011026d0e5e1a589c8872b01ec74143318a160dc434343198bae14d207dc4e301f50be60348e82856f1bec3b940e5867a0392156c535053a0694168429d8c36188c29a425d8506119a12dc33d026d04a61ed812884ab159423f424187663a3206bc36301ad08f62b0847e847714ec1cb404d8a8e013210ec2551309030e19580c2838b10cc80641bf89f60be20d9c3431fc103ce1ab80f281970cfc065419b89a23ff20cbc339204d0656197901483230d047f540e589c603920bfc3631e0505f6090877082f70a742f64151867240920a7c4e91e45046e1b28dbd1de21a0a07dc0e3026d03ce27b845481cf140c1b5868281bf1edc33c8675094a0adc39240d784e20e1a06ac50b06e21a0a065c6050cc9031e741883c811b139c09c408b8b7e370a044c61d1f0d01de2048411098d01ce7aa814880cf13d4227842708e5018e0118f9680a315dc2ec404d852e05fa01ac457052e24ea019c2b1033900a62a48032803f01cc01a801f0006048400e807707620f141e583c1154a2aa454e853d005200440098a87151e018c55a8553009a01443c48faf0b122ac42b1859d1e8617a455c40519d823b9478c805107d207bc033404d803e01dc1d8803507822a741e58aa90a7a00740088a8700262a3c0318ab5009a2ac47d787891dca1e7c31c8a98809b007c01a807700520f14026402987822a741e58aa9152a0ec454885650e363dc454287870bc203542bb905d075e088c241819b00522a2a03bc035003e01dc7708aa880ef007c03b801d002a0f4429280af150a2a7429e858301022a5401a831902420c3c0088013132a2a1c5478ab1049208a4360808901b205fa044c6e50e16058412e407787a2007c00e8003002a2a5401a81211dc22aa4292840f00ce004c0f789950cd62a3c3be8ab1150a1b9411480911b8d00ee2b2803b027e1b32039c0090039018e40f8297038901462a48f20806b007c00e8009154100ce7938eb71e41007e00e801100662c6400f811502f900ce00e8011003e0c64187803300a215cc01a8063049206a40df891880c7007c00e8eaf00aa015c3e88002806b007c0288573003a000c2a5859d006a3d0a028c05100662e32028c19300660074001801f0a96018c039859d0ada14d401ac0510b3a0c1c25985d9006a035a039c19301aa2bec011808d005e1af42f087a31835018e00e8013002a00ac1d88063081e2d5c3e7406397da0ed460740518b82018c2e140339eea007e00e801f002a00cc1db8bed00222c7c0838a0c8067007460980111652041c10e8b4e803f007c00e803300262dca019c01d0066007c5ca8bb9004600545fb8051005e1afc7728ec10a920e640bf801101ba2ca2019c01f003a2ee409180111652014408a803317b200848118b4e80a302040468eaf160100ce00f801d002a2fdc0088033165101363cb80c6806700bc08a86bf17b23b0440f86391885007e028801d003e00cc00a889717e500ce00e801f00660054008801301cd00ce00e8051003e00545c4804d00462eb457c808d005e2eb482f8088803f01cc0288077003a000c00f80331722008c045403386320c3c01980f30485022e2b2800306320c3c0198f930485007e039853d071e014403b801d00560c641878245003e2e145da8bc10026076c1e2866b019624b200fc04d20be022c00f8089011f023401740898d7a3c5c2f0878f1f2e0222045caf3011e008c3cd404d805601a4757808f010202bc2b08b9100460132039c05100ee007400880730102022c04680df1d5e2bb2045c0811d5e022c57a40df81be004c29e808d011e053c2b087891f6e3b9407d40df8f2e26545da808d15f901ce00e8077002600442bf853d00a2000c08d80df16222c947d7840f165a16743cb8aed003e0e5c0498b3303de19f403940df80ee007429e805101be1afc7608ee50732004c29e80fa81bf0044009853d023615fc017801f01be1e5c0a7cfaf011d037e00f899b15f9023e26284bb0966130458480f31861014603b801d002a00440098051011e037c3cb80e70a7a08b408dc7890f1e3b047728f17073200bc01080fb043a2c3a07dc11b0a99039e0918b69163e14fc5ff85610b121e24772879f020e21f206fc015011e004c008800301ce2da458f8af90a7e007c01786bf1e2e3b943c7817f0b120a5c2b185611806301c06f8bfe81cf))) (q (q (ReplayFast.packedGroup 6 0x2aec7b08993151906660cc8223044e2a8c2f18ab288a7018c00680a5014615942c3853b0c722ada031c01b00c508561db8bf480c7029431c80630bc21e1c051856510c1071e10a85c880c7008c05180a50386018c1d883b7038e006c5d741c78f46006c5f88fbf1801018e05180a5038e114c03141c7814a070c051801b0b16182c3c78f17038d018e01180a50386028c00d858b0f46018c1118c0117e2178e327864b0bc5182e4a38f9a8b1715945d7853d08a62f142c587891d82207c00b8b1a88a714f43268649053e156c305845307323ac47cd46158b123eac04340a3814a072c5cb800d141a2d4405183b11556008c60a863d0c6618e46248c47188a0ae42b585e71ec61bc43b786170c2a11bc3378e9d1881028e0e5800d1556008c0e18bbb0c9e1934051801b17f200bc35f86bd1d8217843d18c41182a15dc29a85370aae3c9c61e83ed132a30aa506c0a505da072c4c98c14838f028c04340a5814a071c0068aab0aa2164c50146b18c9e193435841c7838e003400d80a515262a7c5518565001a28347718aa6941b003412080131505029608b80a493af193c261831d097212c4604872d17e10f067af8f7e814b071c0528bcf17a6120c1e083a8814b02945e9419d844e275a052c64f0c9a02945ed85510d6102965c381c7001a2a6c011819d17ce15ac1db8f71076e008c3c78f17005e02947718bd6833b193c261864d063a12e4258864b1b3612242bd872d0762189c29b8595055e06745ed41c7801a071c54d8b41002e041c58e47a787ea3c9a0e3ca0d038e29fc54787a7150b043c5a847a7941a29fc5478a850bca158c5478f7f0bc21e1c3d38a99821e2d5254ac01b17152a4601187988bcb193c32485e480a3193c3258050951f071c0068aab15262a347b085e10f0e159400685870a7a2a0600d8a9e8bcb082c2f24a7f941a071c18b8311059e0034326864b14fe2a045458aba950319343258a81174e2a2e2bd8a8a950300cc2bd8a808067008c327864d0c96261429a8537151e2a44545803316b52a46326864b15212a3e326864b151e2a465458c46951f193432583b718122a2e2408626950f0edc5f84a85821e2cf2540c10f16b529fe0068b49021e2a8a506c00d03be164c00681df0aa2280e327864d0a6923f615982b9168122ae1588b5a90c3251c2c347e58fca21840ab814d1155218647e816110c126ae60883b317e1269e5a8810d17b526960898b3493373eec1688993890603fa2f1c5770bc526361e68da0930b193c326855d0a69251e29e853b1809220619c888084bf236412f4937828e20f2039c2c300e524b642685b1108124ae19b8132924f052441e433f867e1374804423f86ca08fa490c50506c6052248ec05b082d24663578e1f11af0a5c6a148b186e20522457c26b071122164428964912f0ccc1858384910b00b4400466586721992441c6a1029d220635286668cfb0a0433e487f86721a941c3487d8d4640b239fc6a30e7d21d61b7868090d7066c2fd900490d30d740a0485b9bda0edc6f0447f85ce11fa2dec3430b791f4e1aa87d28a470cdc291434986b60d2206bc33501ad1c3e1ab870e9077164c79b465b865e196a279c4f109e6235a41cc30105a5208e8088808902715fc29a480d8cba1eac1a8873306f90c2e18583010549202e26684cb12e1201e26584c9146120162ab85c88fef006c1d280190ab20aa23f5c4f120851dce0c280190551149e4578a3b008a20da054c77319ca027c0548c6688cb14a429343f788ca0fda3f2c15902da058c42d47e18aaa0e923efc3f513491f6e286816d1e0a058c3ef47d9899a132c51c408d80b602323ebc50d1e9205640b687f089c7138c0c847d389f203dc0a047d1829e401c80947cf9d3e19723e3c2810e191e6e4a4893d05b2255a292c3450a491dfe1b884270efd1e5e06a83370a460dc42858149058e1dfe12580fe8ee73394635809d193d1806300809f014a31a2300cce9012e32a22dec5bd0c02199239ac73501e51c26384816914891dc67488f288d93174c364470992f21dc419b87091ea11dc60af88c680cb0d0403245c586ae171217ec35f05f9138619c835f09c11cfe19c827e8e5f08bc6e4429b86420a6a389c3250cb9197e389865e8e5b15ec7954727896e0e5238dc0dd1d291c360f283270d551c2e19b8d988cbf0cac32f46f98db61c4414d45db85b60a6a254d013029e0d14324812106c6148c81b838705d205ec133826d09510a3e1af82e9070907e637c86ab051e07e22cecea90b3a176a384c3630e0f0bd41c2460f94ee183c4dc408b8686022a377c3430ddd001e1f280068dfb085c2ce86f38aae1702373c6210d0d1b8e1f284c685770b6c15d46cd850a0b42365c26103420d9c75246c986ae171430980f11e95180e2fd84d101ba3f9a14cc2db0531171627b85c489c31a8c17ec2eb070509fe270860283270bf413f81928d8329e42e989ea8bb714a42ed467d81e219f2359c2ed05a116ee2728dc30cce16dc2dd8d088d6315c429a440b881608d211fc69d0d0508ce11f8d9283270b440c982328cfb0d5c3098f4b01e519d600682168cd7154410d4661867e1cb2318c01300220a8a150c33f05420e1218cc5d506310a9e15380170549184600682a28c1f16c45304607892e11222ffc5530b8517a66ee8d9d03ee33822f2c5570b85) (ReplayFast.packedGroup 6 0x9543c487871d8217841e28633019e3d8c4b3896918ba16b421140999d7e0abc1628c5d0ac6179c2c287871f060f1430b846f0f4900ce0488025000214e402883c50b06061c0318311062e2f8c04c86e901460b3c5ac8b9f128a0ad401940998afe15ec5cf8a9118b90246012808f0ac2000429c818717e23acc0c387a700262b5a000c08f17e230640008087801a2a8a000c01315ae034c60a85e51766061c327864b013200047d78c1d09123ed41f48b8f019e012e39d8086800314f40098ad7030e1e243c78ec10d8e3c5c0488399005e07bc000804b01b60622069c5e51766004c56b8557030e193c32680d3154604a45c785730a6904a604c864f0c96008c04386bd0bc21e8c0b88c1c81a72ecc0c3806306360c441ed81291f462e3c0ce8c1c8123061c0698544811f061c03183c512c9009632786490572147c29b81ef17ea30441178c2b0a7a0e340c380630c9e130c18e84b909620f0461a80251866166c2b0823d0f121e1c3c985b30f9a1ab42f385f9186e24fc0c6872c804b14dc6088577045e30ac01283c103de2fd429e818700c608b43c487871d821e9c56d8209176e023c2b28b931d8e368c1118aff0122107a047cbd708a62f5c6158c3517ea14f41c68649186e179c0478ebf172605cc3cc82b30d5a3ad42d6894c811f0c4418b8e6d05a50096608822f18560f0461a853703de2fd429e8a7d030e018c321818f17263afc66782af058a2d3461b85e70ac605d461987ad1b462edc57f80250b0a1e1c3c78f831e2e185c2378e9d079a023c55341758ac6179c29e838d0b3608f42e587890f0e19cc33887931d821e0c7c18f910b6605d40bb861707d60fcc32b879d0731063e60883c1186a14dc5fa818f045e30ac2b281730a7a0e340c3864f0986193418e84b909621cb400b8535186e2c9c2bb85e7103e39ec61943c1982208bc6158bf5030e018c32784c30c9a0c7425c84b10ab60e4c39685350abe18e461b8b930a7a0c4418b8bd705a20acc1e0855d128914de5fa8c11045e30ac29e82b9030e018c0098adb0a8a30bc3d38ec10f1214dc61a855b072609545c9453797ea14f41fa838d0a6e19244b8455d879a2a9a2a2c64f0c92201229bc653187214dc3168c368a6f08ec2f385630f0e14dc48f87c90b5a1ab229bc5af0b621f2c3564453976e0c24324864b035e18b417e84528387193c2b681c28417193c3248557041617220cfc5510c9e19340cf451f8de630ba229c4531871122632786490de5114e1bb845309322542229c98308a502960528aaa890312e4188892688a725744ab868b12b50e0e1688f2485ab018c18484b112f2058c43c8017026d0b361848311070106a60d482d0833b09140ce419f8b2214d20c3c3b1033e061c03185510c5e308c7d18c1d0c76309c337864b13010ae626184b1002610520c3c187033e3052126ca87154509067998c10830f067c0068187154508864d58c14833f067c0068220833f0904117819f00362fe2120c19f07620ee4120801b00c62fd41268c0505722e2c75f87a5055e3efc2378481180230242b0878c8573159401185870f0e17847b182af1dc606bc5a282b918110936327864d0ab618e41c9853513ae2f3c5c5855f078109060cf80630c9e130c18e830909720c4425883170a6e14e41c9872d152a006c4a389d717fa18e431a85e505a22f3c6068383175e0acc1bb894284432a040cfc19f076e08841c983b3001a2a4c32784b90962130c18e872d15762a9c0318311062e3b8c54682d50572252a110c3b10441067e117819f001a2aaa117c5510d61067e1da838d0762018c18d83111856090431c8633188a311c2a285e71dc62d4401082cd1d7e2e5c15c856b00a231040cf83a9045e2eec1228227125108be05a848f0891067e5818b9702e60c6c188864b18820934117819f139a1bb42e78782859b18cc18883171d9e0b52120cee3150a2f6a0d7c64d0c962a2a051cebf20ce1e92031c06301460ec476780a300c606d40068aa3182a061e1db801b17e1028e03180a303622f4c08b81868147018c0d88187014615fc73681af09720c441e28926835f2f5c0878b4c8147061c03180a30ab60e4c1204189802e2c8a051c18700c606c40d781b501460624166857f0726261429b8fcd08a616243c48ec11a162f3c0878b4488a72eec5fc8b51014e0fb40108af6859b061c03182418362071a0c4c18700c606c40c4855d0726071e08b8bd28313062416680a300c6193c324839318422fc47a282410f122b5c7608f1907d2071c60c43938c9e193440942cd80c606d4327864d182a30f42bf83928147061c03181b1036a193c326855f130a028c166839318790b3603181b50362061c2af89850146193c3268563059a0e4e2ab8534859b2f7c013810f03322d52051c2cd179e2fe45f885631812043c5a2848901450b362af851f07da3c9c7608789045a2f6c60a810f1cda2d420c3c063036a0034327864d15562a8c2bf89850a6a14dc2ab855b030e2adc11687891d822abc54f84c3096219247748aa708260fb45048a650bf60e4a0e1c64b0bb1066624280a2814b045c5ed40a38c9a192c2be82cd0c4d018e00680a50146018c549801b17160edc31c8ba30c662e9c11d87891d82207c00b8b1680c7018c0068aa300c6003405281c3152e028c22987870bc215940cc82af0c66)) (q (ReplayFast.packedGroup 6 0xd6000803516c62b340fb8bbe8277014c09c40a5807e029409d898d182904ee01f89a6824f002c09d40a7829a1f9a042c08507720ecc54f4085842a2a9a028c0010a7e14ec5be40358002014401a8b7680a307cc0f88ae2807f18f4010403583ea2b1a017c9e70ba629d2010cc27024e15bc1518c65024e00045c1853f0ac6008459b8961005d008600c8020805f00045c1804d0c72318a010c03f004200bc7718b5c805f12e418880eb124d008601081d51891008601a8abd187202145e580a7007e00045c18c0d0a920a8c632856300a23dc45d4878f0f4a3c5c241802f00422d72042cc39007e303432481cf15d606dc042895f07da315c10785c6810b30e401f81cf15d606dc0008b83181a0a8c632864f098612c432483e908263f0c10780851d8231243c4823b0bfe318a0dbc03f00022e0c60685490546319409381b703a22ea4624856b1f920a8c6328127036e2ea42b581d1189200fc606864907820fb462b820f08ca3d745b78b5c839f30e460680011706193c26184b10c9200f41f78567082a00a40f785650b9100d601f8c0d024e130c2588035189215dc61c83c31796073c0048aeb082a3cd21e1c00117060f0c0048aea8aef049c0008b831f7e00241558c5f15d62c2c5e5403f981a049c0008b8303aa31241db83b3157a30e47df8c5f00122bac1d5857f17520aac5e58227013a00fa155c1cf009d075631f8126806b3034093800117060c242588317097e07540058637166e0aac631846d00690a8e3198127824e2af408b8bea824f2fac09382a300022e0c149863718c50a8e0938001061212c418b84bf0c6e318c15282a30016003c59b8c0d08da3dda151c64f062e12fc41d4127824e3eec6134127824e3b3c613412798ca00045c18beb024e0c2418883171752076416882b300162cdc15182911265049e09381d3189215dc5d48beb00022e0c188831700162cdc3cf86e10bc234045ae899b184d049e5f5800117060c2425883170012049a2bbcbeb00022e0c18484b1062e00240dc812795d6002c59b82a302760a44093886c8adf18fc6244567981a315c0008b830636130c18484b115d6087c20d81f70fbd08660c18218807f07c401f45658b8e155420a408f9e3631dc0828c84810f023c04345578aae040a2b0c43714a1157e1c88e028abb1edc1a4455b83ce0994124455186da3fca2a2c509019d1506281867e8a6f0dac342446b8a1611aa28fc5ab0389114e1af84528913344c3978dfe88ff016410b446b8d3236f2229c2e31f79108e133830a857b0af418f441f86ca1a021f9c3b91965067e0cf85c087e3134422780dd10d50fae1b4814887af0f5c1bc83751bed0f5e710837b1bb50f1666c83ef1a490f0629e8d66819f01d4067439b8f9e40a21ccc69b0a390e4e0a7846b206d0e361268c1487071bfc31e90008313098c0c4431d8d4629b2185c33707010bbe03a87b885c30b7c11e42d587ae1b0a162c63b0c5e035215cce3301463942157c37104950a7e30286a3029d097e0d082ed03b1096613982ef071109561a2813a848b139c818423d86563a5c0cd422f89de10cc821422d86c64082105c36b08fd082677f8510833f39e42e1419d86c639220c7cdef1b3e07dc671418d83e2097a0b9c1f102e63f620c4c3611e61061e1bc837b1bad05de1ba81f104be374a0bacfc10e460b820b9c8d904b105c63c08dd282530c2c77540d389ca199a067c36d1d05028e1db8cb681370db40a4409988ae0e6a048c5290acd023e06e80d910ed021e49d80db10d9018e42d8c9c80970cdc07d403389ba2202000c01b010e00042bf8cfe804b012c79340018066021c11780250002061c0318bf9172e15041f680231e4e1d04362802f010e08bc01280010136004c56f4063806600940008187011e2e2c2b2802304aa1e1c2f08f6300c60fc40098ad280c70abc0438001085e0ae40c380630c96257c4b981af1812184c248896a811f061c019800111a6342a028c565014e1852019c051000200cc5fe83ef00262b8a019c087000210bc15c806306360c440478bfd0066155c10585cd07262ebc1228b8b044e24ba047c087045e000421782b9011e000421782b91e323b043c484890a7a061c0488f9b173502460438025030e0e4c2ad8c4f0476009c319819915322f7a047c4891879021e012802b000210bc15c818700c62fc404383df00263cd456b408797e200040c3855100a230642a083ed1e4e1cf43ca808f03de021a047cbf10002014460c83ed004a061c2a08f270e7217842a8838d00c6193c3268fdf0a6a15bc2b9808f18462e3c6108f7f053e2f4a043c64f0c9a3e4460e856d0a690096000842f057200940068489155d0146000842f05721222019c64f0c9a2ff460085570aee14d2012c001001a2a7c1f6842f0572018c4b740018066009400081870c9e19340288bf1182a0e342a08551010e005c31c8b231842207c39c8535011f157c2b6856f0ae630746118b8f0b36179c0b986ac810f067c2a8818700c6193c326853517a60c4418b856f0ae6308c1c18b8e80a3023c0124033812200cc5f88051180100ce0488033010e00340288ab280670094019818700c619243258965130225fc04c8c270d1612644bc40998a360b52019c091004a00040c38063006618e40288c59071a14e4324864b01322e7c0b985650046) (ReplayFast.packedGroup 6 0x25da104c433109505461b1892102fe048c324833902a21a9443f8385046e0af2102c505007d03d61b68f0280d703d4514806b02da286a0d9c209069105161b68075028905ee30e85d710e903d607a882b00d605a450d41538a060e6209bc2511e5103d607a8137048a02340688345067a28ac4fb848f092a289c14b8a24826f288c09b8499143e054c24a8a2482a703d47f18999145640443d787590b62134c26f8391091e289c061844f13ee116c068825a826f1a8409b84df00d6286c28e850502ae23c209bc0f51fc6137c0358a1b024210bc22184410a36144c50f802114460f8c0a98a2d0c8e13ec09b8a2b1d5a404c1c9803d0b5600548228a25098e133c1c8844d18163f1a09bca23133240443d487b702ae0d2409b88f082a7144c28d806b1436055c478837101aa22c424283dc826f25d44e540f58d123f8c4cc806b143603d4515868d145a123c24a8503144e289401f8a230b62030c0ea89f681eb1a247f1806b14360d147569013029e0e4c04680150122289451186390c0a123c24c89f7143e0e9c16f855e80d7081447880f50d4e01ac10288f1066e05540ac882b14523fdc0ff86ff09be28b428e89cb02a6140451381010ba603bc6cb40f582b228a2035c215044228a419f8689042a053c2748337044228a409b817b1d72404c324812100d60e1c18f820704ce252a035c689042a053c0358639071101ae1b089cb0d120854809822114523ae44fb803d0b56093c0d98999064e07940fe86f70db21c044e582150d12088451481b313320794127820511e219a451684ff06ba19441b9848f0d26289c3e285e1048220ac0358869046a08c407a85d11ec50886344822110563fe44a54221840a056c4784215840a23c410a8155105508565158337042a0d9451682210d1628a40088fda842b1a2419b86ff1396405c5118a2b040a23c41c382711332171c2d8821514523fdc7ed8a2d0bbe02b42e980711a390856102815911e1081619b8363042a20ac1028689070e0906139894a840b08544159017144608ec514804b144a08143bc87470f5609045158ead0d4600f428f90128483066c80889f70966266211dc3370425088681b81371456137c3458a28842b0cdc0b58a290427137c1df8fda840b0cdc10280fb144908161028a23202e05ac415420589de13247ff41f785ea108a0eac33d09be3f6c008825a839f079c1218e990aae085a0e3c5030d3e0d9434141af8b5621f2027c50309ba1a0c027868483330814109831e82eb25644c0868d12fd054e28185de81cf199c25680890d0500961da8024814b3a0c1808138813325e44ac869112fd0216199900080a30d0c37785bd1d8616e429a404f8aea3c34761404d8c42039a01fc4db08821472010c021007e02942c1804f0c5a18d4026805117ce308c6d08fbb16b62e9c158823a80a318b40d7404d804200fc052804f0332071c02680850a36014404c8a9b076e2f3a04cc1c70332029401f804f0042021428d804d00a2093425c83110132054c6d0814882a70c5c188860d05a2054c0ea84830201054e467894902a621ba04cc03f014a013c0108199010a146c0e3804d00a2093418b800106120a942248309096204e418b83110c1a0b4428d842f063612e4324864b011a02bc05d8e8304860e043cd880b09e61444771877703aa1edc4a7834912510146028800b062e000418482a5096204dc0e78175127a059c436405180020c5c18482a5096212fc5f28bcf001611b40e78f771639013602880850a36160c00086490c9607740ec80bd0c5a112c35483e906e607dc10a817516ce2f9458e8bcf009a3adc04c42158b06000400581dc82eb00040e7811316262c5c59882b302e907de5f3800b1349071e0078001062e00fc01080a5009e160c18881dd0c5a0b440d781f7003236840e341f780020c5c18482a503aa090449941d591fa07545c341af862e0c4416885830002077418482a517ce2e9c10a8c2312663684455408583ee368431a81f706220c5c16781af0b0602145c38ba717262cf41dc82b504762a4a042c1f706220c5c16781af0b060884042823b11fa22ac5f3423b80020c5c18482a509720c440a482cf0476002c0e7422180020c5c18482a506220b3c0d784b90292088447e823b048300640e7423b926623940ec815502ae206c13989f284432f9c0868b5a842b00045f38b81052631820fbc583059a09020ccc04f014a160c01f8001061212e418884b1018e06640ee81d9001202c409c81f704ce01ea0fbce8f105a057c4514199804207dc18484b1042a258c0b1816b0331085625c8311018e0c2425882150d4e254210ac16102d221cc3fd80ad027107de01f8311061212c41c0895102c205a40ccc87302761fea027c03f042a013c01080a51d9e18d4240819900022f4c5b88c2118462c8c0fb823a842b002c01f8ecf17a6045c551404f807e02947678583042a013c1c68019038f071c54d81131511013e0dc800f009e088210ac2a3004202947678583042a146c166c00f04410856184803f06220e0410a42a3804200fc0528ecf0c92192c120851b059a1aa214bc44f052b134443542158042192432586a8841f15743d441f79dce1e7a0eac2b51679074650989910b622822052c0a50c7600820e7c001039e2d9c5be82951625073e7978293052e2c720dbc54b0b85))))) (q (q (q (ReplayFast.packedGroup 6 0x83e0b586930f26083c756847f1fba00f4274835b0c8e056419b84cb11be0794351829f10fa3fe453688eb0bbe01fc2d581a700d60c9c1408433044a0ff2107c16b0d2605643d1820f0ed91e8e0ac891508fe1e4c19b827100b2138c625890f00d60e6447582f106160c340c088d48f271e4c23f45cb833a01a42e5479382c605ac3f3879302c61e7e351879d9ff221e23c9c16b02c61e6c0ce80690fce058c46585cb0d123fe43c9479b82b21e660b188628f271a2c43d478f8e9207123c6c9f10f131a2c4f747878b6229ea211c30d0845114e22980e888470164211801712551e0e1ad86470f8d1e0619a877b84e2312a3b8c84d2022203a3b7c5d3122d1db648a901111bd1dae3a786f085a70b4c18183848e8309cc73f4047808e1fa402488108e7b22442e988ca8e770e1c05a819c84a70c8c19289b0843b094c040821c8de310cc37845db8652176a32bc6950cad0a5e1ab82968d8b1b1c783434f869e1b120e7c333039d15260de80a081cf1a54073429781e20a5a23fc549092211fa39cc69114c91c3e1a6835113c11bce2198a368b67036c4fd454982da152209bc323026d116619284588a931c8c369870f0a1a1bcc34485490d521cb482587d90ac21ee42e6806900a616cc3978a17147227e41cc8a308e5f13bc37886b70ef61442379c70f0da60abc0b587d90e721bcc157872f091a1cb4278873b13aa273c29c89be8e7713c40d947398e1e1b1a397c16b209620dc50e8a4f0e5a1b1c5008399091a28fa396c0530ded1c8e0ac88fe8e1f413436946f7867a0384099454980f61522129c9d304a62682379c28702da20bc41a88370fd620222a4c7db0fae41342a4421d843a095c4c44255802e004c12a45498a1a1522244c22509111bc62778f5685270a4c46b466b8a9619aa377c4ad1ec91bb652c868b14b51ba64c0868b12fd1b863458a64825714a409546d98a5a14c42cb45db850203642ed46d590661a4442646c78d8e1a3c3488a7a8da7058c45646c7949a1a2c52546c586a20d2c47a46bf8036086a35ec695055d1ac600c84148d5b0bb40eb4287850e1a4c143856a8d4b15ac3494697922e1a2c48a469382b21fca340c1590fd919f60ac87ee84131434104456b8a1a3d421b6c4ef086614e2143c123209619c41a08e790cfa0db40f3904d00be12cc099856b002e12c410f831f1d4e0a1a33ec6710cfa41340b586810d121e5c343c84f0d0b1a2c426429589420a52340c681044e213a340c19d00d239e440c88410b970d6c2e5467d82d605b441946738b9a15821ccc2db073119c60b5865b82c61f9a32cc34304fd195e2de80888c87190c520464d8d2a16f4361861901a90c6634a85bd00a21bbc18c861d10e9186630c83188c871a3c53a462586ce406a2ffc3510bfd0e761ce84168c3f018475d449f893e05a442446158d1a29d224fc49f0c29185e1b0833503ce3e2c6df46159092057c461419f8a96067a305c26d0b91180e00a80191929127e142823b148107e63d586450e26196424f81f88bff0d344f445f986a608c22fac69114810a161428a708bcf1b4c31e8dbe8bcb0d8c38585e38c7a0c2a2f0c16311850a160b58848839f0d9434e902083333a6410b81cf050a06622ebc69d0f2d1746038844c88c73ae426f81210c96140c24e81c7120a13cc23185ef098d157e2e9855e8b9f0cdc68345cb8ba610cc3b545c986be0ba418542c9859203fa2e1c6a714d917062ac83a48b3f0ce434c866689770dac31286868717192c34284bb06020e2c263859f1d85157e0f2855e88b340441288770832b116479681948b77014c2d943ff8b620ffa2d9c0e31df116be00a801904a9118e28984df0c123ae4090864b093a13cc23145ad87ca14d22cdd0390d2e40d22c8c0e30489022e350808a8b170c047ed45898d361b0a027c36f009d0efe26f8341077e1b522c3c75708b5161628284df0a3915fe3b0875487f31adc212406f8eda0fe2036c06f00da238a2bdc5f70cb515de34b84dd0c7218cc33383011cc915be2d58689202515ae1a081388ad30a0480745679fba40ec04890128acb1a6c2a045638aa6167c29a45618c3e0cc22afc35b1d09157639885d301bd155e19e808c88930d1422444bb861e12ec34245498f721aa229dc32f202216c45824539899a3a240cd43ed86de0fb228fc6a3067216ea0efc6a11a0507660ef800d03b113fe16582c9063d13ce2038f0089931204429816111a112060a6815710e10ab617382ac833300040cc41f786c207da23fc4330ac108b6199822c88db14e47c840a38766028a232c2db0cf90f2603588a0809b1a6c02642fb87923efa0fcc32703f1064e17d819281bf191c06f42ad86ce0ab222fc4f70e1d11361ad856888970a142fa44498d2a09fa113c3650d3a092a027c697009d089612782271a4208946ea4423868211fa209c54900490a6e16c828105350fb628186848787117c79f43c18a0a05221ccc2810c050e362788678870318cc06a425589d20952167c5d300e23e7a113c5cd091208a41138d0c859b369c6ee81f119d50aee6a28d65052634e215acf1b011e04340898c70856705241b6807a8563126422242a38d360aba14bc6130461093663d8d51076a3522121c11f09fa0f8c7e342418c5e0b4211ac301059d08c614082ba808f011c022888a844324b4407421581de) (q (ReplayFast.packedGroup 6 0x4134103418980ea05b451b80750dc213c41078189040e297c51180f308ca03c430987bd14121ad40728e9314b90626107807501f6081c0b586e114be299442084cd0b7606242708a5d135e27741f8834914121eec1718283054e1eac2bd420782c622e207dc0750449032e07980f1063901d60b680750d12083c10380cb01f60a8429283452026053c321827f0b5617dc81b8ead01a200f42658a3d05fb113c19d845c854301d410380cb0d121434362820f03d3109c27440fb8da6032e150904d041e01d415082fd040e03ec34486c301aa15d419c83630246109c06586570c9a3de40f485ed0cc90bf61508339040e0d8c03a8689041e058c0b5838511860b5c17882eb0fce1bfc465889907920bf444842a1840e01d415085d70d12148c17a86e8854301d40b1816b0d121e743f3419986ca0a840cc4207840e1e6c391836500ea05643448337070a0bd446a44b3866e1bfa219c5f51485081e2e580750f36178c03a820f0866081c2658689029e17dc1a28159053e1cfc475890f0e361d5438c8a6d052e23c223ac33314d910ce219807488d7232c34588c88867056434b441f81e203bc47642a7867a0a9a1c1cebd1d250cee3c7875a85fb0a0436442e5853a190215fc5fb0e350af619d82e7047f0a0c153407582da01d210ec21d130d08ce17287b2845f142c1b8839481cf03c42fc407582d6039c0b18233047e01d482688ac80eb083c03a80e7046608fc11784ed0f7201a426586f30a221ddc3a786f10b9a0b52117c99d045e290a11fc2bd00ea13b47b380eb0f7201a428584cb086614443bb869d047e1b0c30685cd08e90af603a820f01f6058c2eb855b118908ce073879b209a083c103815911be10cc276815920862452103c1591221066619b83650242192c34c90131d5a28140cb85671ef2081c20f831f057e17c207dc3711ece1ee4091864b067211ac0cb82330579039e07380fb09661b4a07dc0e702b2083c36983410332127c40e904d01f620d41f88830833301d4265820f09c63f740cc84e90f7201a4379862106621734397419991ce23ec47c83f11201039e03a820f01ce066417e84e90d4906660b187e704e20e0a073c0750332039c2eb86a4833301d40ac816301ce15343ea40e7833201d2065c33b0d2a181406585bd0b72039a1c0c63d070113a607f8f6687070cd468842fd86ca09c42e7420984e20c2a0ccc33504e21a7417e407582da01d40cc81b182d620ca0ccc075033205ac427419980ea0664826816b036213c426582090a221de43d58770863b184c7fd41b182d613c426582090a22179c3bb87b7069220620d7c3390639066603a8670828b05ac3f34075828a01d4526820f0b9606642848a7509da132c4de8433045e144453d877909d23ab43a3803d035e07120ccc189066e26f4117831d14f501d60a2820f09e206c403a806b148203cc309846501e21ef44ff86b501ca3a4c51e40758362051439186f309e21a144e980750332268402990431d5a292a0d8c145041e06c41c1450986c606441ccc4ad07b90e0e27884cb00d60e6419b83830a1106c60ac81450312150c2708337036229b435185c9045e27ba2e4c4f10d0906c627881b08a870cdc34384f10d0a238a284c4f10d0a279a270c26b00ea1422200c2730b91062619b877a828b05140b188ca828b06243cd86d302c6051427684cb07920e6680180f2828b13b40918685112209ac06781450972185c1cc84e1119106c634289888313083c2f0410380ea09ac1b1833503ce36fc200818903563a8c75081030362150a343c26b189514261b48e83095a1422342c4cb086606ca0d5c0750355156e11788868a13014c05f800b02690ff616f8938841f083c0b5876d108108863518660841f14342ad8221041e0f643b6904d0fb50f6634482af0d89083e107855b0a12033c1ec904d0ce10f66113820f0ab614240678221050f05ac34342218442156c107876d050e089c35e83d90b9a05b40b587b90d0a01a41fe4221886605ac0b1876d050e143422387e7209a171c1108e6f0d520cdc2528cc5022e18f470d476d8ab61424067820e8ab7156c352476b82d61fca347c8330d1e213a39dc8df0b622452376c1a103b91a1641188348bc70564342455b82da05642f1419986ce04841a081e700b209940cc855a8d0b23fc34789168d0303443d945e391fe083c1b0826b0f36178c76445cb82b2245a23fc15910c5083e23f8227041d12460b1815910b90ff63b587a8873308bc444420f88fe083c24883fd02c605640b5888f11c22054826872d2096277c4e087890096271c1cc89d88923083c53343fd841e0ff40b5884087fb083c0b183fd0d16299482688b887fb058c1fe847f033a01a41ad84f1041e22e42e986790f7e1c0c24885e5049e09cc160891e89230d8c13885e301ad0ff6107822582b22422107c20f13e2083c112816b10310db60b58680844b083c23f816302b22244471904d2096012c396878913de272c4f283991389083e23f8793066e05ac10783630a1241340a4819d044a1a2428786870e16148c39d8053016224ac00c8491090618fc15c86ec844b11fc3c9820f044a41340b5836d050e2144117881086db012c826872d14f629bc1b68a14844b41340b585cb0d121a2c342870b04e625fa107c159122e05ac0ac847f041e1a243498ff911a9) (ReplayFast.packedGroup 6 0x17ec25541958bf6065218cc4ad027105ee25b83a320761a24809814f0aa60d141b7864b024216840bd83190bfa0f3c3e888751de617c21d1c689074612cc29d815d053d14ee34483a309661c8a253c4a7084912de34484b30d8e125e81d818887471434177818905de1a24259903b0d8906ce0b1846f0366142c1b8816d020622b20d9c22f02c6224446583a3099a0fc40d98497117d0e8e117816302da232c46488ad08ca06bc1e441038a9a0f7202bc10304d6033c25b84ad18960c1402b83a30aa23aac20d40858a1a1f94042885686d7142c1b5410385de1e0408145398ede238a291c5d313a5087e00a821e819713dc065450989a215a214ec52d05390afe26882be840f081c4e1441d8512107203ac3e900e90e2e1c5867e89e304fc6b84295852a14e20e2c1c5205e04c2262c5b1149506ce0d988b28823174c40c428b851622421e8c08507a2104402543d1809602142ab82ad82da1b4a11fc2ff11710216144841d010a073c144841d098a0ccc33883d109de127c072823f02d6213c423858d00d508fe178812306c20ccc14185bf055a08fa262c289083a0ccc35282f1200107b626281ec808f011c53344e19cee1762042c2f1010908fe199823e88cf3b741d7443b8c6e0aa212bc257124906160c28466886f07ac124441d845e05643cc841d039e06240ac90170ed510760b681590a1a1f5c20e807511ed0e7e29685290c4d0e7621b8a2e86db03c403540f781ee01aa0d9c4f1086e06ca062c07f01890a7e47f8691122908f621d87f2840f27141b6823d040e073c3c64207853e150c103436d845e012c1b6855709c108f6284823d073a062211ec9d3047a16841cf82068a13012c117850d083a1f5a270c15902c6215220ec5570fc9102e0b18890845f1074205822f09c21a747fc893e883b1384117840b083a01160b1889880870114021898a89c308bc0b689fe88171384117816d0816175c4ff44e1845e102c0b6822f13fe130e19b817d031112ee03d858e887f0d8c185440b82c605ac3ee422f881605b411781cf0e5a1b4a117c22f081510461e987da873b0e74363440b82da058c2058411087e0d8c3a08878887f104420ed017031110460c485571159102e0b1840b0d1208b40b1840b031210441cec4e5073910460b186c70817012c1e9814487a3083c27383d10c1107b626181ec873b1a2433086c6872f0b744e542c580620322145c2511111094e21f8057073908f634889ee83f31a2421386c483470a041a9870d083904c61ac8d9481333de42948ea8804b172c5228a1109e629dc2f68099049e009416f82ef14f20d4411e8a6b0b761382012c099004a093c16f84e113d60d3411e859114d5026650884f30d8a1a24127809904de09a42f38f670d86035421380eb0b9a18341cb89b913d628a40f287370e3e1c0c205409989e60262012c5cb1422009427986c5049e04c413282690c1e248c4bd895712da25f42918327034504c601284f30d8a1aa4127897904de178c3078c5518a607e416f899f146a27445248a4702620c9c80881e506b60a2a0fcc4f30c1e1b1416289ad14c628d412989db0e1e14240f281f90e650b16279860f0d8a29dc19584d30cba1ed435d85091489068e269880c8263267c29d8a34804b17d416285f50bf225e413984f304de183c2f182690c2e18142e78f67004a10440d186eb0662104407c850b0246192c25d85dd0b4a13fc1a385bb08a2413c098845f88be044c08b8c8088bf32b40888d44804b13cc307850b0102077400d802508be03e41b58cd307be295c15c8431148a0b7c5034025995a388c6758e1b1b96382429e83ef0049185e1c085f48c0b02d43dc45f981621ee22fac5ed0b9709cc4bc45238b96255a22fc45f0a4627f22f6ca450bcf055c489453b93a2291c0f2853a8bc709bc2e345d58e8a3fbc2e245cf815a1ee222fc2dd05be27d210fc7e1043d0c762e9831c87070c9c0f2845e846b0c0c11a429789ee0a5c30980f10705172e16f893c8aeb0d6c81944f389e629142ba89788af715ec08b85c9821a32422bdccaf021635da2bac6a31ff115be2d1841a8ab70a7429a454389ca0882291c2db143114261be8f2906a227b225dce71097513ce82684e182c2231a265c2dd09950c762e287530639117e2e9845e85370a6c0f282510e2a1c4437d873303fa15bc09b44cb86a21cd21b5c36b0dcd12461bd849088f711ec6fe449186f2377223dc3751c590c661b786950631118e7bc8ef286330c64256903d0d06175432b420183ca094410042b78b62404415b87b085170a2c3d442a386e2399431082a286770134151404f868a013c34d850306760c0474586830aea18a47bc81de8677137434d8ec30cce02443148f790ac90c7627a83e3086210920ccc69903310a761b381a105da0a74366413b867a04ea171c48f02a1087e00d821e854f071c281849d0c96048426f8eb908c62414279847a85470a8c27442a18e7228da142c689084d012e0258189041e13a407d420780ea081a112c0f101de23ba025c075044a05b40b5804b067a0a0c396882f05c60a82025c225209a05ac0b68075041e14341538285104220bc42183f1009620fa153c18901f60894826816d00ea083c2dd854d146628e44fc83f114610a8631886f6844b062403a816d02c612442a688a4831301d4533818900ea))) (q (q (ReplayFast.packedGroup 6 0xce61b18337073204e2070c23b066e014c09980e1001600940644325886a094a14cc28101b20a6218ec68902ca0212189c12b01990bf61818312841f0c947fa415993ca0b3c1e440cb82b2083c47580cb142608f417189fe847b032c509904d02c22262100c06909f60802065c159092a08f45078a0b05fa285427b844f041e23ac0ac831d047627fc34680cb13ee0da41098f03068201a44c88339104e25d410089c486730c740ac823b02d227fa18eca0b113203a406d831d02be209a18ec2fd142a056410788eb0a0a25d44e2831d13ee0da40a485df0ba612646d08d56863b083c475815912ea271417e8a15047a283c2e985d485fb083c475833b02b1083e107814d1131011602286c0804b011401242e5808a13ca166c0450c1d0b160228828855f011440b42ad808a272214fc04510890a6e02289e2852b01145384287808a263a130c0451049097e022899684b701144d94253808a2982125c045145109060228a56841f011412089911422137c0ab815513fe209c153833703fe28541ae820f0a3a1bfc28089c5141e01c416785d301de27dc098835f0dba3b24381824f0581083e0228a1102ae083a120c04514223f8c0aa8826847b01142478a10841f1a9c4ff41e782ae219a0e5c689084e05d20c1c1e70d960984107830303420d9c0c181b10436072c12041838306098412f422f82c2053447f4219915a055c431421194b228bc3468a5a83cf09840d081e70422002435641e784c21b2c0d081e7001208640c18fb90a96076a107c1e70dfa3a620ebc26f058906ce27a867b0f7a1efc35a86b7094e11c20d8c54b1f71066e34d819b0355014626e805083570dbc732419b8c3240fa0cbc4f5089e11ca0bdc24f059a07cc0fa8cdc82df137c12d416d808a231a0b5c9af1352266418e898882cb01143844163808a26e2028c6a100a105760228a7682b30114508414582920c041e54103808a25e2067c68d122d02660228912810b0114425407d808a27aa036c04514d5015e0228a7880972914022c16d02c6040c03e815d0096226402283d080970514042847f0a8a230c02283f1013211941e4806d008a012c3288057117d02160228159019e08bc04240cf912211fc04c80cf008a0d243dd87ab0336230c24688be82bb22b403ec15d00fa1c8c0d88545148201141e889ff020606c402283f10b7628f203ec07d02bb01b4261407d80fa06c4391810313a601140258245045e0cac266835b0ba60e343dd87ab0cba16ac0ae842f003224720aec04506b6174c1c687c10eba13bc2668510820705ac081415b86020522081c1031192040c0ad879f0fcd056e4568103a09a040c0ae884c8207413452540cf808a06ca04cc06d119501f6526806d808a0f4403e809900da0bbc117406d82da01f4036815911cd02660b6807d00da05ac40e407d80fa01b4156407d82da01b4022807d0096056c283848d020641340678f670f720abc2b08e79048a3f3c04c80d10032002c00b8253123a0e7431e860503ae256c14a895482b7011403e804b0a1a040c285904d0b22033c7b38e7901fe0dac04c82530935040e036872280fb06c4036c69d008a01f4025901702f601b203ec0450096058c0b5861f0fcd01b60368045009613942cf8639032d01b6022804b00da405c03e8163044e230a03ec36508de01f4285810280fb01140b1804b00da405c23f406d82d601b42eb865a80db1074036867d02b623aa036c045044e127c0b283f10d261a740ac890f008a143403e806d047a181c68c4165922a056c426415d808a405c025404582d6011209ac2ed05c901160ae8135008a1a3a0aec16b02ca01140d5868902ba12a4349416781ba22fa0b2c0451001057609a8045050d04d6107904d02ba05940b781351159057610780450d12092c0ae81670fe614943f3424b826a0114419420f826a01140b586d4826b04d42eb81ab82d6011432d41358ad6011434940f78026005c09a407586c63f42022c0f70d1201d419c8045041e139433390170c721a241c283630f3501d603a80f70356405c17e41ab841e011607b80450d1206267fc897680eb03dc03a9017044e01142f0407581ee089c022807514bd03de0b680f7031206ac0b1903b115903de14d86890a1a0abc125830101ee083a14dc16d008a29020d5c50d008a06ac1ec829e835710cc3488a7281ef02343f240458d12011414d80f702f709ac1b0879b1ff21bfc1c4830505d606aa022c41d01ee011414d835306721a24536829b06a61cfc0bd80f702c6232c1e48297117d0d4e07b817b05fb058c235417b81ee0a6c0bd854d0f3505ee0bd841d01ee01120bdc17b01ee1e6a0bdc0f70d12035436187b91ece18342e6806901d6102c0bd8163079105ee1a984ed0a1e05ea14dc0f7055908c6181883883d30f54098417b82f608c20e2c1990b6501be5f7806e8333036406e88a682f71c7c39086b70ed210aa07dc70d0db604c207bc0fb01ee405c0cc818881ef03ec24b80fb207603ec224817b083a1a247ee8567206e034434490131d5a00f42d5814f0bee149423180f700d6057447188df11d60b640f440f7900e23fc51b829b01ee071214dc2fd139d07a61908ead206e00f4068829a81f703ec80b850d0d8a11bc34481e9053f056414f42a182ae292a07dc18905421a243cb80fa854301d415043a38c8a) (ReplayFast.packedGroup 6 0x136c0a9805d04de141400780c1040a18ec34483e90036048c7f1826503de177c2478495093218f431a80210752006415482b908be080c03b84510be6023c1068143063d023e0478f1b021a322215cc0871a820ae4196811718fd0cb63be86e50f2a11b46ab42b9822e31ca129c301081d028e12982b901460fca166cc7918fa0ecc63f422f829a226a10cc22f04310a8e0868117191d09fe11280ed120d097e45d88b7116a175444e414191fe29341ac84fd00e205042e9845484b3033c48a4253857238d41da8cb8844f1e4474e8540844301c466b8130841312bc5b5418184de040a0b3c49108f505660ab8155014e059c0ac804b04b2040a0acc18102b20554053815703fe08062478a40830305640a6818102da123c4614181829a059c0ab815903020554053825912ee05340b3815702b206040aa80a704b2080426f81028403402c0814181915a012c52084df2015059e0ac815702ce29040ab848f0095059e0ac8155014e05343538689052a05b41788167041209c402c830d0302040a0b3c22700ae0ccc1789001032e054426982e5059a058c197825e82b305540538157029a065c0ac868902ce08040b680e500da073c02b85990496100408142018d4e059e34484f9023e22b402580e51fc628f44d0844f099e0c94322872a82b305540538157029a08040ac816702a2088419f8a4a8443054419984750dfe0f2412982a709be088453d82cf13dd094e46484dd04410806072816d115a07fc26c833308ea1bfc48283c911220b3c465415980da28f445f82a7066611d437f815914dd059e0cb84d30c8a03bc08f8166832f094c0cb8a3704fe299c15183330402297c196890905e21a9c536838514460d8416789dc865b0a8c0cb8a3704c6094a151c197146e094c35382a31212032c196833902aa029a19cc197146e09fc533814d11720cdc08f825303fe14742808a5f1fc612cc4d789dd070629b4511432d84a6137c0a688b88547065c51b82a3014e3fe44b742a3832e28dc02f815f117109fe0cb8a3704a619a40e382a714ca183445c82a3124203ac13f80cb02be029c0ff8905090a136452f8a5d09ea0afc2bf8e928547094c0cb8a37054e22e40a6890884ff065c0e78a36832f065c11fc169014d08062478252832f065c5338253067608020cbc1970403055c4844197832e058445c419784a625d44ee8fe3135e08fc0cb8a2306d20804781423f8d1a4134532419785ba094c4ba89dd1fc626bc0f2825106460d442ae837c82cf113c27e83e30eca065a0aec16701950546172815c814f08fc4268085209a1f9a042c085014e1fcc11f884d04fe11bc0a88161106509fe196884884b71a8413f423f810a029c3f9823f1066096c346884f0d120a8a12dc23f10663c741968849010a096c06583f10671096e0ea8084847f096c06580a70fe6021449080eb092a211c11f882b2096212415f87550ec2065a11fc25b0196021405387f3092a211c2fd805f0fce176c38b874b057e08fa12dc0a70fe6098c04240a786ba021412d884f054e029a12dc0a7065a212412d8085066e0dac3448a6d10560a5c19c436b810a11944158365866e170a12dc0cb04b60d760ab883284b7021419986a705e2073c23a8385109e20ac1b0814d0fce0394247825b108d0ce624a8846865b123c0424325864a012c351815c864b1a9c3508a4a863302cc3dc41b38c2606ca162ccbd1cba0edc71c42af8fc21afa156c505053f1374350851c82d726dc0b18499053e237c0a6888902aa055c40789a1202e1a9c19b82a7096629b40b589bc853f058c4db829f1112057c0b0880f050e268214fc163092a26d402f904d134226ec19d89bd0d1a0fc414dc1d501950a1e0bf8069124203ac35384950932123c282803f136e26a44d783e30862019c4da40838a0a137424782ed01060c041ee42638d4e08b2130c0d10a1107f619686b903f9097e022839a84b710442ea8848847f123c424423b8a5216a2103ced509c106fe4de878714cd067639d890881c308fc444409f81de03c4478409785b60a042fd865e80bf08ec02f872d004a179202fc365066e129430f904d0476017c2f280e1059a171c22f80110102111c192809f012e33e2070c37f02c9017e040861f0476017c070844701510386070823b04c601f2079c00b001224aa04fcc6d013e3312070c2230102038403d819c81c30d7419c80e1093e08ec14d80f3058a0abc30985d30b8a17543de829f0e3a0394073826081e70a6c1b1835d01c2127c19c825b072a13ac075823b06d61a240df80f3055906fe1b5868905360c6419c80e1093e08ec2e981bf04be11942ea828701ca081a14dc23b06c60d7407083950a16015a12dc35d01c212ea103c1bf04b503ce309846501e6081c3de80e50d6a3a4c14d436b8476059218cc33906c60cdc07f805f063205221aec23b06ba099c0814365847602121aec43f05e21c2c344833901c2127c11d81250bae015c065846507910d4e663810b1b190ce630f823b209a0ce4495805f00120bac16685c708bd0ce617583390476182c081433986720044070823b06a600ac08b860101090d4e11d80e10c3e413419c85c7059a0d4c192808486a70cdc2528cc48673038430f823b088d04e666681171c51038619b833900a6038409c84ad0a8e02d4625433981fe163c19c80ad0bc9)) (q (ReplayFast.packedGroup 6 0x20f415e904d067629641088495091e294c52a83f103aa08f204cc5030d3e00fa04ac7dd1dbe2252021c0430129024e16680931a960ee46a64093876e0ed46ae407d878a34a202cc0591aa101d64a082df12b9016602c8d5280db23ec0a688a880b30ecc6a440578152029a028c3e70b4610da022c975004901060388575089a1c1430686df03d100a60048c94804b01141b9802502a20102012c02502c600a41258057013203b41aa811f008a0144140864500b20594053814d02da12cc07d807c80b31914028802502c60c9c014824b00ae02641aa811f008a0a0434480f9029a029c0b69017032e40443d4872503ca01f40fb8102804b037c02b8099004a05340b64025804a1a24014824b00a20b6c02c402580ae02640228051051205940538025029a05b42118ec880af011402b816500da029c06b816280af015c34e804480db015c022805f02da0474014824b00a20b6c0b280d5014e18340a8807505de19140d1807c80af011402b868902ca029c7fc810280af00a4125805706ae191c028804500be05b4194811d05020a24036807d06921eec38886ab0f060a640f1816302f20cd407c80a700aa009410b406d80ae0144014824b08ca0a542a280de808b0144014824b008a01f407c80a7012601b402b80a108ca151414a406d808a01f407c80a705de024a022c04b008a055c04c80d90142037c014824b00a20b6c03640d9808a00a4125804b00a20b6c06c80f9014e0b941ec806d82c201b206fc0f9014d036601484e8808b00a4025816302ae026402280d90d12059405382e507b213a206cc04b0052092c028816304a2055c04c804506e2142c1a582db026e1cc4380871901be0a54073860d0662173406c40df8e621c0402580290496058c1288157013201141b8850b069619cc06cc2f90581011602580290496014412881e504460c8416d8057014204dc398804501bd028618e82e50d8901460658051009605840b680f90e5a029a028c0cb01f2029c028809906c61d0408140758052092c07580ed01e2026403a829480db05b402cc1510052092c02c84e3068204cc130806c8083029c1928164805303e405382e502a202840658029009605840ab816d0132412c2dd829500da07e41f8402981f2029c0a880a101960cac012864500520d7c1c487810d3a0714185868902c6015c03e816d06b6047406c84d70bbe01141a487bb0da21eac386812d008236b40fa828d1bbd03e60af81691ea205b402f804a8143028402581610e5a05b2050c1510c8a00a41af818108ea39f43c0869d00fa1a24127816300ae0d6c0f2832f00a2026402f804502da0d2408e87bb0f7e1aac381862d032501460a68159202e05b2014c05101420bac025802905ca054436282e7019605840b685bb209601b41f8829481430bac049402980520bac025402980520146053863d02c900a60288f67050a05441728373058e03e416180d5052a028406583f100da16ec014420b8d4e082a085c10b0222349a105c36104d60e2417a8ec912ea3fb20f7c27f044a28820ecc10b190107160e2810283030604175826b1a6d07160e282e9115d071617481a1030209ac31581d883331374172418185d609ac0c0838882f705ec2f441818d4e06020c5c197124a16c44bf418186ce400418182d10342040a0aec83102c21f8a094c1c50332224a063c0cb01b2057205ecf47014d028610586a88047008c0c04093809601460ab8098805305840b6402384ca09c47f180230b9a08642c4820302c21cf2011c49904e23f8c15e826f0046024c132840900520144050848f1d3a028c2fc821881433f8c13886050431024e0118fe304e21a6c361821880bb1024014c4991f45008e011850500b9008e01182650bbe01447f1827109320af471c83b1091e0ea2011c2650bbe3f8c1388023017a00a40498499057a0ecc0508e251f32384a050c1130016358c7cc8d5681273874089800b1abd00a601180bd04ca177c014848f09320ea47294029804609942ef8fe304e2126415e83b300523e641d4800b0906358c0828d8e805318fc72e402384ca177c7f18271004600a404984990579024e1d983b50c7e3322014c57b00520ec41da8da1197900a621780511fc609bc1328271057a124c0148ec71dde0f7a014c0810052044408b8d471b9a03a402a818b19da36a41f78412805307bc6578113190603a402a818b18de325c1f78028804709942ef80511fc609bc13880a10046087c04984430579024e2bd83b104a618bc7708093195e044c6418637092a123c07480ff031604a2049c1171c25008e132826f00a2177c05081ef018e331c1a98dd10222357c01183b11b42394a011c0230102005c04986ae818f09942ef80511fc609bc13880b50886031c15c82bd9166058451742b98c7e094e77182c4818f051c26440a19d8e028477782c48143031c0508353016a110c49b40c78af6069c16580c7043f331c08b8e1c818f02d422180c6841b0f341d442038a462932028c05100bb3f8c1378271099101462828051016a11042218f03028e052c1868369043e122c07f405180ba1254028808f89320e92028c505092a01740918fe304de09c429685290a56156402883e7011e412c02682bd075e00641d0845102ea021c01084c70a32356a047c5550036141402a8253029201de24780fe80bb) (ReplayFast.packedGroup 6 0x13411740cf8026053444940bb82ae02c60c980b1019e01042378915016f00943508ead1106159c2d780bb016e0ebc31b80a2819f010443140b18326010443180230082194406780b1033a032c06180d9121d02c601284df008211040a98917004a02d434484df0882054c011865101623d6c020824f06a213dc06582df06fa1cc43db8679024a2352067c041002623fc0fb8193008200940e881dd050601340f280cf10c607dc0208023004a093c2ab80e502de0cf4766819d121e034401e844f09a21c4c3d787b10eb21bec22e845b0bee0a940bc81fb11ba126406b41e5808224520eec1d103ee11bc02080230202077443288f30aae0b74078819d0b8e35d20eec46f008204040fb8023004a093c43184df0aae0394766819d0b8e243c05d80b709a2054c1a780cf0546083a0e8c1d100260bcc0cc82e705ae07dc0208023004a093c24a863d0c66243c0d584d1069e033c107819d11e2155c2cc81e683a301040fb8914833f035c6bf419382c202c2092c269008214e205ac441048a016c10440b18082004c47f40ad998608f471f405d80ba3952046c06b05b2074202ece3b047a32fa020c08d032e004c02080250a0a008c02e80bb016a18140a58e83062205844d080490152096c056405d80820094282849500ba0a7c0b08041011a065c02484d5008a004c12789d3147a09ac0f281fc815b008c04685c7008a177c009820304d633f2046c041024a009428280450246004c01184db088200fc34481530932123c24a82ad0c7618f431a8199004202341b48f0302920ea405880ad0146006c3b981dd068e0b2427f81ed046e1062046c1610107286c1018a3d14821754526405d804a008c0c940418046068c012818f00ba136c220804104ee091402d903b1b420064358808d123a0f940cf4041804a141402e803f0d1209c40228013049e123c44888ad1196230c19184cb00820f240348e9a80bb00942478271031e017446188cb002622b4022889103320094011849504f609fc0fb80830bbe032c07480c70e7a0b7c6a3427f832e22fc06b85c705fe2324061868d08b2032c16b81170fee32d213dc013008a00c40cc405d804a141426f805d0b0a09dc31d86031b42028c05880b7014909c619d8024811b0094046824504e2052a13bc02504560f04056858a84b7141409184dd0d42096c7618667012217f42b1877484e7045c663427181620064051426f80260862135c0130046095e12b89a083b307640888105191d07660ec8d2c84af13140cb422d86023baa10ac015001e0322104c20900323b120d7cf4d014d068e054816a82ff16dc0ef404b809605a40af812d077e22b20b1c2911ac104f64a182db126904c6004800d05f904b612b89588133101c1f3407d8886009202ec02509be141405d80b50149010627d855e802709c413980250046093c353848f02d6004c102809903ca1a9c02e835f05d629b418188d50082260202ec1e500ba04c2009c02503fe123c353827104e6004c2c282a706ca01ac02ec8d502c62602009c02503fe065c24786a7092a09cc00980b701620164007817f0016017419982f10a42184202ec0c700fa085446a4013804a07fc24a848f0932017400a83a90026028c137812c80bb00940ff81a30046171c3538495091e1264139826b0182017400d83a50032156403f8921045a03fc06580c705d6062c15d405d804a09ac139849903fe1a9c24780c1027a0ea424a827101460174116812c827b04f403f405d80ba18fc24e876f01fa15ea0d1c025006617dc0d7848f03ee0b8c334849504e209cc011824f02d6032c0f28131034629a44878a6f0c261742098ca27145a23c4077813083470c9c13b81a3122d09de14b897684e309cc135893084df1a9c1788637112d03b650d80ed11fd078e0f18a4084cb0794098c131203a15d2130c23f1c8107f606d81fc809f007c2cd804e84b30c3433a425384b223fa042c3bb010909361de808484970edc0424241887a021211fc431010908f61da8084844b0ecc0424221877202120cac4cf0329087e27e822083af0054157405580aa075a108c533053907e624385ee83ef0cfc01241f585be0b7449941e9801632520f1c61514e5071621684a30851068e14082db01da037437c8130833309dc011827a8327123c0b5418f893200920c0c4950a2e144c37a416d847e080a0b2c05f091e0d940804163859e25da016c02d0109054621c8084812b136c0124043808602520a0c12102463c7a06fc113021a34aa02cc0ff1e1603f200fc0df05ca0164220819900460d0c324851b0a263b0c33385ab0b72007c1f384c7026f0fdc2f5845081bf123c172408f81be0212017c53901de00ba045c9d3023a050202cc2e5067e1a8432c808b091e3fa42de86371fc6023c02c813389320ea202cc0e900b212640424059818e0162096c0e9018e024a08ec8ff01de2902081cca3022234f2049c08501261e84126406380c6021207dc18f01f2337c0f98cf281f307c40fa8db681bf38348248e0281470f7c0518084809705a402540d787220212050c479094211da042c0a104821a9c41e808503fe0b8c282851d01ae081426c8263050e296406f88b314a6032c36b8a50810b037c459815f0109039e35380248143028451740df814220f402f8a2e81b3125401240a9891e0092050c02506e6)))) (q (q (ReplayFast.packedGroup 6 0x942818301208100d609280a680030094188851b02e2000401a80a7002602cc1c38f03043100d6012800102e2063c28d8311010200e43838f468003009401a8171092a03a40c78001005a00fa000c025031e146c00080a700420c44324864b00260e1c0ba4001804a00d40b8849501d2063c000864f062e12fc41d80a70026076c767803f02222c8a01fc0c7151100d601281710a36000418d84b9062219242478499204202f4009803f075205dc00482170b8e00d40b5417795460084324864b022e05d41798bd282ab029c0aa825282e312c41e5413b8276029a0a2cfe50049050e01680a6827b0ac4012413b82d20554476825312061194473412f8c361b32096c0130429049e31f8c93021a32c2092c1550a71046609280a6815b02b472c40f9822e044c661800b1ab503de090864b0202121423e8f010cfd032622783a2811b004c1c440778012049a038c23f1a95015e1ba805680c3385c02fc37b1bb2015e1bc8df48097035c0ca4031804a00c40be803100c200c402d805f00ae012c053405786020cf4282814900e2015c0a9877e80e300c4210830100320d14182805b00e239e4273805f091e04ea018c02503aa00c203ac1f5027900c601880250a0a137c07b8075002602347568fdb192a029418080690782038c075800b019210bc22185c700ee412c01183a9032e0f8c03380fb136902360298075804a0cec02f803100ea04b40534075831e00940a2808d00ae137c1e5812f00e201d431f80250062017c07c8f6d0c761612046c02509be052c1e54075806200940a280eb00e2137c02f904d0796015c097801500ea02340a182f72096127c0b88111092a04620b8c27d1935050e65281111a7d01d6012814509be0f2c181814302e2017c089849500e905c60188025028a01c402f8179022e123c07f87a506d232740bb8f02828b137c2828144811b015c0128071071e05c4030808c82f305e482582f71d7e069c6ec823901e905e607f87a506d20b0c7818dd902ef08e413a41718b0a18f405d408d811a111202bc08d0062017c02b815304fa05c208cc173089e04643fe816912a50466267845b0ebe1b3c08c802d0fea200c0ca87f880eb03ac16b848f00ea127c07f84f705a218340b9844f1d2605dc3b180d7099e161a0bbc3fd12a505ce4aa81690ffd05c602f8ead1dc605d46fa41538a36009202bc025011a01c4018805f04fa015a09dc417082a0f940db8727014609f4233408d804a084c009802509be00c407b805f02960d140a982f700b6023409d813d015e171c0bd891a82a70d14009805f2096014c0f480c908860ea428d81cb1be902361a2801305ee016c09d80b30b8e02340c58ddc811b171c08b808d194104ee0098071019204bc07cc0f9022e044c63a40f99932044469d4071801207a202dc0130882016c122800b019100c61df80248007009401883db0ada123c0e1800300e2176475185a3030101c6027856d0b2a070c0cd8e710bba168c05480030301013e2b685971fe23c3c317804e809b0134012403185f602cc0188d1700260bec6f78dcf0172003472d8fa719e605c46db403b88820092018c03b017202cc00980810af2003407c8071006237946778daf02ee3822018c013001a15e407c82fb017202046f78cf31b6e38441ba8173044600c479d40718026086c6fc8e4719f6346c0128dc50a3639cc1bd80711eaa3c0a07cc1bd1c5501c60f8801301020e2446d807102e500ee17d80b9016600ec2bc87850026345c6c2813f19e637bc006821b01f2233408681bd1c2100ee05c80b30026020472d8d171bde33cc6e7803b1b0904ce00980c8824b09040cb40e5822e044c65b800b1aa102c666380b11c85025e172851b1a05013e2a081ab0811010606b823f1c8a0dec6f14023a09a137c0c889b7009e244402f8a41008a279c12880230bfe12545348a7303c6010417080ca8083008c027891100be078c5398a4109be06444db80411d99013e02781571481013e3538188808300f402d8197056e279c0ab80451221008e19d89110046032c2ab815880470a9c52084df032226dc191804f14e612540a9804d14d2110451380dd09a2065c2d880968027008c05480131482055c054802300822442067c0a9148101b6036815702c2217a05dc0cf017608f41128caa819f3814654824b1c31030e10c80c19d5a171a05dcca50442381a05bcd8b047a35f2058c23d1ca501fe26f813a8047008c03f81590161022e099802480ff008c2ab80ce806f18fc21d40238162055c01180130175008e06180b1004a004c05b815701de11bc02084df004603941358441016a054c344808a8047009426f80130332010401185c70476110402d81530b3a080c03f8037075603f46c3407f808201fc06040e5804a02c4077846f0082039434d804d0932089c0808d8481cb004c06180b102ae03bc23780410406177c07e8d90818702c40128157092a032c0928013016202dc15080e5004a0fc40618689016a09aa092c2690026120405840cf808209ba05dc14d115902de06780bb08de02dc05880ef0026008c127812504d205344448265111904960098041099103960098a3c819f02ec23780b7004a02c407780410026033c072804d01b2040407481290aee348a072c0bb00262932067c0b108de02dc05d80cf0026293416d8013004a) (q (ReplayFast.packedGroup 6 0x274c1f1821f01520472037c013078e0142029c2ed01fd01460a9863f0355012603e81b70076065c00980451dc201240a980d90c7e3bec02b8e17030e035c0954049802601f402281b70076065c013842f11fe01fc08f84fd115a01442cb854f0cd62684024806e80a3004c2ca80510c4a07ac2ad4051836e0144034804511fe00ec0cb83e3085e286c06784fd1dae1f4a028c07d00263b8401382471b6601440e080be80a306dc03e803b004e004c092821b01f62682013c18902e201f402980990a5e009c05483a6804f014c04c852f0a5600ec78080130172411400a807d004e018c029807d017200540a9803b208a3c0404c852b0a5e009c0718051010606fc07583e1085e06dc1bd80af00b623fc10f89d281c7398471f824b198502be01d80531e0202642978153010606dc25e805106f6080c02d838b03b1020e0db80b900a6054c009803b208a005403e8e671e020264295852f004e398c041837b00a202bc101805b13a6086429b822901ee03b4682408381c637e2028c013017200ec8228f01013214ac297802702a6169c00a80af00fa011423081e700a20c041b38ec304a602a406c8101027d009e0a980b9007a00ec03e842f0026165c31b82090152036431f862f0cc607c40418e67004e04e40b381e31496191432a813503ae19bc51e80451476113c1218252826b389c08b8cca810702bc00981d9008a06f40eb8369041e020a029c14d028e04d405c807d0026054c054863f0c5e18dc3d083890cc605bc2988533033a176402981d71cd2083c5258213022e332c3298cd08427389c3298e2e841f39a402b837b1bbd075e0098389040606ae02b806080a701140298218826f3d540de41358152054c0a3814d015e075c09b8663036e04d40d581d88367016c0b08045085e232c461873d0365076601d818b044d04de26084bf026d04d60eb80af026a06ae0de836901fd04d60a981470356399c0a681d70202013426084bf01b23cfc3ba852d0a6604d40ba41d782a6051c05c81bf002207620dfc0af033200ec0db8219034e404c11341ab80fa0ea20cec1f1035639c209fc13f06f6343c07184f0827f067409f8212833b013c68a4147836e051a0b7c0a9098212fc0c0414780760534057816f003e3a9c0ce814701b23cfa0cec16f0317069c10c416f80fa00ec02a814d0982171c0b78393029e17ac054845082df053425f803b0b8e02bc01d80a9029708640a5820e82af0c3c18a8123015218bc3598100829b040c1838013061e054c1c3812102460862081c4c700030c24000404b8406055c29c4041808205340db80d90cda01142ef807d03ca004c45680a901aa012c06b874d02de040c0078de682df0a2c0eb837b1c99053602080d9008a0794009818f015208541d480d50096035c0c7823f1c65035645e8613113d012e336825f0ba6223a020c0d50082232c0fa8193028a02bc0a54041919640dc122816f03ba004c0548101029a03640c7804b03fe243c4868041120505360c99037048a069c05c818b037e0762025c0a90046069c06c818f02ae28fc2278157149628ec4d1804b1401035630681c701aa07b41808145043103860ce814d01c108ae0898c7c8353322c64382251919062e0d390370b8d05ee15981988257243c0ab8a3c8183069c0604055831605ec0958055023202a431e83ad01ca38320c5c44500ab054c0bd812b075604b4009817b0b8e069c09580e7015218f431d818b0c5a028c02a8009026208ac11780fd01fe01140d4422f82920862115c30104b1089e0ce815704ad058e1498162842f054405342139af2013e51e80d7032d00960278024841f096c01240238046009205ac0b5004905fe0bf802482cb059401241e983d2009202cc059004906060c0802484173b1401242098f860092014c0290049081e1058024840b098c012420186ca00920b7c16f0049066e0cd8024835706ac01241ff8c0600920fec2a7004907ee2b2802483eb161401241f18a8200920efc1df004907b6732802483cf0fb401241c7838e00920f2c205004903d607a802483bb19dc01241d592420092019c03300490746441802483973fa401241c59fb600920e1ceb9004906f67818024836f07fc01241a79fc600920ccc22b0049065677a802483273254012414b829600920c8c49d0049062e28a80248313144c012417d8a0a00920bdc6a1004905e634d802482ef147401241718a2e00920b5c23f032d049606d80cc81c732741258de081b7024400f812a8193009426d856d1ad639dc2ee4081804a136c2b6820680b7009419d80d9004a08040128a4d09f601141018a3d08de113c041836907823c0c0758069031e016c52584730ece1adc156842f0389016e02d8025115a290451e844f149a13dc022801301b602041b485df04060ea41e08f0301d601a42398df11aae1d9c00580190022005c35b8cbd1c7233d46dc85b503890206022808280b700945208a3d089e3f8c02d89a1032e035c0ca829a80ff009402288ff09fa047c220819707c60204057807f192a3ab407180cb01a2292c51e84d30192123c0114081804a3f8c4d08441032e004c04080b91d5a3f6c26285c706020c141248603000502060128603004a004c05f803d008a23fc27e811f0882065c221842f00df00941f1848f092a0ea45208a3d089e133c06b806e807f) (ReplayFast.packedGroup 6 0xe40dc80af016502d62ef80350af502ce0e385df0006063c22281d501ce0e240008171031202a401c81d30372083432085810a3e022401f81210386101c2f58180807f039c1c48003031e00e4136800b007d02262ef8113020a00d46bb403f815200240ea8171031200fc0078089038e177c05a408983aa02cc0448cd5016b00d46a3810d1a5d02260738f110322022408d856e816710240c8839e807f171c01f80e11a8902be11a828e814b062407f80fd06be0e5204bc2b51b42350408b8c7a810f00ec0848d78810701f40418107022a35ca041c07d194e0424644406f815201ba03ec0971aa501be06c80730106006400d807d014a170431a804b812a01ba024c1190092012a03ec0af01b201cc6d0801900fa003c04340af83fe01ca055c03101f9021e043888518f5029617382a8813b131c04cc77503f2190204bcc7b0442354203fc0d5118101f6096807380e6002c03e8da10076044c02d803101b2021c173808280fb01f4004807f001207a4264407f8026081c062403b8076354203ec03900e736840514071835202dc12582211af501be07e806382fa05da02dc05b1c19017e0018013009f013c6f5405b9c0608947074057801a0aa202ac6ef00a302540bb404f9bc208f464e404b845632a2024c111022e350a020c0510092012c020811100323552025c0510092045c31f8e108093014465d404782e206241d2852d0a560f0c1f38102808b000c22280a71e1210340e18f4c808338dc72d824b197500fe0c7810d1a4e045c0868c7105ae3eec698803f1a52000c17d80090312054c01c8d2f03263364699867f0cde0de402384690a4d00fe086811718e2003c01f82251f32037a01fc10d1a4900ee6a982251a91009e72f8041004e395c1128e3c804f010401f8e5f000600e40a980270a7a39ac01d8e15055607246f98dbb06f600240228cf68077044c01d40279c9e01247058113004d01260018039055607246f48db106f614fc0048cf1008b02740c6878a8083003c01fce5f007e33041108e56807f000c0a18cc08077002c6ac40278016353a010c30f060e0e140a04005800602a41d48021007605ac013863f0c66028c72b800502b20b9c179803f03ea235201fc2190016016c0b080408077079405a8218804f0084001801301520ea406c816b07ae013c7194021800604b2002c00301b2004c002821901d2031c0f2805b032e08540b088bf01ae01c2002c0cb0152083400180d90026069c05a81f50046068c0cb82150256113c26780d701ba116c3ad8749004200f4055802704aa00146f0816b03e60fea013c197044e171c1304021832e3ab4061822704c1007e07482b4800700ec03e80030042007c2048098803f009c00180190326017a001c021002601f4013803b032e00fc02581530092015400180450632177a001c0210096004c03e80270076065c01f81530092015400181b703b2086400f87d080ab015431f806301c5015602b8e170922061c1fa8ce68097008401d80db1ef2012c2e3807d00aa1f4402fc045017d012e01d802101b63de402281b7031500fe01d8197036e0f8c02d88ff09fa047c01085cd00fa10bc01f804901522904212875101b2065c51e804f099e113c5f78728809301f47df403f836e016c05c4021815201f4010803b004e004c06c80ae8043004c03e804900e6008402f803f00c602cc037834d031205c434481b7004e012c36181bd014a0da40b083c9015206ca025c01300e6008402f803f036e009c01d837b0432030475681d91bdd00fe0db805b043200ec0db805b00de088c010805f004e069c0608ead038a095c01f804b1cc501be010805f00e601240db807d0026025c022806f00c601fc10c40cf81b2013a05fc1b7043101fe0db807e80df025c022806e812f008402f8073036e00ec0cb807d0026274c04b80d701b2279204bc37b1bc1018e1bd806280e7025c00d8021009206dc00980bf008a016c0b0800f00e600c443c40bf836e02e601382190032064a039c17d03b6078403981ac815f0e94296852b08a202e204bc02100be054c0db80270076025c10c81a701823ab41138e66812f01f4024802100be054c07180b3031205c40db80270026011402d80a502c2224409b848880bf01f41d5402180be004c03e803b036e02bc0a9804901520ea407180b3004215f431986230912091c70b839713a5008603e80130076009c0db8171031202bc02f8153009202a41d480e30166036c01080d9001a086c04b80bf008a016c0de80a502c20a2c00583690082380205fc1b70076065c03e812b03b2035c7254097a026052a02fc03b036e054c06d805f2026025c10c862901ed017e294852f02a6033c0db803b01b60364054804900fa02bc05f81e300be160407b81d901da398c0d2804a81ef01240db8529007602fc2c0852f02a6033c0b8801300fa009c0c480af008a016c0b0837b06f2018c0598199037a0294005854906d21cf40208e3080bf004c03e803b036e02bc0a980db0c66188c076805f00b503b60db803b032e01f409581d90202027c0cf40cf811207c205fc07d00a302a41d44049809215c40db80130b2601444ac40b9831205c41f3801d020502be294809981b20e92024c04902f218bc0f84083815203fa037c1b7004e07a410c4049809206dc01d8197085e01bc02d88ff0406))) (q (q (ReplayFast.packedGroup 6 0x6742ee830f07ca05bc8274009803a18ec015800d012a007431d80a90022002403181008013063c00d80a9003a1e8431d8011001202b4047800d000e0134011802d034206ec040804f06ee080c0538151016100b600e80230ae6063c00d863b001a033402a4023809a063c00d80a9003a1e8431d8011001202b43178637001a001c011802f05a20c0c016402f809a063c00d801d0c7600240568637001a001c180802d81a605d2011c04d031e006c054801d0f4218ec0088009015a18bc31b800d012a16542c98157004600b422584b502ed00b600e8637001a001c29a817f02a9008e501800d012a03640be8369025e3cfc371853480130074006801b031e02a407f8039001203f41b481c10b2a164c105812f0b590046054818f003a1e84011800b002235cc0828d4080230074011818f005a0364017800b01521e8400880770212085c6a8401180360074011818f005a00e4006862f0c76165401b80810016070400980a90f4218dc00381f503a201e40328247002208746b74037833603240f8402f803a008c0c7802d007218dc0c24011821200440178d68805b007431d802b831e001c00240238152063c00e87a100360224086808e803b006c0c780230146368400e80708047006c0c780a9041a016c005808a803b043405d4011810e078a006c01f0036003400e8d79031e0044006801d0c7636246b98379000e033a009c0131f610076008803f000e02a4016802300560074036863b0c6e006c0c780ef01e2010c041816110ca2164026886700161a34056401d8056008c008862f001a006c06c8043003a0974074402b802218ec003818f015200ac002849e805700ac00ec011031e006c01f863b005a007404780ad021e0ddc02f8119196d0076008802d0c7618dc01f8007031e00dc0e680050016046402b86af003a032a01bc0390026002c02b807500c100ae0778023005a0034015817d07d500ae0c780d9121e035c0b0885c804700b4008863b0c5e18dc01f800d0036063c05480d903ea053c01180ef121e00ac06b81ef121600dc11880ad07e2002c3d988e88057004431d803f03ea0364054802301de243c31b814f0c5e003400d818f005607bc48584d1007900ae00d80a90046010c068863b03ea0364077890f089e160c0c784cf08b61d6c3a18041005608fc12640439c0604246a4403d889e160c118803d08b61d6c3a184a50083023c0878084807b03440a2402d802218ec31786370b0600fc0068007031e02a406c804103ea053c01180ef083e243c47b89010462113c06b84cf005a1d6c15f845b0d02239a016c7430e9200f43f88241005a093201ec1a7038a236c01e83e307fd008e011849e8083004401f801b031e010431b801b000e063c06c80d1021204a402b808e80830434047800b1a8100de0f7890b009a1a3448640339b0200cc6bc4011831e006c01f805b001a04340b58d80801b00fc0064001800205c40c481530152036404c8102801b006c0c780a90022010401c80ff0016002400680fd06d2064c024808b0c6e18bc0e980370382046416886af00ba04c40b1804319b5022e089803a80bb03640634049831e00e400d80d900b6350401b80c680830044005801b000e063c024804100b5012600d8007031e044c01d80418c76063c00240118036063c054808f008204cc008811301250106020818f0036028c31b808f000e02a4024811901fe013402e80830362171c139818302d9020e06c81f703a203a202ec54b0626165c0e580908083063c00d80a30c7602b431b805d011e077c0208653000e0de452540518196292c15f8a3c806f18bc31b8037046606d411640479b0608846c0401d82c6246200dc0070036000c00a801903263c7c00d800102e206240a9801d031e02a406c805106d205240de8083008e100c04e4083800205c40c48003031e036477d854f080601ec2638f3f0a6208442cb40518036000c0c480a900a1006e0548083003605f4096805181fe05ea00dc08302fa0144096818f003501460c780d90c76014477d401b801e05f41b48149037a006c03786ed00f5020e0ff8082810f03bc1294083800e0862025c1210246000c78f401d8242048c0038015003a004c78f4007800e007e054808a800f039c046804b003e075400380a9031e036404180a30c5e127c0438089013e080422940899b02322411e8d78810f023c0438d27022a3222043c10f010d020e073808d003e075405480d90036020c3178019006e077424f80c71a4e027c1af82d28107063c073808d0096007c00380190105021e0848c7a80ef031c693404b832a02a40c7803903a6002c106801f000e063c007803b00b604240438d81006708946c1401f800e039c054818f003e03f40be8363071205dc1c28013012a0464181803901fe003c81581d301ca016a00fc165000e039c0c780a901b20e24019801301d2012c024400781ce001c0b280d9006603a4054818f003e031c04b403f800604f2019c0e70152081423a8100803f0e24001803904ce0292003c0e7031e0364003838900060d841339019070a00e4199801e800f000c0c7844502e20364059803303fa073c0c8861d01d23de400382b5001e002420d4033816618a4019818f03aa039c1c48171000602d401c81b9015e022401f833700ed02ce0ea80e70712000c0c781c7016a) (ReplayFast.packedGroup 5 0x3222001c01f000600040c780090072002c17a800d00523c7a006c0030012001c0c4817a801300340048011002600540c980030179004e00080a905d603fc0ea4011831e0112004c003001a00240ee8145035e062400080a90062014c0ad4009801a000c00086390c6618fc0c780a901b2009c0048f1f07020044176801302e5004600880138026354c63d824b1a91004e0888cbf08ae32ca008c15d02be01fa004c0010c7e063c00680a905d603fc0858009020a31ea006c0010c7e063c00c800d002600440044013800202a406c801305ce03fa009c0ab01d1004600680a9000218e4041863f0c7a063c00c80e30006127c06c80ef00220bac02682e701d200c412940118002000c054849f01e20044178806b0179004600180a9093e03c406c806b01d10036000863f031e006400180a9093e036417982ed01d203fc1b680099b0632241258d78800f00040c780a900a600e2000c00700120624009801b00023c547a64001803a00240a980030042004400680a90002101c0c981c500160c0407e80ff002e1c9c3768030803b006c0b4815f0012054c00180210026173400880070152127c0c4842f01b23c7c4538f1509ea113c075800108e60f841fc87668037002400180a6802702a40c783a9003a008c009801b194d008e0048003000e029c7a6816905aa293200dc0090006001c053815f02d2008c45640138152063c00d80090006054c006801101b2001c1d48013004a19bc24f8379021a0284053815f0ec622b43ab83d3206a0142012c0f91c2d008e0058028803b02a40c7801b00220ea408b8e0f0496380a009c0131cba092c71c4013802632f4709800b0226355a009c20d1b42172465740118022004c004800300f606640098009000602a403d80588023004c317801103f60034004800702a6000c78f90351cf209e410e8155006a37fa009c0110152063c00481890006007436c821101fe026c009802b00120624054862f003a063c00686d9042203fc04d801103f6054c00180071e3e40d40aa40138026070403c8246803b00b40758009001a02a40038025003a008c1f283e10006127c21780d901fa03d4034802f006e019c0ae403782be05a403388a6805f00c40e28303107500b631b8009001a001c012801d004610140ef8189013618bc00881fb015200240038003093e3c7c0e286f7046204ea015c0a9031e00243d08153024e045c70b402581520034004800701b2101c2288023831202540124011801a00240c48095000e15b400885d907ca008c012c04b0205008e0088ea3003b02a406c84508023063c0068009004a16542b6862f0312054c04a819b03da)) (q (ReplayFast.packedGroup 2 0x431f818f0152001c1d48019001a01f40828008800f003c002c003000218fc0c780a90022001400580070025001600a8001031e18f400240158022000c000863f031e02a406c82f105ea03cc03980e90027083401981050075004600080030c7e007c051400d8006000431f818f0152014c0374009808e) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25664 : (runProg 6 (evenMask 217) (s25664,get4 s25664 0) p25664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h16 h20 h35 h39 h56 h66 h76 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25664 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1121,Z5607,Z1121,Z1121⟩,⟨Z1950,Z6556,Z1950,Z1950⟩,⟨(R u124 Z2983 124),Z7687,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z353,Z5091,Z353,Z353⟩,⟨(R u29 Z1255 29),Z5954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2223 108),Z6759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3259⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z5266,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z7039,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩,⟨⟨Z920,(R (R (R Z5414 u20 20) u56 56) u120 120),Z920,Z920⟩,⟨(R Z1653 u80 80),Z6396,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,(R Z7362 u35 35),Z2626,Z2626⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4829,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,Z5674,Z1147,Z1147⟩,⟨(R u39 Z1986 39),(R Z6592 u35 35),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u124 Z3032 124),Z7711,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z369,(R (R Z5134 u56 56) u120 120),Z369,Z369⟩,⟨Z1349,(R Z5994 u35 35),Z1349,Z1349⟩,⟨(R u45 Z2302 45),Z6824,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5320 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z6198 u35 35),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z7169,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3578⟩,⟨⟨Z967,(R (R Z5460 u56 56) u120 120),Z967,Z967⟩,⟨(R u66 Z1754 66),Z6438,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2714 113),Z7504,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3855⟩⟩,⟨⟨⟨Z256,(R (R Z4872 u56 56) u120 120),Z256,Z256⟩,⟨Z1193,(R (R Z5739 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2071,Z6660,Z2071,Z2071⟩,⟨(R u124 Z3100 124),Z7743,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z401 u80 80),Z5177,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1393,Z6034,Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R Z6854 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨Z750,(R Z5351 u20 20),Z750,Z750⟩,⟨(R u93 Z1534 93),Z6252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R Z7239 u35 35),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩,⟨⟨Z1025,Z5512,Z1025,Z1025⟩,⟨(R u108 Z1846 108),Z6478,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2781 u120 120),Z7543,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5068,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1228,(R (R Z5807 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2165 108),Z6704,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3195,(R Z7786 u35 35),Z3195,Z3195⟩⟩,⟨⟨(R u66 Z502 66),Z5226,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6082,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2361 109),Z6971,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3488⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5376 u20 20),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1581 93),Z6354,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z7269,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩,⟨⟨Z1041,Z5558,Z1041,Z1041⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7643 u35 35),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4802,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1133,(R (R Z5621 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1956,Z6564,Z1956,Z1956⟩,⟨(R u124 Z2988 124),Z7692,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z357,(R (R Z5098 u56 56) u120 120),Z357,Z357⟩,⟨Z1307,Z5964,Z1307,Z1307⟩,⟨Z2235,(R Z6770 u35 35),Z2235,Z2235⟩,Z3264⟩,⟨⟨(R u12 Z568 12),(R (R Z5281 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),Z6154,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z7085,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3546⟩,⟨⟨(R u66 Z925 66),(R (R Z5427 u56 56) u120 120),(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R Z1657 u80 80),Z6410,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7369 u35 35),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4844,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R (R Z5698 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u39 (R Z2000 u35 35) 39),Z6606,(R u39 (R Z2000 u35 35) 39),(R u39 (R Z2000 u35 35) 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7724,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z373 16),Z5142,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1357,Z6006,Z1357,Z1357⟩,⟨(R u45 Z2310 45),Z6831,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3314 u120 120)⟩,⟨⟨Z688,(R Z5328 u20 20),Z688,Z688⟩,⟨(R u29 Z1506 29),Z6210,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z7180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z5469 u56 56) u120 120),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z6448,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2731,Z7518,Z2731,Z2731⟩,Z3873⟩⟩,⟨⟨⟨Z267,(R (R Z4890 u56 56) u120 120),Z267,Z267⟩,⟨Z1198,Z5746,Z1198,Z1198⟩,⟨(R (R Z2081 u103 103) u120 120),Z6672,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7761,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z5188 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1400,Z6050,Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3375⟩,⟨⟨(R Z773 u80 80),(R Z5358 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R Z6260 u35 35),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z7248 u35 35),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩,⟨⟨Z1029,Z5527,Z1029,Z1029⟩,⟨Z1851,Z6490,Z1851,Z1851⟩,⟨Z2785,Z7577,Z2785,Z2785⟩,(R Z4253 u20 20)⟩⟩,⟨⟨⟨Z300,(R Z5073 u20 20),Z300,Z300⟩,⟨Z1233,(R (R Z5839 u56 56) u120 120),Z1233,Z1233⟩,⟨(R u108 Z2176 108),Z6720,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3208,(R Z7793 u35 35),Z3208,Z3208⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),Z5238,(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨Z1444,Z6094,Z1444,Z1444⟩,⟨(R u109 Z2365 109),Z6984,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3496⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z5381 u20 20),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1591 93),Z6362,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),Z7289,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩,⟨⟨(R u93 Z1077 93),Z5576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6530,Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z7650,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4812,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1138,(R (R Z5643 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1967,(R Z6572 u35 35),Z1967,Z1967⟩,⟨Z3017,(R Z7700 u35 35),Z3017,Z3017⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z5111 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1321,Z5978,Z1321,Z1321⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6775,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3280⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5299 u56 56) u120 120),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1492 93),Z6178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u44 44),Z7114,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3564⟩,⟨⟨(R Z931 u81 81),(R (R Z5439 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z6418,Z1723,Z1723⟩,⟨(R u124 Z2662 124),Z7388,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4852,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1169,Z5718,Z1169,Z1169⟩,⟨(R u39 Z2031 39),Z6614,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3087 124),Z7728,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z385,Z5148,Z385,Z385⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6838,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3320⟩,⟨⟨Z716,(R (R (R Z5336 u20 20) u56 56) u120 120),Z716,Z716⟩,⟨(R u29 Z1510 29),Z6224,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z7186,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨Z1017,Z5479,Z1017,Z1017⟩,⟨Z1818,(R Z6458 u35 35),Z1818,Z1818⟩,⟨Z2754,Z7529,Z2754,Z2754⟩,Z3877⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4903,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨Z1203,(R (R Z5757 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R Z2133 u73 73) u97 97),Z6682,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3158,(R Z7770 u35 35),Z3158,Z3158⟩⟩,⟨⟨Z459,(R Z5197 u20 20),Z459,Z459⟩,⟨Z1408,Z6062,Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6878,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R u16 Z780 16),(R Z5363 u20 20),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1557 29),Z6272,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z7257 u35 35),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩,⟨⟨Z1033,Z5537,Z1033,Z1033⟩,⟨(R u108 Z1855 108),(R Z6498 u35 35),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2805,Z7608,Z2805,Z2805⟩,Z4315⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z5077 u20 20),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1241,(R (R Z5853 u56 56) u120 120),Z1241,Z1241⟩,⟨(R (R Z2210 u35 35) u44 44),Z6748,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3228,Z7835,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5254 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1452 124),Z6114,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2385 45),Z6999,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R Z6368 u35 35),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),Z7337,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3738⟩,⟨⟨Z1107,(R (R Z5583 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1940,(R Z6536 u35 35),Z1940,Z1940⟩,⟨(R u113 Z2934 113),(R Z7656 u35 35),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z4822 u56 56) u120 120),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1143,Z5658,Z1143,Z1143⟩,⟨Z1974,(R Z6584 u35 35),Z1974,Z1974⟩,⟨(R u124 Z3026 124),Z7706,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z365,(R (R Z5123 u56 56) u120 120),Z365,Z365⟩,⟨Z1328,Z5986,Z1328,Z1328⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6818,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3294⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z5313 u20 20),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u93 Z1496 93),Z6186,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2473 108),Z7151,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3572⟩,⟨⟨(R Z958 u20 20),(R (R Z5450 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1736 u2 2),Z6430,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2681,(R Z7492 u35 35),Z2681,Z2681⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4859,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1180,Z5723,Z1180,Z1180⟩,⟨(R u39 Z2037 39),Z6628,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7737 u35 35),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z392,(R (R Z5161 u56 56) u120 120),Z392,Z392⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z6850 u35 35),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R Z721 u80 80),(R Z5343 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),Z6238,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩,⟨⟨Z1021,(R (R Z5499 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1837,Z6470,Z1837,Z1837⟩,⟨Z2769,(R Z7535 u35 35),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z5061,Z287,Z287⟩,⟨(R Z1222 u20 20),(R (R Z5784 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2157 u44 44),Z6692,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3180,(R Z7775 u35 35),Z3180,Z3180⟩⟩,⟨⟨(R u12 Z471 12),Z5208,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1414,Z6070,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6901,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1567 29),Z6280,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z7263 u35 35),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨Z1037,Z5552,Z1037,Z1037⟩,⟨(R u108 Z1862 108),Z6510,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7634 u35 35),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4753⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z5084 u20 20) u56 56) u120 120),(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨(R Z1251 u120 120),(R (R Z5865 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6754,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3235⟩,⟨⟨Z557,Z5261,Z557,Z557⟩,⟨(R u29 Z1470 29),Z6130,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z7011,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩,⟨⟨Z883,(R (R (R Z5408 u20 20) u56 56) u120 120),Z883,Z883⟩,⟨(R u16 Z1625 16),Z6386,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2614 113),(R Z7353 u35 35),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩,⟨⟨Z1117,Z5599,Z1117,Z1117⟩,⟨Z1946,Z6548,Z1946,Z1946⟩,⟨Z2953,Z7673,Z2953,Z2953⟩,(R Z4786 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4797 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1125,Z5608,Z1125,Z1125⟩,⟨Z1951,Z6558,Z1951,Z1951⟩,⟨(R u124 Z2984 124),(R Z7688 u35 35),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z354,Z5092,Z354,Z354⟩,⟨(R u93 Z1281 93),Z5956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2224 108),Z6760,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3260⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5267,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u93 Z1485 93),Z6148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z7054,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3540⟩,⟨⟨(R u66 Z921 66),(R Z5417 u20 20),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1654,Z6400,Z1654,Z1654⟩,⟨Z2628,(R Z7364 u35 35),Z2628,Z2628⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5676 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u39 Z1987 39),(R Z6596 u35 35),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3034 124),Z7718,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z370 16),Z5138,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1354,(R Z5996 u35 35),Z1354,Z1354⟩,⟨(R u45 Z2303 45),Z6825,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5322 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R Z6200 u35 35),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z7177,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3582⟩,⟨⟨Z971,Z5463,Z971,Z971⟩,⟨(R u66 Z1756 66),Z6440,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2719 113),(R Z7513 u35 35),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨Z261,Z4874,Z261,Z261⟩,⟨Z1195,Z5741,Z1195,Z1195⟩,⟨Z2074,Z6662,Z2074,Z2074⟩,⟨Z3105,Z7744,Z3105,Z3105⟩⟩,⟨⟨Z402,(R (R Z5179 u56 56) u120 120),Z402,Z402⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6855 u35 35),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨Z767,(R Z5352 u20 20),Z767,Z767⟩,⟨(R u93 Z1535 93),Z6254,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),Z7240,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩,⟨⟨Z1026,Z5516,Z1026,Z1026⟩,⟨Z1847,Z6482,Z1847,Z1847⟩,⟨(R Z2782 u120 120),Z7544,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5069 u56 56) u120 120),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1229,Z5809,Z1229,Z1229⟩,⟨(R u108 Z2166 108),Z6708,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3205,(R Z7787 u35 35),Z3205,Z3205⟩⟩,⟨⟨(R u66 Z503 66),(R (R Z5231 u56 56) u120 120),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1440,Z6084,Z1440,Z1440⟩,⟨(R u109 Z2362 109),(R Z6973 u35 35),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3489⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z5377 u20 20),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1582 93),Z6356,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z7279,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3718⟩,⟨⟨Z1042,Z5567,Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6520,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2839 u103 103),Z7644,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4803,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1134,(R (R Z5634 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1962,Z6565,Z1962,Z1962⟩,⟨Z2997,Z7695,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z358 16),Z5101,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1309,Z5966,Z1309,Z1309⟩,⟨(R u108 Z2269 108),Z6771,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3267⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5283,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1489 93),Z6156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z7086 u35 35),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3547⟩,⟨⟨(R u66 Z926 66),Z5434,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1658 u80 80),Z6412,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7371,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R (R Z4845 u56 56) u120 120),Z141,Z141⟩,⟨Z1160,(R (R Z5703 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u39 Z2001 39),Z6608,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3083 124),Z7725,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z380,Z5143,Z380,Z380⟩,⟨Z1358,Z6008,Z1358,Z1358⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨Z689,(R Z5329 u20 20),Z689,Z689⟩,⟨(R u29 Z1507 29),Z6214,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z7182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5474,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6450,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2734,(R Z7522 u35 35),Z2734,Z2734⟩,Z3874⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4894 u56 56) u120 120),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1199,(R (R Z5748 u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z2082 u120 120),Z6673,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7762,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5189 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z6054,Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z6874,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),Z6262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z7249,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨Z1030,(R (R Z5528 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u108 Z1852 108),Z6492,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2786 u120 120),Z7583,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4277 u20 20)⟩⟩,⟨⟨⟨Z308,(R Z5074 u20 20),Z308,Z308⟩,⟨Z1235,(R (R Z5843 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2178 108),Z6723,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3209,(R Z7796 u35 35),Z3209,Z3209⟩⟩,⟨⟨Z512,(R (R Z5243 u56 56) u120 120),Z512,Z512⟩,⟨(R u124 Z1446 124),Z6100,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2382,Z6987,Z2382,Z2382⟩,Z3498⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z5384 u20 20),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1592 93),(R Z6365 u35 35),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z7311 u35 35),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3733⟩,⟨⟨(R u93 Z1083 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z6532,Z1930,Z1930⟩,⟨(R u113 Z2927 113),(R Z7652 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4816,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1139,(R (R Z5648 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1971,(R Z6578 u35 35),Z1971,Z1971⟩,⟨Z3018,(R Z7701 u35 35),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z362 16),Z5116,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R u108 Z2279 108),Z6778,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R Z3290 u56 56) u60 60)⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z5303 u56 56) u120 120),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1493 93),Z6180,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2466 108),Z7117,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3566⟩,⟨⟨Z936,Z5441,Z936,Z936⟩,⟨Z1733,Z6420,Z1733,Z1733⟩,⟨(R u124 Z2663 124),Z7390,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R Z4855 u56 56) u120 120),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1170,Z5719,Z1170,Z1170⟩,⟨(R u39 Z2032 39),Z6616,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7733 u35 35),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z386,(R (R Z5153 u56 56) u120 120),Z386,Z386⟩,⟨Z1369,Z6016,Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z6839 u35 35),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩,⟨⟨(R Z718 u80 80),(R Z5340 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z6226,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7187,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨Z1018,Z5489,Z1018,Z1018⟩,⟨Z1830,(R Z6460 u35 35),Z1830,Z1830⟩,⟨(R Z2756 u56 56),(R Z7531 u35 35),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z5057 u20 20),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1204,(R (R Z5770 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2136,Z6685,Z2136,Z2136⟩,⟨Z3169,(R Z7772 u35 35),Z3169,Z3169⟩⟩,⟨⟨(R u12 Z460 12),(R Z5198 u20 20),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z6887,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨(R u16 Z781 16),(R Z5364 u20 20),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1564 29),Z6274,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z7259 u35 35),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨Z1034,(R (R Z5538 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u108 Z1858 108),(R Z6500 u35 35),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u39 Z2807 39),Z7625,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4319⟩⟩,⟨⟨⟨Z321,(R Z5078 u20 20),Z321,Z321⟩,⟨Z1244,(R (R Z5858 u56 56) u120 120),Z1244,Z1244⟩,⟨(R (R Z2211 u35 35) u44 44),Z6750,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z3229,Z7836,Z3229,Z3229⟩⟩,⟨⟨Z524,Z5256,Z524,Z524⟩,⟨(R u124 Z1454 124),Z6118,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2386 45),(R Z7004 u35 35),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5389 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6378,Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z7344 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3739⟩,⟨⟨Z1108,Z5587,Z1108,Z1108⟩,⟨Z1941,Z6538,Z1941,Z1941⟩,⟨(R u113 Z2939 113),(R Z7658 u35 35),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4826,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1144,(R (R Z5659 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1975,(R Z6586 u35 35),Z1975,Z1975⟩,⟨(R u124 Z3029 124),Z7707,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z366,Z5127,Z366,Z366⟩,⟨Z1330,Z5988,Z1330,Z1330⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6819,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z618,(R Z5316 u20 20),Z618,Z618⟩,⟨(R u93 Z1497 93),Z6188,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2478 108),Z7158,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3574⟩,⟨⟨(R Z959 u20 20),Z5455,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1737 u2 2),Z6432,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2682 49),Z7493,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨(R u39 Z2039 39),Z6654,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7738 u35 35),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z395,Z5164,Z395,Z395⟩,⟨Z1383,Z6024,Z1383,Z1383⟩,⟨(R u109 Z2321 109),(R Z6851 u35 35),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨Z722,(R Z5345 u20 20),Z722,Z722⟩,⟨(R u93 Z1531 93),Z6242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7227,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩,⟨⟨Z1022,(R (R Z5504 u56 56) u120 120),Z1022,Z1022⟩,⟨(R (R Z1842 u35 35) u44 44),Z6472,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2777,(R Z7537 u35 35),Z2777,Z2777⟩,Z3882⟩⟩,⟨⟨⟨Z288,Z5062,Z288,Z288⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5785 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2158 u44 44),Z6694,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3181,(R Z7782 u35 35),Z3181,Z3181⟩⟩,⟨⟨(R u12 Z472 12),Z5211,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z6072,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2357 109),Z6909,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R u16 Z786 16),(R Z5371 u20 20),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1568 29),Z6288,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),(R Z7264 u35 35),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3712⟩,⟨⟨Z1038,Z5554,Z1038,Z1038⟩,⟨Z1863,Z6512,Z1863,Z1863⟩,⟨(R Z2835 u120 120),Z7635,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4754⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z5086 u20 20),(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R Z1252 u120 120),(R (R Z5871 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2218 108),(R Z6755 u35 35),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3237⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z5262,(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1473 29),(R Z6134 u35 35),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7022,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3531⟩,⟨⟨(R (R Z904 u2 2) u20 20),(R Z5410 u20 20),(R (R Z904 u2 2) u20 20),(R (R Z904 u2 2) u20 20)⟩,⟨(R u16 Z1626 16),Z6390,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2615 113),Z7354,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩,⟨⟨Z1118,Z5601,Z1118,Z1118⟩,⟨Z1947,Z6550,Z1947,Z1947⟩,⟨Z2965,Z7680,Z2965,Z2965⟩,(R Z4789 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1128,(R (R Z5613 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1953,Z6560,Z1953,Z1953⟩,⟨(R u124 Z2985 124),Z7689,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z355 16),Z5093,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),Z5958,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2225 108),Z6768,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3261⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z5273 u56 56) u120 120),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1486 93),Z6149,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z7059 u35 35),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3542⟩,⟨⟨(R u66 Z923 66),Z5418,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R Z1655 u80 80),Z6402,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7365 u35 35),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4833,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R (R Z5689 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 (R Z1998 u35 35) 39),(R Z6598 u35 35),(R u39 (R Z1998 u35 35) 39),(R u39 (R Z1998 u35 35) 39)⟩,⟨Z3038,Z7719,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z371 16),Z5139,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1355,Z5998,Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z6829,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3306⟩,⟨⟨Z671,(R (R (R Z5323 u20 20) u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1504 29),Z6202,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2503 49),Z7178,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3589⟩,⟨⟨Z980,Z5464,Z980,Z980⟩,⟨(R Z1759 u97 97),Z6442,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2720 113),Z7514,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4884,Z262,Z262⟩,⟨Z1196,(R (R Z5743 u56 56) u120 120),Z1196,Z1196⟩,⟨(R (R Z2079 u103 103) u120 120),Z6664,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7747,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z403 u80 80),Z5181,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1395,Z6046,Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z6858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R Z771 u80 80),(R Z5353 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1536 93),Z6256,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),Z7243,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩,⟨⟨Z1027,(R (R Z5517 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u108 Z1849 108),Z6484,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2783 u120 120),Z7552,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3887⟩⟩,⟨⟨⟨Z293,Z5071,Z293,Z293⟩,⟨Z1230,(R (R Z5812 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u108 Z2174 108),Z6712,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3206,(R Z7789 u35 35),Z3206,Z3206⟩⟩,⟨⟨Z504,Z5235,Z504,Z504⟩,⟨Z1441,Z6086,Z1441,Z1441⟩,⟨(R u109 Z2363 109),Z6974,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩,⟨⟨(R u16 Z792 16),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1583 93),Z6358,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z7284,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨(R u29 Z1044 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z6524,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2893,Z7647,Z2893,Z2893⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4804,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1136,Z5637,Z1136,Z1136⟩,⟨Z1963,Z6568,Z1963,Z1963⟩,⟨Z2999,(R Z7697 u35 35),Z2999,Z2999⟩⟩,⟨⟨Z359,Z5104,Z359,Z359⟩,⟨Z1311,Z5968,Z1311,Z1311⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6773,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3268⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5284,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1490 93),Z6162,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z7106,Z2435,Z2435⟩,Z3550⟩,⟨⟨Z927,Z5436,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6414 u35 35),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7373,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3797⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4849,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1165,(R (R Z5704 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u39 (R Z2002 u35 35) 39),Z6610,(R u39 (R Z2002 u35 35) 39),(R u39 (R Z2002 u35 35) 39)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7726,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z382,(R (R Z5144 u56 56) u120 120),Z382,Z382⟩,⟨Z1359,Z6010,Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6834,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨Z696,(R Z5330 u20 20),Z696,Z696⟩,⟨(R u29 Z1508 29),Z6218,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z7183,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5476,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6454,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2742,Z7523,Z2742,Z2742⟩,Z3875⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z4899 u56 56) u120 120),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1200,(R (R Z5749 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7765,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5193 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z6056,Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6875,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3385⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5361 u20 20),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1555 29),Z6264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z7251,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩,⟨⟨Z1031,Z5531,Z1031,Z1031⟩,⟨(R u108 Z1853 108),Z6494,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2787,Z7584,Z2787,Z2787⟩,(R (R (R Z4297 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z5075 u20 20),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1238,(R (R Z5848 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2187,Z6726,Z2187,Z2187⟩,⟨Z3211,Z7810,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z518 12),Z5247,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 Z1448 124),Z6102,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2383 45),Z6988,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z5385 u20 20),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1593 93),(R Z6366 u35 35),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z7312,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5580,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1936,(R Z6534 u35 35),Z1936,Z1936⟩,⟨(R u113 Z2928 113),(R Z7654 u35 35),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4817,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1140,(R (R Z5649 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1972,(R Z6580 u35 35),Z1972,Z1972⟩,⟨(R Z3021 u60 60),(R Z7703 u35 35),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z363,Z5118,Z363,Z363⟩,⟨Z1323,Z5982,Z1323,Z1323⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6798,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u12 Z579 12),(R (R Z5308 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1494 93),Z6182,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2467 108),(R Z7128 u35 35),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3568⟩,⟨⟨Z954,Z5442,Z954,Z954⟩,⟨(R Z1734 u2 2),Z6426,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u124 Z2669 124),Z7393,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4857,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1172,Z5720,Z1172,Z1172⟩,⟨(R u39 Z2034 39),Z6620,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7735 u35 35),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z389,Z5158,Z389,Z389⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6843,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333⟩,⟨⟨(R Z719 u80 80),(R Z5341 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z6228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7206 u35 35),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3619⟩,⟨⟨Z1019,(R (R Z5490 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1831,Z6462,Z1831,Z1831⟩,⟨(R Z2757 u56 56),(R Z7533 u35 35),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5059,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1209,(R (R Z5775 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2146,Z6687,Z2146,Z2146⟩,⟨Z3170,(R Z7773 u35 35),Z3170,Z3170⟩⟩,⟨⟨Z465,(R (R (R Z5204 u20 20) u56 56) u120 120),Z465,Z465⟩,⟨Z1412,(R Z6066 u35 35),Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z6896,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z5366 u20 20),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u29 Z1565 29),Z6276,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R Z7260 u35 35),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩,⟨⟨Z1035,Z5540,Z1035,Z1035⟩,⟨(R u108 Z1859 108),Z6502,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2828,Z7629,Z2828,Z2828⟩,Z4751⟩⟩,⟨⟨⟨Z334,(R Z5079 u20 20),Z334,Z334⟩,⟨Z1248,(R (R Z5859 u56 56) u120 120),Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z6752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3233,Z7844,Z3233,Z3233⟩⟩,⟨⟨Z530,Z5257,Z530,Z530⟩,⟨(R u124 Z1457 124),Z6122,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7005 u35 35),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1623 16),Z6382,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2612 113),Z7348,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩,⟨⟨Z1111,Z5593,Z1111,Z1111⟩,⟨Z1943,Z6540,Z1943,Z1943⟩,⟨Z2942,(R Z7659 u35 35),Z2942,Z2942⟩,(R Z4784 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4827,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1145,Z5662,Z1145,Z1145⟩,⟨Z1976,(R Z6588 u35 35),Z1976,Z1976⟩,⟨(R u124 Z3030 124),Z7708,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z367 16),Z5129,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1343,Z5990,Z1343,Z1343⟩,⟨(R u45 Z2299 45),(R Z6820 u35 35),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5317 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z6192,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),Z7163,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3575⟩,⟨⟨(R Z960 u20 20),Z5458,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u66 Z1751 66),Z6434,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u113 Z2708 113),Z7501,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3850⟩⟩,⟨⟨⟨Z247,(R (R Z4864 u56 56) u120 120),Z247,Z247⟩,⟨Z1184,(R (R Z5734 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2043,Z6656,Z2043,Z2043⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7739 u35 35),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z398,Z5172,Z398,Z398⟩,⟨Z1389,Z6028,Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R Z6852 u35 35),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨Z724,(R Z5347 u20 20),Z724,Z724⟩,⟨(R u93 Z1532 93),Z6244,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z7234,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩,⟨⟨Z1023,(R (R Z5505 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1844 u44 44),Z6474,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2778,Z7540,Z2778,Z2778⟩,Z3883⟩⟩,⟨⟨⟨Z289,Z5064,Z289,Z289⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5798 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2159 u44 44),Z6696,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3182,(R Z7783 u35 35),Z3182,Z3182⟩⟩,⟨⟨(R u12 Z475 12),Z5213,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z6078,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2358 109),Z6948,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3464⟩,⟨⟨(R u16 Z787 16),(R Z5372 u20 20),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),Z6292,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),Z7266,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3713⟩,⟨⟨Z1039,(R (R Z5555 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u108 Z1864 108),Z6514,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7638,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4755⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),Z5088,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R Z1253 u120 120),Z5922,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2219 108),Z6756,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3242⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z5263,(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1477 29),Z6138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7027,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3533⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R Z5411 u20 20),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨Z1628,Z6392,Z1628,Z1628⟩,⟨(R u113 Z2616 113),Z7356,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩,⟨⟨Z1119,Z5603,Z1119,Z1119⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨(R u124 Z2973 124),Z7681,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4790 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4800,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1131,Z5620,Z1131,Z1131⟩,⟨Z1954,Z6562,Z1954,Z1954⟩,⟨(R u124 Z2987 124),Z7691,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z356,Z5096,Z356,Z356⟩,⟨(R (R Z1304 u73 73) u81 81),Z5962,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2231,Z6769,Z2231,Z2231⟩,Z3263⟩,⟨⟨(R u12 Z567 12),Z5279,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),Z6150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z7084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3545⟩,⟨⟨Z924,Z5422,Z924,Z924⟩,⟨(R Z1656 u80 80),Z6408,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7366 u35 35),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4834 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R (R Z5694 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u39 (R Z1999 u35 35) 39),(R Z6600 u35 35),(R u39 (R Z1999 u35 35) 39),(R u39 (R Z1999 u35 35) 39)⟩,⟨Z3051,Z7723,Z3051,Z3051⟩⟩,⟨⟨Z372,Z5141,Z372,Z372⟩,⟨Z1356,Z6000,Z1356,Z1356⟩,⟨(R u45 Z2306 45),(R Z6830 u35 35),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u16 Z682 16),(R Z5327 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),Z6204,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z7179 u35 35),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5466,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6444,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2726 113),Z7517,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩⟩,⟨⟨⟨Z263,(R (R Z4885 u56 56) u120 120),Z263,Z263⟩,⟨Z1197,Z5745,Z1197,Z1197⟩,⟨(R (R Z2080 u103 103) u120 120),Z6668,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7754,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z5183 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1396,Z6048,Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z6859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨(R Z772 u80 80),(R Z5354 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1552,(R Z6258 u35 35),Z1552,Z1552⟩,⟨(R u49 Z2531 49),Z7244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩,⟨⟨Z1028,Z5523,Z1028,Z1028⟩,⟨Z1850,Z6486,Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z7559,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3991⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5072,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1232,(R (R Z5813 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2175 108),Z6719,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3207,(R Z7790 u35 35),Z3207,Z3207⟩⟩,⟨⟨(R u66 Z505 66),Z5236,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u124 Z1443 124),Z6090,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2364 109),(R Z6983 u35 35),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩,⟨⟨(R u16 Z793 16),(R Z5380 u20 20),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),Z6360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z7285,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3721⟩,⟨⟨(R u93 Z1070 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6528,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u49 Z2895 49),Z7648,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4764 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4809 u56 56) u120 120),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1137,(R (R Z5639 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1966,(R Z6570 u35 35),Z1966,Z1966⟩,⟨Z3012,(R Z7699 u35 35),Z3012,Z3012⟩⟩,⟨⟨Z360,Z5106,Z360,Z360⟩,⟨Z1316,Z5974,Z1316,Z1316⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6774,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3274⟩,⟨⟨(R u12 Z573 12),(R (R Z5294 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1491 93),Z6170,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2455 16),(R Z7109 u35 35),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3563⟩,⟨⟨(R u66 Z928 66),Z5438,(R u66 Z928 66),(R u66 Z928 66)⟩,⟨Z1712,(R Z6416 u35 35),Z1712,Z1712⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7384,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4850,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨Z1167,(R (R Z5713 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2030,Z6612,Z2030,Z2030⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7727,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z383,Z5147,Z383,Z383⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6835,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨Z714,(R Z5331 u20 20),Z714,Z714⟩,⟨(R u29 Z1509 29),Z6222,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z7184,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨Z1016,(R (R Z5477 u56 56) u120 120),Z1016,Z1016⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6456,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2743,Z7526,Z2743,Z2743⟩,Z3876⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4900 u56 56) u120 120),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1201,Z5752,Z1201,Z1201⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7768,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5196 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,Z6058,Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6876,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩,⟨⟨(R u16 Z779 16),(R Z5362 u20 20),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1556 29),Z6270,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z7255,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z1032,Z5535,Z1032,Z1032⟩,⟨Z1854,Z6496,Z1854,Z1854⟩,⟨(R u39 Z2801 39),(R Z7600 u35 35),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z4313⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z5076 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1239,(R (R Z5849 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2189,Z6727,Z2189,Z2189⟩,⟨Z3216,Z7811,Z3216,Z3216⟩⟩,⟨⟨(R u12 Z519 12),Z5249,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1450,Z6106,Z1450,Z1450⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6996,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3501⟩,⟨⟨(R u16 Z797 16),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1594 93),(R Z6367 u35 35),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R Z7334 u35 35),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3737⟩,⟨⟨Z1095,(R (R Z5582 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1937,(R Z6535 u35 35),Z1937,Z1937⟩,⟨(R u113 Z2933 113),(R Z7655 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4821,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1142,Z5654,Z1142,Z1142⟩,⟨Z1973,(R Z6582 u35 35),Z1973,Z1973⟩,⟨(R Z3023 u60 60),(R Z7704 u35 35),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z364 16),Z5120,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,Z5984,Z1327,Z1327⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6802,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3293⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5309 u56 56) u120 120),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1495 93),Z6184,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2472 108),(R Z7140 u35 35),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3569⟩,⟨⟨(R Z957 u20 20),Z5449,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1735 u2 2),Z6428,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R Z2677 u120 120),Z7394,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨Z186,Z4858,Z186,Z186⟩,⟨Z1177,(R (R Z5721 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u39 Z2035 39),Z6624,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7736 u35 35),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z391,Z5159,Z391,Z391⟩,⟨Z1375,Z6020,Z1375,Z1375⟩,⟨(R u109 Z2319 109),(R Z6848 u35 35),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335⟩,⟨⟨(R Z720 u80 80),(R Z5342 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z6232,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z7207,Z2522,Z2522⟩,Z3620⟩,⟨⟨Z1020,(R (R Z5495 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1834,Z6464,Z1834,Z1834⟩,⟨Z2768,(R Z7534 u35 35),Z2768,Z2768⟩,Z3880⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5060,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1215,(R (R Z5779 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2156,Z6688,Z2156,Z2156⟩,⟨Z3176,(R Z7774 u35 35),Z3176,Z3176⟩⟩,⟨⟨Z466,(R Z5207 u20 20),Z466,Z466⟩,⟨Z1413,(R Z6068 u35 35),Z1413,Z1413⟩,⟨(R u45 Z2339 45),Z6897,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z5368 u20 20),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1566 29),Z6278,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z7261 u35 35),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨Z1036,(R (R Z5547 u56 56) u120 120),Z1036,Z1036⟩,⟨(R u108 Z1861 108),Z6504,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2831,Z7633,Z2831,Z2831⟩,(R Z4752 u20 20)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5081 u20 20),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1249 u120 120),(R (R Z5864 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6753,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3234⟩,⟨⟨Z531,Z5259,Z531,Z531⟩,⟨(R Z1460 u76 76),Z6126,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2394 45),(R Z7007 u35 35),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1624,Z6384,Z1624,Z1624⟩,⟨(R u113 Z2613 113),Z7349,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩,⟨⟨Z1114,(R (R Z5594 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨Z2946,Z7666,Z2946,Z2946⟩,(R Z4785 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5668 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1981 39),(R Z6590 u35 35),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z3031 124),Z7709,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z368 16),Z5131,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1348,Z5992,Z1348,Z1348⟩,⟨(R u45 Z2301 45),Z6821,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3300⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5318 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6194,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z7165,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3577⟩,⟨⟨Z962,Z5459,Z962,Z962⟩,⟨(R u66 Z1753 66),Z6436,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u113 Z2713 113),(R Z7503 u35 35),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨Z255,Z4869,Z255,Z255⟩,⟨Z1190,Z5737,Z1190,Z1190⟩,⟨Z2069,Z6658,Z2069,Z2069⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7740 u35 35),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z5174 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R Z6853 u35 35),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1533 93),Z6246,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z7238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩,⟨⟨Z1024,Z5510,Z1024,Z1024⟩,⟨Z1845,Z6476,Z1845,Z1845⟩,⟨Z2780,Z7542,Z2780,Z2780⟩,Z3884⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5067,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5803 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u108 Z2164 108),Z6700,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3183,(R Z7785 u35 35),Z3183,Z3183⟩⟩,⟨⟨Z478,(R (R Z5218 u56 56) u120 120),Z478,Z478⟩,⟨(R u12 Z1425 12),Z6080,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2359 109),(R Z6950 u35 35),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3465⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z5373 u20 20),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1580 93),Z6350,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z7268,Z2575,Z2575⟩,Z3715⟩,⟨⟨Z1040,Z5557,Z1040,Z1040⟩,⟨Z1867,Z6516,Z1867,Z1867⟩,⟨(R (R Z2837 u103 103) u120 120),Z7639,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4757⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z5089,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z1254,Z5935,Z1254,Z1254⟩,⟨(R u108 Z2222 108),Z6758,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3258⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z5264 u56 56) u120 120),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1483 29),Z6140,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z7029,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3534⟩,⟨⟨(R (R Z907 u2 2) u20 20),(R (R (R Z5413 u20 20) u56 56) u120 120),(R (R Z907 u2 2) u20 20),(R (R Z907 u2 2) u20 20)⟩,⟨Z1650,Z6394,Z1650,Z1650⟩,⟨(R u113 Z2617 113),Z7357,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z1120,(R (R Z5604 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1949,Z6554,Z1949,Z1949⟩,⟨(R u124 Z2976 124),Z7684,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4792 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25664 ok25664)
