import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 891802892078989348) (lf 57349)) (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 864796144030826654) (lf 8265060179407863906358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794719) (lf 7231862342004387381256) (lf 794719) (lf 794719))) (node (node (lf 4899020807) (lf 3490125) (lf 1062963868517204048) (lf 4899020807)) (node (lf 11068532865973856059428) (lf 1008892084880736284) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 1130517865075179532) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 666609716570521612) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080049508360) (lf 3449251) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973740197) (lf 8264961087021922041886) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698375) (lf 16846258284) (lf 7449698375) (lf 7449698375)) (node (lf 16040960209) (lf 9445624756539425865742) (lf 16040960209) (lf 16040960209))) (node (node (lf 7896026205551489900690) (lf 900814494413422636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 8264961094718503436332) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 138004547862616) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306679992) (lf 101166210285606) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335435) (lf 3506477) (lf 9002839861568947552294) (lf 1335435)) (node (lf 1026915284114751620) (lf 954846689523728408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 12987084341976316444752) (lf 7231952413996934955016) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 2885787659) (lf 3277145) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 7379517370382741323804) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 1130531059349127182) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 8560027917512914272268) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 13087473688) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 1130504672680280102) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362330144976) (lf 7231862348601457147924) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10330573028832560988180) (lf 864790088998453300) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 8265105209906579554348) (lf 417835) (lf 417835)) (node (lf 53332287332377) (lf 5460866824533992112136) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 936849883469054008) (lf 11074084997)) (node (lf 1035927981531652258) (lf 7822239225953552613400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 8265096193911231774748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1130538756333289492) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 82472901722126) (lf 1908965) (lf 1908965))) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 900819985864507432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972369429) (lf 1130531062167699512) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662549) (lf 108861718052886) (lf 16443662549) (lf 16443662549))) (node (node (lf 221195) (lf 900825483422752832) (lf 221195) (lf 221195)) (node (lf 9224227824150015983770) (lf 8265096203806836424750) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 8559928836122088685576) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 135253218738246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 1153029265337024580) (lf 4764917767)) (node (lf 10920940896786378440712) (lf 123155503644696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127007083520135) (lf 1130517864806744072) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258149) (lf 9076842994153359736840) (lf 7047258149) (lf 7047258149))) (node (node (lf 253967) (lf 3342701) (lf 253967) (lf 253967)) (node (lf 8929043885775664726162) (lf 7379472335485979164702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 11141341222) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 140747018862606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879251) (lf 100066497314856) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1008922871206674472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 138001997561926) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1062931982679998486) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 954875276826345539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 109963242962996) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 8559964864919107715080) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 135255768875116) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 1044925280483475492) (lf 548871)) (node (lf 1466531) (lf 6420169582758764707864) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 8265105215404137693238) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778271) (lf 8707601867903835865096) (lf 778271) (lf 778271))) (node (node (lf 4899282953) (lf 3457359) (lf 1062977062656868440) (lf 4899282953)) (node (lf 11068532865973856010252) (lf 7527046286976412385308) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 1130533258238197772) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567))) (node (node (lf 149538950184968) (lf 3391869) (lf 149538950184968) (lf 149538950184968)) (node (lf 103916265447589) (lf 7822284265248361283614) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407022094) (lf 16510050422) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958121) (lf 1107963581578280974) (lf 1958121) (lf 1958121))) (node (node (lf 1253401) (lf 954857689941966892) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 105564659515436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 1130533264412213352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 11140792358) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3457327) (lf 8560181054193896308774) (lf 872488965)) (node (lf 30239724216359) (lf 6420241640352802766872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 9445561702846107680776) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 7527136358968959959068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455598217) (lf 1130485979774369812) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 891789697939456012) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 783715955829489692) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508531) (lf 918828887084204072) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159329734856) (lf 137999850078246) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 7231952420594004721684) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 918841538447507508) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 7231754255613330292744) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 9445777902016500924472) (lf 13221601413)) (node (lf 31338833174565) (lf 7822284261949826400280) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 698136016694919176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 9445624753240890982408) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3342691) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886327468) (lf 123155772080156) (lf 12886327468) (lf 12886327468)) (node (lf 59928820162629) (lf 1130504671606538262) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 90169483231246) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822122132367603810436) (lf 783715955963707422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 918839882200645672) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972254741) (lf 1130538758749208632) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 7305649325995941199894) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269899) (lf 12885426211) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 81372987424776) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 129756331606096) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8560226107782356140102) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 6715326497336932417564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 1130534357481406472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 9445831918823750402056) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3391859) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 13153894427) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 738668410120208398) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615582834823) (lf 112163272884264) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 15033172008) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 1130537660177088582) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896681) (lf 91270471270436) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399830) (lf 1008918473160097859) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 8265096207105371308084) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 91268592222216) (lf 761933) (lf 761933)) (node (lf 3490077) (lf 135256305746036) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 8707908128071660404772) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 7526983234382605828120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 7822320312737077985344) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297))) (node (node (lf 83572078723204) (lf 3473749) (lf 1153055653616320600) (lf 83572078723204)) (node (lf 11611185293) (lf 7822203199355556839452) (lf 11611185293) (lf 11611185293)) (node (lf 57730333810761) (lf 10403037198) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 127552744914956) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 663629) (lf 747687700647411739) (lf 663629) (lf 663629)) (node (lf 15906709713) (lf 101165002326036) (lf 15906709713) (lf 15906709713))) (node (node (lf 31337759301641) (lf 11544059948) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 109962706092076) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 1153059508886437992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711431637323710524) (lf 134151559610406) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 9445669805729839185958) (lf 1409392645)) (node (lf 30239724199943) (lf 94568200896536) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943860034904130) (lf 116561655005256) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652176) (lf 8560172030501967134728) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1946263563) (lf 3318163) (lf 1946263563) (lf 1946263563)) (node (lf 11745452199) (lf 7527172387765978988572) (lf 11745452199) (lf 11745452199)) (node (lf 936859236700815496) (lf 1130511268542185492) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059760168) (lf 8560226075896518934540) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117110136283283) (lf 864776894858919964) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 1008901980485435432) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 1130537658029604902) (lf 5704933395) (lf 5704933395)) (node (lf 16577880243) (lf 891794095985967124) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122707067016) (lf 1008913530995081268) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 8559919828922833928200) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 129755526299716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8707755023276515573828) (lf 1105927)) (node (lf 57728185999399) (lf 7822320290746845429784) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 10402988040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 9445669789237164769288) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3260777) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7717953587) (lf 864777994169024542) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 1130531059885998102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 108861181181966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309060) (lf 864777994370547742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418983) (lf 954873077803057192) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 138001863344196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 65427854778423) (lf 8560036930209727168534) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10478164998020038606860) (lf 918844280247222339) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499765) (lf 7379562419573154644020) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 8707529810309797806088) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 15570108504) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 1062958370959065158) (lf 13355835527)) (node (lf 11745452171) (lf 7895918118056491204636) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1130481581190922252) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 6789041407241773760524) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 3277173) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 16845946950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674593210272011567118) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 1335336) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 95669054717996) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 138002668650576) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 114360215797796) (lf 16577798329) (lf 16577798329))) (node (node (lf 122606218043535) (lf 963886881576763476) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 123157382692916) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 114358336749576) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 828753596807315494) (lf 1204359)) (node (lf 125906229502117) (lf 810731499300388888) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7822338327135587500096) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109961364447366) (lf 3408215) (lf 109961364447366) (lf 109961364447366)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135164195684672269221896) (lf 1130504671069667342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 135249326424076) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 900809545872900120) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 137999715860516) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886993) (lf 127553281785876) (lf 17248886993) (lf 17248886993))) (node (node (lf 48929945329673) (lf 11678277678) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 112161729380396) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 1130538762373087342) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105537) (lf 108863999754296) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 8707908129171172032550) (lf 4630683653)) (node (lf 100617059360903) (lf 7379508360984463310872) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 8265105227498765598796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 9076680864566774104072) (lf 942187) (lf 942187))) (node (node (lf 3020136461) (lf 3473761) (lf 3020136461) (lf 3020136461)) (node (lf 11745419407) (lf 7896125283639350624284) (lf 11745419407) (lf 11745419407)) (node (lf 1044949476249731208) (lf 1130531059751780372) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353596925313064) (lf 1152998479011446796) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 99516071190661) (lf 918820090991370268) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 954862082686615592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 1130511270958104632) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 1153002877057957908) (lf 7852679221) (lf 7852679221))) (node (node (lf 101165338624136) (lf 1008906378532012067) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 109962840309806) (lf 2056371) (lf 2056371)) (node (lf 679963) (lf 6124958618387998687240) (lf 679963) (lf 679963)) (node (lf 3482023) (lf 114362497499206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 9445669822222513602628) (lf 4764803079)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839052807) (lf 1130494775062216712) (lf 5839052807) (lf 5839052807)) (node (lf 1876069) (lf 1152996279988191240) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 1153003976569085974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 129751902421006) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47832447000599) (lf 13087522846) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 954875276826345512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 1130537660042870852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798700558169410289718) (lf 9445624760937472376854) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 846763051944411276) (lf 1008916280780783688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 7527172400960118521908) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 6124994647185017716744) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 17180917848) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 9003056051943247773766) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 810733698323644444) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 8559928838321111941132) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435940877) (lf 3252619) (lf 5435940877) (lf 5435940877)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747531) (lf 1269848) (lf 7449747531) (lf 7449747531)) (node (lf 16040943791) (lf 8560117990604973473806) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 810742495423397932) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 7896017206044386557996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426780905495) (lf 1130537660848177232) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 130852890460196) (lf 17248886969) (lf 17248886969))) (node (node (lf 999903581552459918) (lf 14228676692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 8265006136212335362102) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 135249057988616) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 8560181053094384680996) (lf 286725)) (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 7305649318299359805448) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134925950981) (lf 3539277) (lf 1153035862406791248) (lf 40134925950981)) (node (lf 11068532857727317475340) (lf 10469310492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 85221547114508) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 82472767504396) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080049508360) (lf 3187075) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973740181) (lf 100066161770526) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449665551) (lf 15973179502) (lf 7449665551) (lf 7449665551)) (node (lf 1958125) (lf 8560226076996030562318) (lf 1958125) (lf 1958125))) (node (node (lf 7896026202252887867526) (lf 900814488306475052) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 100067101294636) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 138004682096728) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 107763280150566) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1597579) (lf 3522861) (lf 9445561719338782097446) (lf 1597579)) (node (lf 1026919682161262724) (lf 963853888912687128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 7674674271766769500168) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80396297311661228071944203) (lf 3293529) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61027123585063) (lf 7822239228152575868956) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614601) (lf 1130533258372415502) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 734173611149213724) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 1130511269750145062) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 738671708655091732) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988168) (lf 900827139937992756) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417819) (lf 117659287601196) (lf 417819) (lf 417819)) (node (lf 48933972287513) (lf 76974940848136) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 130854232637496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 9445669815625443835960) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8264961083723387158552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 123159530176596) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 8707754990291166740488) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433773) (lf 116558702215196) (lf 1433773) (lf 1433773)) (node (lf 1053954476615417994) (lf 10403102742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908937) (lf 7305586271203111387150) (lf 1908937) (lf 1908937))) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 918834384642424872) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 1130533261190987832) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662517) (lf 10067050518) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286299) (lf 900827140743299136) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 8707502788712033533960) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 140750776959046) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 10920940896786378424328) (lf 711654505716105244) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127008023044231) (lf 137997836812296) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 9445777875628221857800) (lf 7852630117) (lf 7852630117))) (node (node (lf 385039) (lf 3162479) (lf 385039) (lf 385039)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 16845684774) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 6125057700878335901710) (lf 15906726093) (lf 15906726093))) (node (node (lf 87421443301511) (lf 100060054863912) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 14227767336) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1130531063107223622) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1153003976569585686) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8265060178308352278580) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 8707538817509052563464) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 140753327095916) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1062939679261392932) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 1441222253865320508) (lf 117659958689846) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15101321431) (lf 9002749773083725561864) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 1108013059601662040) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 7895981168451274506268) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 108861046964236) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 7896071241543333707806) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 16846340214) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 8707908115977032499214) (lf 17248936145) (lf 17248936145))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 7527172396562072010796) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 1130534363923857512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658002029) (lf 127554489745446) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 9445624769733565399078) (lf 1409359877)) (node (lf 25841275035655) (lf 7379472332187444281368) (lf 25841275035655) (lf 25841275035655)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 7305793433487435923464) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 7822284264148849655836) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595131529) (lf 1130493676355878932) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 810737553593761820) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 954857684640038952) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7305739396888977145876) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 963877534721294388) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438467608) (lf 7305541231908302716936) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3285391) (lf 114362363281476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 22542605918217) (lf 7896071238244798824472) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1130481580922486792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 936823495189987336) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 774706000279437342) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 1130511268676403222) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 91268994875406) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309074) (lf 810734798842003486) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 1130512371275055172) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 738672808166719510) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 7527091336166825705524) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 7305577260705321746440) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 130855843250256) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8707800060372300988486) (lf 13355786375)) (node (lf 11745468587) (lf 7084261378811794538524) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1130537656016338952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 5460875833932270125068) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3539315) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 7084333437505344225310) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 13154607172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8560027918612425900046) (lf 15906676909) (lf 15906676909))) (node (node (lf 118207768879239) (lf 116561319460904) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558569) (lf 7084333445201925619756) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098995421161226388) (lf 1130538759688732742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896633) (lf 101166076067876) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 101164197019656) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 140753863966836) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 9003056033251550101540) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 7822131139562495524888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 7896107289032050409536) (lf 12953559225) (lf 12953559225)) (node (lf 70925010329689) (lf 7305658325498614562824) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 900803497552822404) (lf 3490133) (lf 8781713156148537688168) (lf 900803497552822404)) (node (lf 15906218149) (lf 7895990175650529263644) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852041) (lf 16845488142) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 129751768203276) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 7822320294045380313118) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 1130504672546062372) (lf 6510223433) (lf 6510223433)) (node (lf 1941737) (lf 107762072190996) (lf 1941737) (lf 1941737))) (node (node (lf 48929945346057) (lf 11543273516) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 7822338316140471222316) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 1130534364192292972) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105473) (lf 135251071254566) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 1044926379995103270) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 6715398552731947221016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 117661166649416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877))) (node (node (lf 3020005387) (lf 3375457) (lf 3020005387) (lf 3020005387)) (node (lf 11745452175) (lf 7822320292945868685340) (lf 11745452175) (lf 11745452175)) (node (lf 8560226109437932765320) (lf 1130512368053829652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 8707800028486463782924) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657349) (lf 900805692213452828) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 11677319208) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 1130538757541249062) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 8560181044298291658772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 12080930868) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 7822284274044454305838) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8781280757807751200776) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 9445624786226239815748) (lf 1006706695)) (node (lf 57727112241161) (lf 7896107267041817853976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 16845438984) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1044909887320686600) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405331) (lf 954849988058611742) (lf 3691405331) (lf 3691405331)) (node (lf 100344237589254090412032012) (lf 1130534358420930582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 918821190502998046) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 963880277192015912) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 1130531062973005892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684411689229664342) (lf 9445561710542689075222) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 85837127663780156267462668) (lf 918844288233209928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 7527136372163099492404) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 9002677715489687502856) (lf 2056395) (lf 2056395)) (node (lf 3522835) (lf 15838576728) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 1098987168514900038) (lf 11208417415)) (node (lf 15772016811) (lf 8264852999531353325596) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 1130484879725854732) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 7231763265011608305676) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988618) (lf 3309941) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 13959913552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 8560036925811680657422) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145171) (lf 548904) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 1130531063778312272) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985321) (lf 11006574628) (lf 17248985321) (lf 17248985321))) (node (node (lf 855771350710796430) (lf 1008922871206674499) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 7379562420672666271798) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 9127526408) (lf 15101304989) (lf 15101304989)) (node (lf 3473695) (lf 747687704002871332) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 8560118003799113007142) (lf 1335431)) (node (lf 125906229436549) (lf 819738698689347608) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 12987084341976450695256) (lf 8707610875103090622472) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 109961364447364) (lf 3424599) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 1130511268139532302) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 140746884644876) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 918823944382414872) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 1130534359360454692) (lf 5436448841) (lf 5436448841)) (node (lf 2105577) (lf 134150351650836) (lf 2105577) (lf 2105577))) (node (node (lf 48932092846101) (lf 11677491246) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 7896161321232462676012) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 1130538762775740532) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 114361557975096) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 9003056034351061729318) (lf 4630814725)) (node (lf 127005875364007) (lf 8264952076524132401176) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 117661435084876) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 9445615746041636225032) (lf 942147) (lf 942147))) (node (node (lf 5167620109) (lf 3490145) (lf 5167620109) (lf 5167620109)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 1130533258775068692) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 8707908114877520871436) (lf 1908967) (lf 1908967))) (node (node (lf 117108257235077) (lf 954870333855924252) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 1008905279020367912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8707908119275567382548) (lf 7852564533) (lf 7852564533))) (node (node (lf 237595) (lf 1008913531129298998) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7896125293534955274286) (lf 1400987) (lf 1400987)) (node (lf 12765570287955020955674) (lf 6789041405042750504968) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3514795) (lf 13288276038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 1044942872669519940) (lf 2617368583)) (node (lf 57728185999369) (lf 116558433779736) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239499) (lf 3244397) (lf 3154239499) (lf 3154239499)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 11006148635) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 130851414065166) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447049751) (lf 94568939094056) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1008918473160097832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 1130538759554515012) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 936831191771381782) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 13422362691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 7822320306140008218676) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 7231799291609604079624) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 129757942218856) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3391821) (lf 9076843028238220197958) (lf 1122313)) (node (lf 59927477723173) (lf 864776894657396764) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 1130504670935449612) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435940873) (lf 3277175) (lf 5435940873) (lf 5435940873)) (node (lf 93091568025198314593337364) (lf 7379517371482252951582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747527) (lf 2056280) (lf 7449747527) (lf 7449747527)) (node (lf 16040911023) (lf 882783598196326414) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 878300894926897196) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511056563710483300376) (lf 8264952087519248678956) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038939215151174) (lf 1130538760359821392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999134952) (lf 134151425392676) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 8191210140077751713934) (lf 14362001475) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 1008927826794610844) (lf 140746616209416) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195173) (lf 9445480653445977653284) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 9076689887159191650340) (lf 155655)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8265096208204882935862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778327) (lf 738665111585325064) (lf 778327) (lf 778327))) (node (node (lf 2751668233) (lf 3359055) (lf 8707908152260916215888) (lf 2751668233)) (node (lf 11068532865973856059404) (lf 6641602571436743295004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 137998105247756) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 90169349013516) (lf 7449944167) (lf 7449944167))) (node (node (lf 149538950201356) (lf 3219847) (lf 149538950201356) (lf 149538950201356)) (node (lf 99517816152213) (lf 7379562407478526738462) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322848423588385046542) (lf 16846274670) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17248936169) (lf 1044913185855569934) (lf 17248936169) (lf 17248936169))) (node (node (lf 7896026205551489900678) (lf 900827139401121836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 138005084799064) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864818872) (lf 108862791794726) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1597587) (lf 3359023) (lf 882796792335859750) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1008889885857480728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 8560117987306438590472) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 8264961085922410414108) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 1130534357884059662) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 7674674273965792755724) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 89620666974236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 1130512369261789222) (lf 15101206733) (lf 15101206733)) (node (lf 7852679219) (lf 8560027921910960783380) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 918833290969448500) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 352283) (lf 123156845821996) (lf 352283) (lf 352283)) (node (lf 53332287234073) (lf 6051162634893771505672) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 135252279214136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1153022668267257912) (lf 10000375941)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 9002902895471056437256) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3228003) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581231) (lf 8265105201110486532124) (lf 1581231) (lf 1581231)) (node (lf 1679437) (lf 16845553686) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 675618015336906766) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 1008906378532012072) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158293) (lf 1130534360702631992) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 127553416003606) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 918839882200670272) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 9002650693891923230728) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 13959364688) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9445777908613570691140) (lf 9597689991)) (node (lf 1400875) (lf 6346391615862070296604) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 1130531058946473992) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 9003074032256896827400) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239499) (lf 3285391) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579237) (lf 7895981169550786134046) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 12348489755) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 6789140487533087719438) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 109962102112296) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 1008923970718318632) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1130533262130511942) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1112522164304265398) (lf 8707908120375079010326) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 963882476215304259) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864795044384964764) (lf 112162266251316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761941) (lf 9445408580458776805384) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 135255903092846) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 1107975676206186532) (lf 1106053)) (node (lf 29140078370853) (lf 8264843990133075312664) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441222253865320504) (lf 123157516910646) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15101321375) (lf 9445471630853560107016) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370119) (lf 3391829) (lf 1153049056546455640) (lf 110511187370119)) (node (lf 11611234445) (lf 94568469331996) (lf 11611234445) (lf 11611234445)) (node (lf 48933166948361) (lf 1130537656284774412) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 114358605185036) (lf 7986864231) (lf 7986864231))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 17181139072) (lf 5436448841) (lf 5436448841)) (node (lf 2105583) (lf 82473304375316) (lf 2105583) (lf 2105583))) (node (node (lf 31337759301653) (lf 1008900880973979692) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 7822320301741961707564) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 1130537662458789992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711438234930348092) (lf 129753513033766) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 936839987864404006) (lf 2483101701)) (node (lf 56628003282983) (lf 7822194189957278826520) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042086981) (lf 112163608428616) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 8265006121918684200988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 1130494775867523092) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 9445624755439914237964) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 878300893853155356) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1008900880973791272) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1130533259983028262) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 828743701202665492) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 1008905283517022260) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 100067235512366) (lf 1548459) (lf 1548459)) (node (lf 12691792317210304249880) (lf 7674476113383164837896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 13154058308) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 891820484265033796) (lf 13221666949)) (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1130484879457419272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 783713199668396062) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 1130512368188047382) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 101164599672846) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 12885426216) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 1130517868833275972) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 8560027923010472411158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478020865789331144716) (lf 12885450816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8264961099116549947444) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 666607517547266056) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 135253889826896) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 9445669823322025230406) (lf 10134610055)) (node (lf 11611234443) (lf 7526983236581629083676) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 1130538755527983112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 78074720927756) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3178869) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 7895990176750040891422) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117504253868195217548) (lf 16845930564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 9076536752677232869390) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782161559) (lf 117660831105064) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 7527055302971760164908) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1153059506604736582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 107763145932836) (lf 17249001705) (lf 17249001705))) (node (node (lf 86441664369572064459407374) (lf 13690830915) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 8265105214304626065460) (lf 4362592287) (lf 4362592287)) (node (lf 761885) (lf 107761266884616) (lf 761885) (lf 761885)) (node (lf 3359007) (lf 140753998184566) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 9445777891021384646692) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 8264852997332330070040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 8265042170506912530496) (lf 17248559289) (lf 17248559289)) (node (lf 70925010280529) (lf 7674593206973476683784) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 109960357789828) (lf 3539285) (lf 9003074085033454960744) (lf 109960357789828)) (node (lf 12684992653) (lf 8264925057125391384604) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874249) (lf 1130493675953225742) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 130851279847436) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 7896107270340352737310) (lf 134702859460757) (lf 134702859460757)) (node (lf 663625) (lf 891802896575283236) (lf 663625) (lf 663625)) (node (lf 2105581) (lf 114359142055956) (lf 2105581) (lf 2105581))) (node (node (lf 48932092846103) (lf 13087637548) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 7896125292435443646508) (lf 499763) (lf 499763)) (node (lf 48934106603593) (lf 1130537662727225452) (lf 48934106603593) (lf 48934106603593)) (node (lf 8657838145) (lf 140748629475366) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 1062940778773020710) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8264925054926368129048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 123158724870216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 8781532959386884407304) (lf 827427) (lf 827427))) (node (node (lf 1946263557) (lf 3408225) (lf 1946263557) (lf 1946263557)) (node (lf 16040452267) (lf 109961632350236) (lf 16040452267) (lf 16040452267)) (node (lf 1044945627757707400) (lf 1130517865612050452) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 9445669791436188024844) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339658901) (lf 900827138327379996) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 900818886352863272) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 1153012772662198299) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 9445624759837960749076) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 12080144436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 78074452492296) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 135253084520516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 936856480538820676) (lf 1543577607)) (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 1130493675550572552) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 1062924286098604040) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3342697) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7717969971) (lf 1008893184392364062) (lf 7717969971) (lf 7717969971)) (node (lf 100344827885064449117683724) (lf 1130537656955863062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742797) (lf 9530179598) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238650343447) (lf 954849988058832926) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 1008916274136809512) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974708232082422267924) (lf 1130533261996294212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1684411689229664310) (lf 891795195497594902) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 103914386137229) (lf 954873085252239432) (lf 103914386137229) (lf 103914386137229)) (node (lf 499757) (lf 8265006135112823734324) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 9445399573259522048008) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 16375513176) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 1153030364848652358) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 10403020812) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 7674485122781442850828) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988614) (lf 3162487) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 7822230222052832739358) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 16846028880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 9002758783581515202574) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 1597480) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 7379508371979579588652) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 1130533262801600592) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985273) (lf 127554355527716) (lf 17248985273) (lf 17248985273))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 7527136373262611120182) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3440941) (lf 8707691956389057855526) (lf 1597575)) (node (lf 810742502000967812) (lf 900803493189976088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 12987084341976450695248) (lf 9002758780282980319240) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1130512367651176462) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 6789140486433576091660) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 10200834072) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 112160789856286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 1130537657895387172) (lf 6510223437) (lf 6510223437)) (node (lf 1908945) (lf 135249863294996) (lf 1908945) (lf 1908945))) (node (node (lf 48932092846089) (lf 13087653934) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 8265096202707324796972) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 1153059509691744372) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 12348751928) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9445777892120896274470) (lf 9463472261)) (node (lf 127005338427527) (lf 98966247473176) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 123158993305676) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167751181) (lf 3514795) (lf 5167751181) (lf 5167751181)) (node (lf 16040452239) (lf 112160655638556) (lf 16040452239) (lf 16040452239)) (node (lf 630859) (lf 1130534358286712852) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 81373390077966) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 12080021544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 1130517868027969592) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 91269531746326) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 12214362166) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 8265060175009817395246) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 7231763262812585050120) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 1062957271447437380) (lf 4764852231)) (node (lf 10920724715757726105608) (lf 8265105198911463276568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 1130511267736879112) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 8781695088973470040072) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154239495) (lf 3260781) (lf 3154239495) (lf 3154239495)) (node (lf 12282388627) (lf 6715389548831227346974) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 16845668388) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 134149948997646) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 95668450738216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 13690830888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1153059506470518852) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 9445669796933746163734) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 13423370312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 7896107282434980642868) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 7305586267904576503816) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 135255500439656) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677795335) (lf 3440973) (lf 9445831952908610863174) (lf 1677795335)) (node (lf 59926403915789) (lf 900805692213231644) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1130511268005314572) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 6789068428839538032652) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435924489) (lf 3309943) (lf 5435924489) (lf 5435924489)) (node (lf 93091568025196665124454420) (lf 7527091324072197799966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436399631) (lf 16846225512) (lf 5436399631) (lf 5436399631)) (node (lf 131407344877742) (lf 891790797451083790) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 98967589650476) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 1153059507275825232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 135250937036836) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 7896107283534492270646) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 6125057697579801018376) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 8560118002699601379364) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286727) (lf 3260711) (lf 9445624768634053771300) (lf 286727)) (node (lf 1400995) (lf 6346382606463792283672) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601592) (lf 116560447045686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6376054815) (lf 8560027915313891016712) (lf 6376054815) (lf 6376054815))) (node (node (lf 4899151881) (lf 3408207) (lf 9445831958406169002064) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 7379472334386467536924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 1130531059214909452) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 91268860657676) (lf 7986815079) (lf 7986815079))) (node (node (lf 149538950201352) (lf 3375485) (lf 149538950201352) (lf 149538950201352)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054862) (lf 16509747227) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040927441) (lf 1062927584633487374) (lf 16040927441) (lf 16040927441))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 8265006130714777223212) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 140754333728856) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 114360350015526) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 891803991590617126) (lf 7158066364012550996100)) (node (lf 1368103) (lf 10200875032) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 8707691939896383438856) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 100066027552796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035269) (lf 1130537656418992142) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 882782498684698636) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 107212853018652) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 900814488306286632) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 1130517866820010022) (lf 15101206729) (lf 15101206729)) (node (lf 13651122103080490516530) (lf 7305658332095684329492) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84122774184073) (lf 918833285130903604) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 8264952088618760306734) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691792317210438565912) (lf 6124949611188743929864) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227907) (lf 140749837434936) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8707908139066776682552) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 9076689871766028861448) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581229) (lf 117658213859356) (lf 1581229) (lf 1581229)) (node (lf 59928551710789) (lf 1130493676490096662) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 9076473702282449567758) (lf 7315742795) (lf 7315742795))) (node (node (lf 6641530511650192507012) (lf 774708756708950046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 12214255656) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 1130537659237564472) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547829) (lf 135249997512726) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 954868679756505152) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 9445372551661757775880) (lf 1827027) (lf 1827027)) (node (lf 3358987) (lf 127557308317776) (lf 3358987) (lf 3358987)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 936857580050448454) (lf 10134560903)) (node (lf 3154485291) (lf 6641539521041959993372) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 1130533257969762312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 9445804897225986129928) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 3482023) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 8264916051025648255006) (lf 31339638579221) (lf 31339638579221)) (node (lf 121509793800333) (lf 16845832248) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7305649321597894688782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171548823) (lf 109964249595944) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 14362001448) (lf 31339772813353) (lf 31339772813353)) (node (lf 990909030104334484) (lf 1130534361642156102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001717) (lf 9076843001849941131286) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960965571011592206) (lf 1008918477656555596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 7896161325630509187124) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 140753461313646) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3408169) (lf 1153011673150980132) (lf 1138821)) (node (lf 55528894341157) (lf 85772107743256) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441222253865304120) (lf 7527172407557188288576) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14967038111) (lf 6789149491433807593480) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370117) (lf 3424597) (lf 1153052355081388120) (lf 110511187370117)) (node (lf 12684992677) (lf 7379481341585722294300) (lf 12684992677) (lf 12684992677)) (node (lf 57729259970569) (lf 1130485979371716622) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 9395961868) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 17181925504) (lf 6510223437) (lf 6510223437)) (node (lf 1958097) (lf 90169885884436) (lf 1958097) (lf 1958097))) (node (node (lf 48929945346069) (lf 11543085091) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 8265042159511796252716) (lf 12953526425) (lf 12953526425)) (node (lf 1108003719927611542) (lf 1130538761970434152) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711438234393477180) (lf 130853024677926) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 8560226090190170095654) (lf 4630585349)) (node (lf 30239321546759) (lf 8264916047727113371672) (lf 30239321546759) (lf 30239321546759)) (node (lf 46734412128261) (lf 7896161336625625464904) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668560) (lf 882780299661443080) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 105563585773596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249747652) (lf 1130504671472320532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 936825694213242892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 11543085096) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1130534359494672422) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 8560117993903508357140) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 1008905279020490804) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 630578720528236552) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8707800026287440527368) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3228009) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187603) (lf 819741997224230942) (lf 3557187603) (lf 3557187603)) (node (lf 59928551661581) (lf 137998776336406) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 107761669537806) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 819744752982736926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 918844280247222312) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 107762542116932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 13087801408) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 100067638165556) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 8559955857719852957704) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 140751448047696) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 1044943972181147718) (lf 11208351879)) (node (lf 15772000427) (lf 7822131141761518780444) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1153059502443986952) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 6051171644292049518604) (lf 16443580645) (lf 16443580645))) (node (node (lf 86871016292486) (lf 3195253) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 13288824902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 6789149494732342476814) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488019) (lf 123158389325864) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772715033) (lf 7895990184446622285868) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 114355115524123) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001657) (lf 108862657576996) (lf 17249001657) (lf 17249001657))) (node (node (lf 105014031999119) (lf 13691805772) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 7674674288259443916838) (lf 1138823)) (node (lf 99517413499013) (lf 86871619387416) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 109964048269376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106390194929471084095537232) (lf 747672310840082440) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 95667980976156) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745161) (lf 1130494775464869902) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 134149814779916) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 89620398538776) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 794705) (lf 1130512369127571492) (lf 794705) (lf 794705)) (node (lf 1941713) (lf 9932832788) (lf 1941713) (lf 1941713))) (node (node (lf 31337759285257) (lf 900827139535339566) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 1130537662861443182) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105569) (lf 107764488110136) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 1153012772662607910) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 95667712540696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 9002893888271801679880) (lf 942183) (lf 942183))) (node (node (lf 3020005381) (lf 3440993) (lf 3020005381) (lf 3020005381)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249747592) (lf 137998642118676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621353597059530792) (lf 1062926485121859596) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117108525703317) (lf 918823944650850332) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 918833285130780712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 1153059504457252902) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 1062930883168370708) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338640520) (lf 13087703092) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 6051171642093026263048) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 140750642741316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8560226106682844512324) (lf 2617319431)) (node (lf 57728185999397) (lf 112160387203096) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912925767) (lf 747672307484549128) (lf 6912925767) (lf 6912925767)) (node (lf 8929278100447367282850) (lf 1107960283043397640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707908) (lf 3178861) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 10603528222) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 127552879132686) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836387863) (lf 10603749406) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 13422362664) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 1130534361507938372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 8560181045397803286550) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 121506572181645) (lf 121506572181645)) (node (lf 499741) (lf 105565196386356) (lf 499741) (lf 499741)) (node (lf 9224371956932425629850) (lf 82472499068936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 16509747288) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 8707908146763358076998) (lf 13356032135)) (node (lf 1417261) (lf 774704900767809564) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 16845471756) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 639588118806249484) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739465) (lf 3211639) (lf 1006739465) (lf 1006739465)) (node (lf 93089501971846011145191444) (lf 8264952079822667284510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436432455) (lf 720923) (lf 5436432455) (lf 5436432455)) (node (lf 1648378493627318318) (lf 7674674275065304383502) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 7527082324569524437036) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254295) (lf 1130534362313244752) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443580601) (lf 129753378816036) (lf 16443580601) (lf 16443580601))) (node (node (lf 999903581552459926) (lf 14227767363) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7822284278442500816950) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 129751499767816) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 8781478932684030279718) (lf 1204363)) (node (lf 1026919682631049378) (lf 918817891967893528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 12987084341976450662480) (lf 9445480638052814864392) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 98966515908636) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 1130517865209397262) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 738667310608580620) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 116558836432926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 1130538757407031332) (lf 6510223433) (lf 6510223433)) (node (lf 2105553) (lf 140747421515796) (lf 2105553) (lf 2105553))) (node (node (lf 10330428896601853558792) (lf 819754099167117364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516123) (lf 116559775957036) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 5239505895649074839560) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 891813887195267128) (lf 10000343173)) (node (lf 819750800901554310) (lf 7379517368183718068248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 8265105231896812109908) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 891787498916200456) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 7896161312436369653788) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1130537656821645332) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 6124985643284297842702) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 864791188308672552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 138001058037816) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724904574675183108148) (lf 101165136543766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 221203) (lf 13087719478) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 112161863598126) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 639585919782993928) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 1071964470836396100) (lf 2617434119)) (node (lf 10920940896786378440740) (lf 117657945423896) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 118210990497927) (lf 1130512367248523272) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 9003056017858387312648) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154370575) (lf 3309933) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 7084324430306089467934) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 11140382747) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 135249460641806) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421443301523) (lf 98966985670696) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 963886874261880872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 1130517868967493702) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 1044917583902081046) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873420) (lf 954875282128011340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 675614716802023432) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 140753058660456) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751537159) (lf 3457357) (lf 1044949469739286608) (lf 2751537159)) (node (lf 11068316684945203691532) (lf 918820090991149084) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 1130512367516958732) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 7305577262904345001996) (lf 15369543845) (lf 15369543845))) (node (node (lf 149534520999944) (lf 3342711) (lf 149534520999944) (lf 149534520999944)) (node (lf 93091568025198314593222676) (lf 7822239229252087496734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449747471) (lf 15838961772) (lf 7449747471) (lf 7449747471)) (node (lf 16040960233) (lf 9076689875064563744782) (lf 16040960233) (lf 16040960233))) (node (node (lf 7895918115861830975622) (lf 864785690951942188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 7084369473998944649260) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 138004279394392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134904) (lf 140748495257636) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 319523) (lf 15033172003) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 109963377180726) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 6789140484234552836104) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 9445561718239270469668) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f028b6d0bf119545ae43689030f7d45a624a847b18bd459e6a382ef197d45962a78909921a223e480888e8e5f195c3c3872f0bad08560fe80330cc20852203c3eb080d1ed648487b5116a186a21ac4190869458e481886ca2c307f4108472b8f0e1caa8afc4190cbe121c21a472b8e56175a8aec2ef0cc200dc109515b8cbe122c35a515986f2454e4018903107d453e0878148a27712f42ee84d281af059c30781fa81ab035400780d6a273147408250c587fa4312898c5b30c3544662fa843b09d943e60de83f102aa07a27c7c1bd07e6039c0f54f8d87d6453a79ec3d50dbe1e3a76dc3cb0bbe17fc768c61d0b67102c26dc8bb117a216a0fbc1c503ed135626a85b309b53b3e30381bd02ae079c661c57f0f6e1fc20a8c1bb0c36152c0e7414b829600440a8409b8406010433e830f0445026604d800d01311f7e03380988f4b013422547a3803e006430780ee8f43002c3d287a28d1b22dc004c9010fbd00060048001227111b6338844880ff08141a58244800f015402b805900a601f403f80071da23d047c2805105720814236823e8abf1984108446d81ea05945134081840a090a003c05500ae014c0288423000e330c7608f3d05721aa407a846d223a183c1fe81f6800f108c07e805700a6014400380811da63e1c2af86a91d9e4472040c00700fe020402b805300a2157c3468f8f0d4243e489a849b1f051a360288f8d0e1e3b6a2afc55f1d960af47c7455f85760ae476d400781fa015c0298051000e3b4c7c382b908cf08143548242800f01fc03e808100ae014c02880070abe119c8ab8f8d1dad157e8a08f8a88cf081435482b91dae12842af9152800f108c346807f00fa020402b805300a21e840038ecb21f203d47c1849b08ce05e40b38a3e800f014435480071f1b447435484231d9f03d40bc846c8f431a1403f808100ae014c14e8ecf0e2e1e847c64ecf85721aa40288007800e44d22afd1310489001e102849b1daa3b3c003911922763b242678ebd1db2012c14986790441156e2ad855f0bad455e102869d048545563a48780a2a7108c250869b08d5454616b835aa29f0f2c205514d8ff62102450c90311951eae3d588a10b51452e0878182a26305b450e484391ca210a346c05500ae014c028832522621a347608f3d05724472898c32500ae016402980511da23e1415c8ce1840a08fa346c0fd00fe020402b805300a2108c8a58f8719c23b2c671868d01ea03c40f8800f015643e47c1849b226a119c31f8583089a13842eb468da296015c02880fd1f0e014c76591411f1601fc040829d057a3e3c87c9131093644d438b86a51f1a1a347c950f980a245047c58423229a11b435290f8a29b01448a08f8b0b0e43e67c990f9099e1c5c7c6514b864a01441029112a29314cc2eb50fd893a44fa479d1470d690016002800121f91f5648287d491c7240c47147af8f5e23ca8a3c7fb1199451633f804f08991a3634687a18cb61b1435a88cb0f42238c37b5143916221a287ec12521fa16a244fc89f0ff724143fd5141894244fe34d9134a27b1524528480180960c5c0a640078d0a197c003800122321ad405e88d504221ece3d98800815b0724056513b8a9244ea15bc2b705620f0289dc0090002197c34286b521ea10da89cc5a921fe10da884c8e511411fb688487eca26f108c2335135884611a2897c423225d1ef63fb861d0f7a22fa893d1270fd944ce28287b90fe543e634390f8a2633b3c15c8f82a25f1aa4234512d8d4e0912895c10f02f942ae2f990aaa2530f8c0ee4885910a449e48a88b2a24b05040978026a24704ac09d802683bb17dc0ee51218bea159a88fc42308d9441e0e19106a23b08143548246a21b1bb4886511b8a6615b288cc68521f144160e19104a22f245444247d791ca1f5a46dc8f911b543f687e87d4906f1ef441b5115920a218a889c6a90489444646d88f910c9443e4598897922a225a886c52309dd22263f188b48f731ee4444481b9216206a885d0b31169442648a89068f6f1edc44d51078bf244161ee81dea20721a445887fea20316a487fc86321fb241444f50ad8bf242b287dc83112021f9287cc0090002197c21a90f78d6a43d64318905119943ce0e281c901dd43c64188901121943be1068f6aa1db429448850eb828a111c2b750e98192077a873c20704120f02864c3e9219143963dc87cd0209438e42a87e392161f8a3e7d0d1080d1eee3dd87ce83f303ac0fc50e185f62154417c90b105d437e21284270bad437603d8102a1b714b42bf50d9822a1cd42b450d785ae435613583df0781434e0dd85ed039d43468598854a19f0f84866c1350819432e0ef81db07c20532864c2cd0675431e2f6878ca18b07140b281f6a18719ec22750c18ff242fe4818802a17b02bc08240f381e6005c07a50bb880e21763de885c91831e84460863c9053239c4144825922a209285cc10f004d42de0e281f8a16b14cc2b450b392162422858c853215f24543f647f5917a1fd2856c1c3019a42ae1f181dea1530fac853c3c90376102c05c885b03a242963dd87e8a14706ec05c81d12143041484fc7e312161f22207c6010c3907760e1813703b910360e181dc8727103c1c9840ca13b06ec2f083c9039d426e0de860307da07a2310c4bf09d5187e31085af0c3d42661b683e90819425e36883bb0bad) (ReplayFast.packedGroup 6 0xe9e42683a6902b21241d347d390960e9a3e3c847074d09a640a82688f53205c134410d8fa60432051c7c70145002e3d4800a8f4f1e9c005479f8f3e002a3d6c7ad00151ec63d8800aa42b070c90a52778d4211928ffc06323fd23fe24088fe8647108c19151ad840646b28b8c20522e146163c391848423199c10840d7838a035a93ac6091f1d457612b915c8f4b10843d2446d884211b2855c1c32155044e0e381128e671e1c3994275840e09d2120c2050481130e21284c283b3070c0ec41db8386076a0f0c1c303c1089610182248447080c111421f8406087a110c2030441112e210844a88a3108422846d18f121b42235c42308d50b8610482e0843b080c10e41f5838a07d20fdc1c503f507ce0e281f2a18f0f5c863444d88421132224c421089144b6039912ca45f1a94917520f80de483a88ec077223945162109144a4e713942265271876e0ecc1ad423f8a66162207ac20501ea059411f526f82be009a936c48b24a549ae2fb814c846b1a2c0ff924f046947ee08791faa4d3197c933c86924c1090e03482050572090a932c7630f01498e08a81b2a4b7164487f85aca3ab01ac88f51d38b760e9c92d88ac82bb017c0ff815d23a647528f2c48b23c9498601c91e4a4bf051c00f80cea4bb01ac450c6a12269200e3448803114246c286bc3fb21ad1fa63f483a724b722f4426525985c60532405c851101547f612891fc90db16fc2c4480383fe106c401886d046a116c192857103050d0e1a183c0a3df1c5414d4869a3de21a292bc183003e03c292ac65d0d5d494e01c915b21ea4792928c069012d226e2dd889b0afd493e8b686b4a49b0244925c00f01e144b61028357225949263d0886ea48f08141a686a704810916102824504860d0c15b51b98bf246e2904c2052411491645a888d921622328f2c4190cbe4792921c0570d6a48d491f523da1c610128ecc41b247946ae34591d88ac315848d54437883210da920c1ff046947f60ff868b23f9091e039820506ae091a889c205222548fe0158199011548f62ba845a9137226c48088a8a2270d2c889523b8152175a91cc071223d48de32e91b0a4131a9c90451a18f8a46843595235a3421f12919c86301150576085818f02b948c60d692228b0316142c0522f884601d42c3846aa45b17d42b449058d3611a6211806b08d1236648288d8a45719a42a6873ea2ff093c197915922fd211648a8845074d48a6085818f0a9200e4092522787be0c8290bc5750836093c34a9217244b0cb48ff5223807e024a910c4230d361294234521f840a444a47ec75711fa202a90ec76306bd486e0d380968adf00fc048456b8ad616fc2b752198ec6163a227c421089d485e8f1845aa42b17dc0ed52138b9e17242c446358c6a18cc8fec32d046945fe0ff917e86931b143704345868a0d248fe521182160572907c2b922ad47e614e80f0a3c747e443945818b02175a47fc05923e10d4e1a88353078123f642888fe91872414461863c8eb31a4420d91e30af221cc3ac88b111f9483610282448f5f1ebc43448f5920623d2905c1ff00ae45fe349917ea4130d341225207883200bc21b514b8352452a902c7e30fdd45be13983c090c745bc4315203805e1642900c1ff0d260cd411a51ff83fe1a5411a51f188361a442b9845a91ab235440551db8d160cb48ed916d23e147f614a828d078147ee188814ca3f322c440451f790e647be8f786aea3eb172427542b5856a1c828f9c29709d2034a8f8c65b0d6947be45888d2a3db458c46551eb852a07548d44591883219a42a384368b1f163c2e38590a25f01dc89751e98a6616328f3c7290cf6195a8f2c549086d430e21090c291ab214446a86b0a3c71a442bc845aa3c346c402c91df91a61f0e045836191621f0a1afc35f07620d828eec03d232945760fe915ca3b707fc8ea51d983fe0cbc128823522da1ada8ebc011001a05f20bfc00d02fd4756345805f046911962118464a3a7201c3ecc8e50fb10c8e0388468863f0c8c1d5831ea3a317bc8e7c60b0c51444e03b9112a39b059c307858ca39704dc2fb856891ef18f43a988c3120a23da8e4c3cb07aa2dca8e3c79516d1471601e8091002e034a0c2c1851e2206647ce4185832e067478b4181830a00640c051c3a38647147ba82551f3d471612c825b1ed5470e6fa8deb04ae379a3aac6870cba1c8c35788cb120623d43aa51c18406011c10e51bf87da180c89851bd821e051a8ddc527234546e600f80c3219546de2f480bd1e7a1b7c8dac2852367243c40fc8e7103d208e42f8822a3631a2435a51af84ce0ab28d6c67f044946ae2ae85d6a353029406751a787f60d628d2c10f02fd468e3cb862e910f21ec4858886a343214446a519f8e1a1e12108c1fd006609f4108519d821e05328cdc1430639466605280f0a32f02940765195814a034a8c9c5cb078146260979188a3230814123c6a7048d463e3cd862ea31b03c413680a5053518c621085ef0be21142317c6310b7a18ba427c3a710be213a41ec9011079462e210867b08a217dc2b1840ca31317dc20641df8386077a8c3c0a501a1461629a873291df24144775183814a03ba8c0c20704da009a8bfc32f046945f600d8656a2f7106c031845aa2f31ff4478c8e511e145de16b83c0a2eb01340a45173840a1a8c32b51718d4601a4121516f920a)) (q (ReplayFast.packedGroup 6 0x1f9a9bcc6a508d14dde4288910a6eb19f410f53738986175a9b8c90f10fe135a9b7c7e30fb94db6025821ca6d719cc10f53698be644129b3c21f043a18fc0068080a6cb17cc0ef536380ea44da9b0c3f50706105a89cc0bd01be07ac89c935f8f9a1fca9aec05709021a54045916b08b54d6e0d391a4a6b319cc9abc04104414d5698f82f12299440e01d931f220616429a5c32b269542e603690b8a6a71a5411953518c1e07da9a7c00701154d363458057252a490416683ef26971f1c41382ac914301c44505233a46616428f2c02b247e218c8f246698a9a19a215fc06f057d4d2634586b489cf0124273844ca68f00ac24692eea68b011c11053358cfe4cd2994c04b265149663369258a687183c85b472d8e5a0b82972c67f009e4b9203fc07300fd4d06025867d062e088a99fc8990af54cf6024844aa67719fc0278450a67300bc045529986c24a6299bc30f04454cd6027844ea66743d421a533185724662997c2a525294cb633884a711cd49ee026927a91cf0124473532b89ae21fc42553138ce24c4a994c673264f0c34111532580ee43f298fc2f1263d4c8e03a913ea64319b421a44a18d36128298fc66b04254c7625f86d0a6370b5c1ae514da29a0de298cc68f04652d061af832d168112862508322a62f01cc9735315851e091431f822304420c0414582b707820d1c670428f851e0c2410e5313893a1132988c28b078143de87b8434a61f0194052900ca61b00e41778212a617017c1969240a613154c983c88f10994c1633e8222a607084c8a38632a5eb00ec23a92f504254c0696888cca5ff0b5c1fd835ca5fb16f42c652fb8c7e44d297cc1610225025e03381ab012d4bde3398220a5eb1fec46691b0a5e7171c31452f1807619b497782ef10d61ecc10952ef8a9210da976c7490ad54bae177915d229a0dea974c66d22c2440c21b52e78d3a19cc972d20d0102088c86b8220a5c719fc11152e1808612a404a52df8cfe088296ec29104414b6e0c792d980c215d43d5c7ab10e14926085809f0062492296bc06703560242924c41b2492018296ac041043923ce8ae866111e54b4e0348090a5a31fec10952cf80d6129404a52cd80d6488207ac2b901e94b2e8ae92c98ff6233435852c7808612ac04a52c5826a4b0e1f092c18bf2103295fc03b0cc21acc46691150ff610d48b084c504ee4772954c6610d69496601d8437042614f492c52958d16094c11944f580ae094c91f44ef89de170427a51f9a17e40348ff801f2529432e01c92a8a01b1a5403190bf23f208ca15fc2bf21953d3e7a7857520194af691b91e6a5770ff41ae52a3919a4454288915ea3b3197c951406180c247623e9c81f0fa54ae630d92b7902e22d295ac2d706314ace3538080a56309cc32b52af8aee1d5a802c56308a13d268028f48a55b1d242b252ab86220c2c20650ff80d602422d6c4c922bd10ce2d690ff08653bb63b48eeca553152421952a785c60e427bccf791d914a268f8857325114a963f1909ca3b7196c3574f79a3b63de476452a390d2479a8fec05f23f93de60358f7109fe447c3508f78a5432334357529f90921f8294ec3f7082d4a6e88a88cd0c654a664698632a52f4454466915aa52b0c940c152938262044a948c65d0d69479e01a91e68cd319a421b4afb95f62c540aa8bfc95f705640ab8afaa51f19c4226528d87ba1032945c3f903e540362bc900c9e9f3d2c2b98f4ea51321c488485aaa50f0b6408942dd85ba044a942c5f903b54a0e2b392818b9e13b293fc06921d140162ba857720091ae63fb85ba8d6f0e1c1af46338d7218cc35b51dba3b63dc293ec069012949ee2b190c2a4f301ac89b5273898202b268acd151a2e175a930cec901f23a1291bd0f5242d489690b865f0072233488a8436a42f197c35951e78996457a8f0c7850e521e0a8edc4fd1edd46de30690b6a2ff0ff485b513b8be6076a875c5c70ad143a615d90cb8d460202864c65f23611f5e32d86b080171f5c00550a38d5211aa84bc69b08d505462f0815081eb01b407a4edb8906478248ac7951db5242e0e190ca92070f4c851490180ae45fa3acc0610eb123ee031921691f309448ed48eb87aa46da474c789212d239e210927291cb01bc04a48c9807a0242463c0650121231623f92368c6b017c31a48bd8842479a2afc063244907f60fe855e9177143c89d48b18bea43aa0e7c1bb039d07960de81e483d706f40f548af8bf243a2109c1fd042507460dd81d083a706ec0e941cd83760732218c419086110ce20c84328873106421c48ad86ca43220f6c1bd03d907a60de81e883cf06f40f3423783fe08da22dc41b08b508ce0ff823283f30ffc0fc485f89164982086c85f02191fde42f87f68fd7217c3f547d190be1f42423c8bd108d224e45e88ba910322f44494851917a22023d4c8510f511ec642887b08f8b21443e247ad91621eb2451c8b1114521ce458887290ff239c43f487791ce21da409c8e710251f3647387cc90632404418481192022042454c90b1151205e48588168f8f242c3e3487b921621ea424c9151091028e48a80a29073245441c48ab91ca23ea134c8f904d11e7e481879e8e4f23ac39348a991d21c9a31ec8c90c79229e463863c914b231431e45bb915e16ea426c8a90b75212e45585ba909322942dd4847915a16ea40bc8a70b75) (q (ReplayFast.packedGroup 6 0x4c8601d9320a6a7018c9a954678cfa519a9e1c5e5278553de24692028cd300e433453ef83524fba9adc06726b54f5e1ea93d6a72717dc9c951eb808a47aaa7ac3f9236d22be0e188ae83f307140fc54f387ba0772112c6790449401633d9004a94b108ca5252df809e4b7a851c077214546b602791aca9e30fe4a2453dda7ba09faa2bc5eb28ad53be2f5923d28ad53b6306862aa9d710340ef80a5224953a60a081e0a91f0b5c0a1948ea74b0f5c2f687e32166073c9d290c6a9cf179408e83d7039d53963ae87610dd1538e2f885250c4d53861e38404a9bf179ca1742998bd60a62a6ec1430e9215a2642c5ff0bc2186a641cc851906175a661ccc303d1536e1b58392a9b307ac018d35f020d002e04f80310015535e303815703d153562cd861ea9a718343ce862ca9a3164c86d54cf897a178c2dd53b58e924ed2a66c16507fa0d62a65c5ed03a13b162b98ec4a32301bc8c8429981760742112c0470532089219fc02f0cbe3b6c344865f236200bc46688cb222a458c21b859729110cf619f839b06791bde36286f6a8971814296944b0af9532601686611db54a5602b9294a98f197c4349202a4b344543fd9258a00b013480254c589562412a61c03b0cda10daa60c067021e069c0c151e380c2478c98554bf85ea084aa5ec00d226952ee21d84b8a907493c1194cf9865a08d2677cceb19f211cc6775161807619b48b0517d803a45f23ffc4a729051f0e98681970f861ffa89ec19922794c36336930ca973197c9a454b78cbe10d2a5ac49b09c64512a55c047295552ce0259486a963013ca43522b91e21cfa3d7c7af245552be0b681b2a95b069c04854ab8cf20a6411054a98082521e14993f290c7218c91f53378cfa4cda4bbc563290d24a649480b912ed43068609160a94f00f404a54a5838e07241028077004d528e15e80f2a94317540e185c503920354067804909d54af63478487049a4af2a4fd337044643ce18685689a07196c12986b299e7340c38b90f318a231d407e8cf2a1e70194879549da38e2d2aa4dc5ed07ae1e3aa4cd0b10811340e38b8cf30e06324427f8d0288cf01dc2335497903e2162686d2090b1904963ca8d0c8017002c09248fb890223eaa4ac1930aea4d72a3fc677008612a4a3f549388ea4322a48c68908f64af2a47c381063950960259424a91b15c4a44548b809a46f2a44c05908b5521e18b814ea90b108421184b4a90719dca3f54818d0e1ad2a3fc4e3089951f624392bca8f3016412a9478a8f7093ca3cc19d011551c6a388210950f2a1ca3bc0bb171551d6466846f0c6551ce267848f086951c63ff8361269d48d63018396a42301540c59210a42f48d490b546f87da1022a36c15703cd1eae2b987ab23e151ae354807725c951a60a181370721519e187821ea8af02fc0e846e98dc61ba432b537b8a1e177405f81d126f6515aa32c60f0ec605e42c65463907a215aa30c7890d9a175aa2fc5f7015602942eb83af03bd51762f09396a5db0514976443f8a4610fc25c545b82e205dc0135425862e5092a2cc421084a13aaa2bc5dd27a151560428108a8a70ff4307817903ed51462ff8c26a89f0ff40b281f2a89b183c0b381f4a89714143dc889ca893183c0b381f6a88f0ff40ba81f2a88b1784a1754438bc250bc444861aa883145c300943f8bc250bca1ec8890c3950ee3e888bea8730224084543783c249ec27754358d7a1174257543381920782a18c5cf0b9216321cbc1eb0513449c30d428385120e5c141542f87a602e40e8542d8c062c3a834d0571c9a11dc834542b8a5a165c2a954298bd24dc49eb5427826a0c7a808c3c728453fde704901104a63fdaa12c67d0449485609b9214a7eb0f849fa4f3d8bba4e7c79e542384ce0a12a10c52d1091507e09b8566a83b05ac0db541b8be6433aa0cc7970c55505e43f87f2a82b061c0db541390322094153541186321d1c9a2540f8f32105aa06c6a70481502e05781d8a813099c47554078e7a0beaa02c1270a76044aa01c3f707ba50061c7879b082d4f6e1c793daa7ff0f641c48416a7fb01bc67053cda79a24329fdc13506314fe641882f8a7ef02bc13f53f5826a07629f9c67904414fc63b28782a74b04549d2538387a64e0c39e87eb12264f5a9f7c34b00e644aa9f6c3d9082d4fae422881905014fa61c58416a7cf19e410f53e58fea20aa9f1c229054d4f863cc939aa1e343c417c53df8bde4e1a9eec3a105f14f6e1ee8416a7b3208485281d28b730bec4168835108a22042dc8552a7af1b7c2f48790a7ab17a479e53d387360bea9e8c4bd09ad4f3e2da8552a79b223c2a953cb8472469a9e4c7ad114d4f1e37586e50cad4f1639a90c6a7870f4439e878ca7830b5c18e53bf8b9213c29ded0d10f194eee868878ea77315a42e784f0a76f12f426853b5827a15a29cac3d1272a1e329d9c83d0fe14ec633d844ca75f14dc08953ad8fd622529d5c38f082d4ea609a831ca74f14cc2c553a58e6a0c729d1c22906714e8609e831ca73f24444498616a73b1834862539b87ea0e1420b53998d4a11920f6c60902b6115489981eca72f046c0e75395a1e20bea9c9c14308194e46447854ea71f17cc946538d8f364dfa9c5c2cd10894e261748286a70f182c3155385a6f6134a9c1c3cd0bc602fc9c0c12303a54dfe2f7862aa6fb1a74120537b90fe) (ReplayFast.packedGroup 6 0x3fc01380d90df60b0498e823d0cad1a0621e8680aa5329845b4808506c654a4a95552f8bda539c14c81cf188630f408a952d887615aaa95c3df14c22da40428c0d05862f24114825d04160c8408a813f033e054c0ac8c450b1e487c22f918d0122038c6dc552987be0edc180829b015e0b0c07f91b581c62f22220cc29070230341f484412369549e1bb8392aa4b0f7c5028a0105ae5484a83878910aa435c7c68bc88d970f2c5028a010e921d1c3a1901f1886244448990a510ba3e342058bc907ce0fb41f48b25181a071416b823b0f121b2c86b83c1174a0f84a6f8ac88477195ca90823b06b5548e1db829a8e6f1cdc4615507a69e53fe9d28ac8a03f1cd43a494ff0f191b366148793203e46d4a8386ccaa431d743b08656aa0f1b4c36187930796281450087850f065464487881f2a0e0e741f583e91792303416194e5174a30f4a8bc0bd0509541e1e586d30d861e14a8c891310ba2444852890f103e1f34486888f0e92310c2f287430e8e1cd43c18a051402541c5d294e129be2b241f095171792404405780bd03c230f409a94e52a3b29841b68c0caa2f2da41bb951714c1541e3618a0514020f7c37286ed0cae30f4352875f05323114564852d0aa6153c08a842903c212bc25a80af29f7142c80cc07b02111b363c9901f236a1b0c36687849d9f0ddc5b44ce590a22082423c78905ae14b437886cf01c60ab47678827164a1f8c1fe94e72a0e0f02366cc29236a543c36183cb140a280439a87490e8e1d0c621950d0bca2f241f58847174a3394133950514c21c84378869f0cae1b342968c4501c653ec156882510a5211e6148bc9108e1d8c3af8c0d16d209041b582292031211e61483eb108e2da45308c2906ee3e72a87c6c30f051b3613385e50de21b3407182ad104e2234859854f27ae10a461e852309d54aee16b92baaa1b281450086fb2a1d46d63618c29079628145008363071a0e045b48a61181a02141f494f910aa216442b90b30f9a00240d18159188a46d436995190ef61d6c3af950caa331cd43a4879129ff179462152ab8da6281450086e50dd61bb461e85e90f221cd43bd875b0ebe195a8dacc2907960e0460683e929f221643e68853107220941c683630d8646d43bd874f0eb61d7ca7f51b598520f2c1c08c0d07d253e442a87e3071a29843a492ab1886539c564501f8d861e4c61483cb140a2804220839d07d60fa45e48c0d07021e143c187350e921d1c3a1876118861bec32b85e52a1e1b9437186d3174a30f43c880bd236911063618c29079611041c687850f061cd43a487470e86310c2f295191792407c3698791121e2444489881f214a21742029515174a099c14294df015e2b2409a83e103c154565028a010dca195c5b4876106d6303280fd51917921b0c1c687850e92310c2f287430e8e1cd43c18189079611bc6728ba5108e2da42b8875f0ec616ac1208c0d11460dac11488d3080a406c80e94bf10a6407c412950299cb339439095058a16148ca824ce584ce1bc407182ad104e1f8ca8a4847988a14b4361838d16d25474202885310b642bca8f87210a4630f425e860519ca211aa8fc3df140a280434f87650cae0b5c3c4826f06a649d4592551d87be14b41c68a0514020dac60682d70ec2195c3c4826f06a62c940de951d01be181c0f586d10fde12ec40b551d837a14b437886cd01c6181438792750fe61fdc3e68829299e0abc61e824f09e2546e05780fe86a707141a994ccaa331b0c1c687850e92310c2f287430e8e1cd41e58a0514021beca8786d30f222444852951785862e94a8ad4df2a27433c564551187c21032a87c7210586142c2918ba52a0b30f405e86df097a50a2220c6c318520f2c5028a0114c254143c2877b06c60e04a7c874f16d23034429885910ae0214857882510721f340048441188a1d6c3af94ff2a1b1ba461e950d0dd6542aa86ca0514021ba461e86570dca542e5d280bd0a220422a7fcb6929fe2f2411483390742542607182a6a9ff29843618a05140253fc32b950905862e92a84cb6914c21b0ca8487210a16148ca2a80bd187954265b48a610e1e542461e851129f9542621e84af09de12e422f88c888832da4a6b81590b2e2c9419d833d033e310c0e282cb045204542b48bc90ad617441ff843b0886110486a8c3d04422e94a7783212a0f0f84564550594c21b0c61483cb140a280439a87490e8e1d0c62185970bca3114a7d885310aa216441287e321661f34a73879115921b4c95587830ebe1d8c32b8c0d29fe2f24a8187210a16038c083808516d1540e37880e3055e54061148b68a9ff1be41398721263a0b0c2858c3d16d22e94a7ec0bd28a91bee37c86fb0cad53eea7c87830ec630341b68404a9f30d8c20254378bf250da0f6c3f103d944e61f99138867f11d419f54c7892e531a8f1c69523c544f6246913c9a071a2c681545f8386517a9bdc3d326f551ee02b947aa8f31204a3c5471806651c28f2c48b23c94bd633692f4a373003c8dc548f8e92523aa6ec5f729b953462ff94d0a97f1a148ed546d8cd652fa9d4c533283d4e5e303946ca69f0f849d4532f879e4e5a977c029269d13d624b84f4a5d3015c99751f380764ba20e0c03925dd06fe02491f2821b06fc08640a38382028a3d4c2010f5109a61008268a8af0f4ca2b54cb87ae532a998c06f2661)))) (q (q (ReplayFast.packedGroup 6 0xc041e0518b828607828bfc0e30a22041a8b8c5f729d5443605e90ff8a224f42767c6df2a2d23ae137931c9153431c08a87350ad51bae30381ea8d971f8c14c468181be05540f2433da15e0c2e429840486072fc4131c30304c60c2c2ec8c2907960cf4369878f1222244c852885d0d96536a19ec30304c60c2c2e285c318520f2c19e8ba506aa30f42fc8ac92a561f8c42a839308160fa4606868121fd0d561e593d511d6244c1ce885d08150cf661494690d860f2c8b8840b16d2214c42a952510721a043c08c0d0e9e0daca83430b8bb230a41e5953310aa216442b87e321661f3440980090f1e1e343698735067a30f49ea8299174a2b24185838d07021dbca94433d8bf217d45648c4329ce0e345304263860630a43c986c30616098c19e878486a70ff41e0433d8b86171419e8ba50da60f2ca8c890f1222244c40f90a510ba54ac56485f907c230f405e828505060e7410594e116d20ddc1b58a6127f6303219ec6c322e21e1437586d30d860f2c3a195191226217420295150f05098e181879318520c2c36185bd04c60cf43c28ac9174a54ac3f188550fc220940dd8c290d860f2c39a87470e865414a86872117921bc41f58267080a0aa442282ad064e036406f8c0d22fe2c9219ec3030f260c2c361878518520f2c18185c30b8a45c43c9830b04c62b2419e840507be1b0c2ec85c1140a280439a87470e8654345e48b6906ee0dac5308c0d05ae1e0c76795210fde09bc3f183c1039e0d54931433d8d8617642e0885310aa42bc41287e303a20a640578c3d221a17d4291843d18861c8416194e7179229843c287830e863b3ca818c0c84c71b0c2fc8c3d04c62e9436f80bd0f0a1b0c1e587350e8e1d0ca8c950d121e2f2440f901084c71b0c2e285c30b820f2c237917106a61014429885510b242bc41c8813067a298442387350e8e1d0ca868bc9216617e461e951904c64aac6068b6907c20214114825d0416462c18c48478d861e12131c5c30b8a435c5e482d70bf230f42fb8c4307c21704a8c86d50db64aac18c820b16d2280c4ff808504ba098c34586af119a230c3c1852f0e8e1cd45028a010e9e1d8ca9088a9188a09bc1d08597108e1b42955c5f9200a075c74484cf1f2d0cf636181350f0a1e0c5b487350e8e1d0c3a7950d17923b3c6068229067a054c0d94ecf940a28043b195212a3e09bc36843538bf230f42fb8c4307c21b0c2e185c1079628145008ecf14c21e143c18b690e6a1d1c3a1836b2a1a30345e482d70ec65484622826f0a5a0d4c3688b252a3e06f430387f7299d45c61f583e91792435c606430b98520f2c1b1838d07022da45308c0d010a0fa4a7c885510b2215c3f190b30f9a002418586d32a3254bc1e585f70bf2310c61e950b0d864aac0d1815922e14aae2cb9171a5563112185cc2907960e0460683e929f2215c004885910261f3442a90b30fc6214c41c8825071a29841b1830b22e254bea978ac8a2e330a41f48b69010a17e461e950b07c202142de82c3179208a412e820b23160c8408a81d7033e0a6c0a98155076645c28c5c5bd05960ec419b815302aa45c60fb8b2486170e345308b69010a0e0460686c30e6a1d243a38743061e0c2ca8c8c432a1a539c5e48ac9045217e461e86df174a45c414d82652a1145c62fc80af018e04248c5850b099212e439091711f0554ce1b18392a5bb011c96e539387c24e4aa98c15b0c0e07a29fdc2d727f5544e2e784ea8d9b04f42b5430398520f2c36683032a261b4c36595310f1e244448990a510ba536e5b486c3140a28041c994db06ee303453082d7269e1e0456494e5053230f2a98c5e90bda179461e8ac91886050ca96551398520c0ca3486c3140a28045b4951314c20ddc042839310a6215442c885710721f8c85987cd10260024a928ba527aa54ac61e8ac90a460f84a988c0d07d20b24a99831d0636045409f812d25be067c27784eb02aa030c2e48b2503f2009aa99c2cb2a6a54cc19d553585b20ec41f08a051402054c0aa8159164a311430781fb01b203a407580ff004e02bc09f81e0aa4b30a453083770726215c00488591026214c41c8855010a0f7ca988c0d07d2549412e820b06360b2c19c95338e9e1e02a98c2d7274a0c7418d8ac9022a050c10581a5033e310c12e859702a6089c90e8c44aa272da4a3486c30f021d3c3408c0d07d2536c1b5885310aa20e43f19507174a544ca95c5ed285d541e1ef950705960ce4a92c2292a551a06a3486c30f020f2c5028a0105ae1d749a78ac90bda54945d280b9285e42a43f387e30fd62f2440f88551226102c9ea839d187a09fc105831b0d020eb4a9086fb2639549616b934f15920f2c1ef93a50636215410c840b2a4a0fb40e28b24aa570b0c5e454698d860f2c39a87470e86407c489885d07263e342058bc907ce0fb41f4950d164a30343b382d706ba059487fcb6908830ddc53043038d8630a41e5838d07022984606909910aa1f8c859901f08821dbca978ac906061b4c3c785e90bca30f462194692a590c0e61483cb14c22da4606909910aa1f8ca978ac907c2215c004885910261f34859808506c628145009529174a4f5461e852305920c0ca95832103c24b7c02384b921fe12baa95c115033e054c0aa8159164a31141ff935086070f841d883b706020b6c16c83030d02078405780c30192) (ReplayFast.packedGroup 6 0x11bc04480991bd5045e30494d881bb0b0cae083630f521e4c13b803105c627fc5018a6106062b245e495bd079630d41f5840510aa21641c087e31026471c606958f2996434ca198229013e00cc08b80dd04c21e7c3fc8214a2f345e439f55c3810a37aa3d4c2c30f51407e16c810f06311ea601883df05c60c0c5648bc92b7a0f2c7c6885510b21f8c859881321a6532c80f95c1022a02bc1c080990f5237ec10591ef076e0c82ae0c03105c629841818b692b7a02641bb8deaab7f03ec7e755bd94c20c0caddc087186956e61e5878cab6f02bc0e655b585ae435c1fd8789047556ce0b381b2ab631d2409e831eab5f1a7c3b255ada55656ae07090e4a873146ca1c55a9aad60a62ad3d20505312f065e08229180956961d9829aaa130f2414c4031871a00c285ec06500da06c2050c16b08be163a018d509014200c417183032179433648793d6a17b433409a83e1186a2e94592851507da038495587ef0fe621ec3e695a5217a0782ad2c5f90bee30f462186df017a146c21584d4ab47102cad0c8532b3f42bc95550cd826a0f841ff92c527ea43342de959da16e47740dc559b87da4aaaaccc5bf0b9e13caacac3ff01ad55d6105831eaa130b8c18180a1186a2b245b49549174a02243f380b90f9a145408453f7841226ea9dfc3e9247943561ef83ff27ea433406080c70b7a170c0fc90d5004d4ef687694ca814716f49df40a1858600c61e580a105ae00c45e48ba507d6099c05187e11032552476783e1026a4fdc61e40a3979242bc4129595164a533411395088063028416b82e307be028c09a934f2a7e0c6439a867d04064ef48e38303140a2f2461a8c3d07d6022428d9575164a037c0189594a77b0f7c09a953f277917662ec90cea77b0f2c5e48c3d1f1a17a49de40a397920f7c05082d707960b8c1f580a3060628045028c3515920864aba8b2501be56543f787f30fc61f3486994cb053204540578c3d06320c7437682170e92471c227808909de565e2858106ab2b037c37581e5188a054c3b1959386be119c90c5575838a0ff40b2835d2a4253fe3c4826f078108661ef82190e8e0c6a051c3eb07be0b5c1e5840b29fe2152050c3cb05c602841818bc9181a30d45d282672aea028a199c1bd215e20941998844aaeb4b1461e93930dbe02f4767851b18862084215885109a9028e5d28a0313fe028c5645549974a54ac56440a185c60f7c0508303181a30d4aa48ac9026a54fcac48c3d186a44a4621844908563e5c1b591c6aa931e4c8e38bc9181a2eac1e580e328670dac1148089080a214c42a8859104a1f8c3e68813055e0a6408382610de230f428586ad2ae949be36187808f530c0cac7426382c649ba050c0a117920f7c86685d927ea0f2c7c6885521661e3439a8291284d02865d583cb04c62a5420585ed07be09dc42a94330fc642cca658299218e1e3c05086630f51098e1e58f8d10aa1f8c131811521a62b22131cf8d10b2204c42a90b30796098caa4831f0416563aac8c0650129563e6068c3516d20dac114808904b954fe066953eab1b29cc06f8a94a79302bc9e4558b84523bbaac4c2190e8e0c7a9fbc3190bf2082c9fb81e0a1cb43943f95587820a1eec41055858a2a240aac1cae72a5629ca9d7c15f275d560628a84550a0955ce41c882504520dacab95551837206cc033809491c314cc8e547a98d921ea447086e0a867215442981bb274a0b2c42253c987c204d4a9f50d5838e0b6486a53778bda0f5cabd81ce9ebb03acaa846f3a0623d74196904289f34f5416ad37722190b4e09f94328463082c18c40a381c60fbc13383d5037617b405c89032a561f843f38825108a1f3440f82a7055a0b4c16a80ff050a09fc34782310de613e436e802d01464f22375c0df07e61baaabfcecd27fa3e02abec2291f0155ee87690c6a02302e4a9590112af3207c3f3553590a642bca9a55778a4655d63768720aae74e8c1d082a6aae3465c0069194aadf01cc0405111a2221b82ab6c12d027e009aa9acb010c122c04a9a81eaa78b42cc9e2556ba1c6102aab4d0b10815559e38a84f0aacb10ec2775563a5be15aa8cdc3e12335558685881eaa21b17a436f910caabf1534912555d87d60fb4577555ba8b607daaacc4c111c5555e7c688532aab42bc93a43bb876e0eb41dd92b0aaa70edc1d6831aaaa303a4013554f8bca1e42399c2db0e651ebe3d78668aa9b0c6c18e954b80960882aa4c7350e921e3486385e51581551e89682c093770b64013496f93760dac4b755458e8e1df2a89c5f50876544c2b2554384ce0f542f486df017a3b3c410885121fd0cce153833303c955061ea85ed2a5643b43c7553f8bf20782a9ec13d2a5954ee0968026a9431eec42d45d58b8a1754a5084f0aa733f1c7b8824d1f0d54de7658ec9049a3b5aa91c40d2a46077a958d0e725620f02a9ac0e1160154be1f683e9160154a602392f6aa4b02148bf4bab87d62eaaa91c04501a5547e0ef840d008a4652a8cd0e30725545e3618720aa2b08a47654bab87d22eaaa86c2db0781542e2108423095d541e0ad81e4aa0b548c19055038782439c1378656a9f3038c0708aeea9d7526487c48e383ee42dc03680f08def232c47186f6a6230f7c1809310a9b701242285469803e060a8eac4b923aa12ba9fdc06919c14f4621d84eaa557038430481eaa4c7)) (q (ReplayFast.packedGroup 6 0x586c707933304ce0ab43948a6107620fd418d868104161fbc3f987f107aa206c414883d26be09fc13080af220d4d7e05e86df05052f063f88009033d1ca69a783b127fd0ab605383e12c362c9405383e12c361cd45e482ad0da64ccc06e935f14c250dc0578441017a037c1338e0f0cea2f0416b83f524ea1fcc41482a7044e0d6cb0487290ec61d8461e85f90dc607848be91a49783037c1338e0f0d021fbc3f983d5216620a43c882a70bca2f02a1bc0df04ce383c1ea82851032207c857890f03d616bc3c842ad814e0f84b0d8b252a2e4ccc05e8bc904ce029caba80af01be0f84b0d8e0f286e0b5c1fa92750fe61f3441482a7055a089c378835b0ed21c842858107010a56ec2918b5aa86f037c34087f30fe21f34414883d055a1bc413094370d86148c390426196b6098460046818d023032a1bd5bb2b2e50da130c15504520dbc130557581ba4d7c530551781ba029c9af8bc907c2586c06e8e0f14c22e941338b2501be49d43f987cd105203fc08282ad2b76142c3789516a823099ca7c535f87c204d49fa93ff07625042854d35f01fd4046abc82849dbb21643e695b69d2f089c1ad40a7959217b4ac28bc907d60f240dd80a7266602e4133952b202242a4aba88450fce1e2c165881f1d2e574c13f820b063e47ac0718edcabeb01b40be557587a61f8440c81cd2aea09faae9c3d306360c7410581152ba557a605c95db84ce09faae9cdc7039955d608a9574ab1b183c0fd558598520f6405380dd0f32105c1d8831b2a9a19cc3c251b58e121e12053c0a71591465e868840a982b3a247669197001a46a2053c0a7182a03745d291b501720b8cade95e8982b03741718031176a2e1c2f68303182a038cac2558389924c82abdc3f9216d029e0538ac8a9f30f549eb91b31d9d029e053933307f20f6439a95d31dd9503e307817903f5029e56480a7266602e406e963716d253e407f808514c14cce06e8ba49ddf0fbc6064eedaaf654aa6e3d57904fd07263f58dc6814f0f640e480a69bfb02e4af440a7ac660f6405382d707ea0c646fe8eed034e105c38d91c316d13bb616b96091dc757e41ae4dfd814e0fd4b1983d9179237f45b484171d923b3438d82571dad383e1f98b249bfb0f6405383f501ba1cd4ac680df2b061fac48995d3218d0cce7078dfd04ae3862053c0f3014e0374a7c8bc9181a0ccc670940d1d9a57d4aed43339cda3b2c1149332814f0f6405381c987f2503a053c0dd2c660f64b1a833305ae0c6409c91a9019e072405383c129f2324a199c3d92c6653e406e80d5015e06245e48c0d2c6e041407f8ee3001e00540068013027203b46708319076e0b6c1994ee3815e03745e48c0d2c6e03fc08280d52352033c00b80210046029c6708743066701ec06e82e30e8e1d24771802d1dda0ccc77c8eef04b21a2c330849526021ad2776c7130d761c2498e86569dc71d2403d80dd05c63b94771833312023bb2b1bc7c90fc65522b1ac0dd2c6606241ec83b107ea0c6409c813d2352033c00b8ce12c6a53e45e480dd07ea30341718ecd1b6a3b2c19989010ed23b7ab1ac3f501ba58cc1ec83b1063204e4067801719c246a40d394f91d923b347658ec1065a09245a2563381ba19f41108317008206e2b18c5d10b86159a999cb2d01722a02779c4cf26650cce1f78ef3165a2a0456a8b6107ae537c13383330fc13bce1148ef304b636e2af2d5e51bd63e041298f9eac5f1444b14562d8d4e1df2b15d0e30811330e2968607198558a60718104ac4f427c084536fa6de0692b11c5e72c452f065e08b60ab97232401e95caac4b0fc4a6c48cf91b6233ab11c11d039d58861268f80ac3f08f416055f796962934afb8bf882d305a49e5561d823a50aab0dc3f9082d586600b8ce0ac2f172406080acac2b0f5c14c561387ae434ab08c6bb0f051cce29c875b0e861cca134c2690f4d545606f9514ac1f14b4661560d8b865442b05c4751c79582616b8358abbb02bcaee4dc792261e426e1cdc31b8d581e0718edeac0b07dc03690b6ac070f7c09f80c703b1580604888c9007e0762affc5c703ed57f601e8092abf736dc6dd82571b8157e6353806f010157de042836f1bd557d61988edeabe30194af88090abe7019404a95f1801e03b2af7c065233157b61b7815523af3cfc6f591d700ce0242af5c07b036957a6a65909f01fd579eaf38255049e3da2af3cde90492379aaf2d5e504a2093c6fa55e59f16096c6f440dd858e0372af1c3050781371641c87e09b8737143c58dc2a49b019492655e1a046387c12a8ffa81bb037461455df84ae3da2aeed0a52995576e03780731d8157668228f6303223962aebc067030557563e68106aba71e4c20b55d1911a1f72ae7c01103055736034920cab97005c06855c988de1ad206ec40301b9570e2d181a481bb0b0c06e50db8b2e436a8c5c76302f20d72220c5f7231503765b480dd00620b8c18180990062110401883812b862982ae3c5e9099a1e3aae2c00d19c12eaea06911d19c201cc2c740dd879600c406e82e306060264856939314c22eac0428bc9181a30d461e8c43045210ac6f48ded048218fc2244bab9756547420288590f9a2cc45aa80872b6f038cadac515020d563e16b821921ae1e1cada543387d20db420453b9822a56da3d4c5f52771098615383a1066d085632d91db0d62) (q (ReplayFast.packedGroup 6 0x9641994fef9c0e096c12883329c4b37fc1298fee9c0f381c712824904aa0cca712d01b04963892703cffd1fea093c7034ff3a0123fcc12682591c2d3fce70282531fe540268048e53049640caa82c3df00920134a8256b987c2070c4ddd0e713760f02b5bc06d00ca06d28cbc3cb232e56e2b5ac60307da187489381eaad670fcc91a53a387de4e8a1cbc60307da0e5ab58c5ff0af551a600b9468a8531b7c1ea9428ad5f0064006814ea77f1d049df56ad87da2c92b55d2df27ce470427755cf8246573cb2355a1ab425382b54d1c126da07629d4c5f727511f0e01787c2acef17dc0ef55fbacee57ec32b55f5ad3a57d2ac2d585168a2cec1b28b4aad4f031c09981d8ab77003cadd56a5835607dab51c00f001a03bab50d5492bad5a7e0208090ad3b007c00c80ecabf745f401180ec9dd757ec12d8eea9df33b9477c82592bf51cc61f994d885c31cc41705381879e4e02b4dc20d16954e062f39380ad1717e4099968a880f0f2c1b293c321a2101ab4cc74927415a5e0b5969580ca06daaadc60f2ab5594e01e81ae8fa706ecb2987d303a554fe1f1953e83cb067cb1e81e4a9d317dc1f180c729d159be08d966eaafb0d9cabe56938c1e47a2b48d37527ce47048d6936d2a695a3e1068f7e97832f040f4568d878a0beab45c0c903b55a260b281b291d35184474568787961e3ab42c75b2d094f1e3ad875f278d5a163af86e88e5f1a9439755598b925562b41c51b02115a0608f942aacff099c1e687c6acfb0f443c8567b859a0982b3cc36905f5518e007801f02990ba640d87c705d20a0274bc7ef0fe61f1c41482cb1d2e0a9a19cc2cd07d25884a318338ab4f569c955564986ca0cf2869d64921a559de010801b01d959d600f801901e10cee1b4833aa7170fbc9c55407879e591c87d940685f30b3417c4e959d2a3a2c27d8e8cace71cf42f2811f272959c636987350f2156a61e495a8acaf434c86381152cad59be08f8ac0acdb591c87693c2acd7592c85d56698ec61e0ab33d1570f05599625e85110a0d598e1f48c0ca7f3055c0d04815a7f22052b30c0e1272d597e2f590feacbb03cc736565b8d36195aa07c3fd281d1f4e17782e70fa609fab29c3cd2ca559664188814acaf1cd485a4edd9dba1f92b2ac3651819497e022925eac970f5cb2556538fc21f9c422881f2ca30e84172827e8f63046409087b09dc7513c0b28ee3299946163398222855f0b7c3a0918485570abc1ce82aaac9f1d8c0b69592aacb148cab24eeb84aa3baab26c21b0b9e4462af4c20d2bd1592e3f190b321a60bcc86354078246501ab24c2f5218d591e1e785e70246073ab10c3e90811583e01f8146aa630fc4a9855f78d321d92af6c25920914b8e02792e2ab9f1f9441882f6ab7b00fc00c8146ab2f01940785585ab0a2f341b88bf8ab0b0d9c1b58bd4aa93004400c8090a77f1d1432b41c98bda0f5c0e494caa66758847cf4ef7884e10842b24ea59d4a388c07b8ef6a3070854ae780d29f47460c038806509652c068a7963686070c74025831a842b005c00680d281bb00f493e40319f460e0458096470062085417180dd07c24e4ca1b9333060656f46218c350b4637ca999cb0114c1037606e96471f464ccc1ea8363185230349df9548a86f0ffca1b55358bea13cc2e7856caa5f11547dd551dab6e0244a4ec04309dd50deb0080eb00ce07ca8ebd5a10809438eb1b80410631085610a83811f47591ca1b46f7826a4d149fa42158dee08541b180dd1f462e045fc952f2a6a53827d1c21506c61bdc8718b2506c60fc46148fa329c1438e06e8b8715ce0f2ca9784051f47583c4294fa1a1c6538237bc38b042b2c9406e96471602565c10a83e1181a54741ea83f123ae3e9c386871f1f463e6cb0480e109f642bc7668f9910a601c420496012bed085606e8b012b2e038410a8aa52b0a37f210acb012c8e547401880e11d9a0af47d182b91f021a3c14e91d71f4e1c5438d8fa11f3e1bdc10a51d7aa3a2984a4e8155010a475aa8ed51d17f229341b78b4a9e7f0dbc79f5597970228bc59695972bd92c065809647858a00c2b22cc6b0f16319ab21c271018649cab20c0bd221a144444187d128a958fe1f48404ab1b0364ac6563d80121fc2b1dc533043710ec890417582ea4f2a09fc13f04360c7a16acc1b05aa4f5ab16c6bb2c5958e61f0844102864d129d9d3b3066d58de18c9517044158d616b87470e8608ea8b7c78922dd58ce29985f508761592b07d0af2c1105be0ba816f004d58261f892aaaba717d485a550d8f0e5432ae0c045008e0c7a8a4c5f5229137a66fa8de9049a379aaddc00d01e100c601880dd059156de464803d002e033aacbca2f010a2cb2ac2ca43010a2d12018c38b00610b4e2fc83e105a555d61e3840aaa771fc476ec0090341029e9c983e1038617e496288af237254eca8840319792029c3c982e32aea30a418180311f1a30d4ade8edca3170ff48c549e793ce27ac013519b8e92466a156c7490bee0ab29a2d517268a0c62abac799014d545e18c867d063946ce8d9879086a70b5c1a95437ab8230a2580c0311851029e06e80a705911a0630385972c1d0ab60a190b484c31fd41d340a7814e0ab43948a6104c2029c1f0961b01ba105c56a8aef07620fd4aa68b010c7e08a41b782411f01098605383e1082e2f2406f80a707c2) (ReplayFast.packedGroup 6 0x53a79ac79907164a72780c3dd03b11d5e2b986910ead3ab63398293043d39a62fa92810ad9399e18691c09ca31a2ca414e1f9bd209641298f689bcb047476e962294330fb43018ed092c7038428b96b482a3054486348418c1a0fe40fb483f82aa43e41b4953a8e2300bc33284368de709248f1463580ce00fc90d446988d237947244585865a0de441f8585217e18d22c2c841107e23bc85f975488d716149cc4081a2b247fa005c46f0d821da434c876d0016005400680130de60134021846b2e8602049068e1f2a421c443838273263a1b44b7b846c88d71db4bac800b0de6013402187690ee2013c006869911be1c744b1831f08de387c229922f08d606d43b18a191436410cba584931cd20bc47064e1f9c3e394483a847d21053946240849320d9387e72c8e5108f239224b1c9631cb2066c6ea4963833a065c79c48dfabc2093c1248e0c8de7002c006869908de1db438e913511be41b4829848520e9002e3b6800b0de61c744b14de5a0a6123483a496392c638ec72c84851ca1258e4b18493091a41624b1d0610912420a379c76d0ed21b04bac800b12c611bc227844d0bea379472c909120ea4c9491790371ec6093c0c8832d0e261bcc285917d2ebe403c01693549bcb11bc3b697590016258c6f28493033a1bce360844f089a17d4bac87710ed21db438e871320da421c8be922f264a5d7c379903127ba3dc412793549bcb1b04227844d0bea5d643b4876d1cd23924992922f1c3e37940ca805f065a1c74389870922fa399cbaf868f1c1a0bc4124837922a649024b1c96308f2120438e8e5092c7396423e976488d311a472c847720c111a623984811c75002e3b6800b08d21c7446fc8df20c211c484148df88a611e4bab446980161db4234905320ea121438e9756887310e446f44698d3211bc234400b88de423cbb186c1089a113cbac87690eda4b3c93e92c7013256448158f0120fa3ab4028806703123d64196800b26b2401c019824926a9002ebac832d03fe1db475685f50d821da4376800b0492401c8c2871d2ec1002e0c4907d0016088c803803326a9002e0c4853d05c60f7c09e93a11e6a258c085800aaec7423c996876d259e14548365007a98a401a847c76d2ec61c74841870909f6423abb2c71d21055d8e3b684790e3a3f3abb0c4f10b9e4ed2049c065012545f6360869909e24e6489f84bf0eb645f2bafc29125bd5d760c985750b515d6e1489528aeb31db43b88fa6a2f71a548bd5757a0b211cc83657558e7e18dc98557539ed63e041258deaaea309f46fb574faad64272ba6c59319095d2e83a922f243e3d8c1969036ae9317bc2b24e1584923852ba3c3dd2ced450e2e785c10ac910e68a18438ae8b17d42b250439ee2421c1789042ae87428c3b1921ea4b7151c92d574187b25bcc20b573b8bde5ceab9fc8890c315cf62f891f50c4d5cee2b285c70c555ce622a9000ae6f491430c555b87f2556ab9ac15507e20a22b99c5f303c15cc62f790b4ae5f0e3c3cc8846ae5b584c90281e8ae574cbc90294d6a7430b5c1bf93a0ae53136c30f57278d361192b92c6bd095d5c8e9e1873d27993be61e781ce9dd73bac77c572190ba0e4a394c3890e51507e2fb941ea9930964a645479805a51e28dcc1c32371541e1f89506ae3f0f74b0d53af82564ebaa47c3e1291d58362f794eca8db00dca36545d879e51729eec02d1ee14d36129934c9007018c40151f980da47e2924c3cd27b9304602e92489493070c186960d1c490c861f0956d27ee0c82523ca49182216845234a498b4a167c524571d98461684527562b879258aab8dc7630b115c661f583e917595c5eb8b85a50b422d42b8bca210b3e2872b8ac31b2e2749ec18c571187aa1e32b87c16d2431558e09e87492ac656c2b86d70d13ae164c4ea55b1871a56c2b86c5990b3e27c2b15d62b03a14be609492f8ae17180c2ff8b22ad67037cb595709a1da4f52b83c3ed29ad5c16b0a8a8cae07005c00680ceae03402430e56ff8d52195ab7eca310b4a2e42a6dc049089913a627494daadf744b42c456f9adf22d442c98b52adf3167c2cc8b5eaa0b541422556e9a0b638bcb748e52adef173c2e08568adeb305c2cf8c22ade70ec41d4831aade302f4a1456ef89b60e4ab76c01f0022034a220c3e108810b6629b82d886a707141a956e7aada103282dd6e720b611dc83756ebadce38bcb74c4751c7d5b9e241848f209930662ee85db18315b9633c86eeadc74cd4277516da2da4a5297cc53b25f119be337867306355b86338844eadbf42c4aba56dd955e02ec60e56db958616845074c1f8b422f0a525ca4b1492166c60f4a4b8b42164c52556d9a2161e32a82c04f2a095b5e1f98baca9df0f4ca7756d58eea0c82b69c38d03715b461f093f7063a0c6c101956cad9f17e427556cd879651bab65c3e922615b2605d8a64a527180c3de81e685b30b6494956c78cf24d5a97cc2d925f14cce9998f6a81db003c00680ecad8b1474607550387be540ab61c6df03915b06833907f0906392ab5fc6770891536e33b94daad7b0d8c20456bb9d9a3e6c07c8e889ffb3ff4b5d8e8d01ee37c2b5dc0f901f6368a931c06b2037010404a5009a24e07a27feced31cda03f46da42898c060a240f44ff5817a02e45364fef87da5582712c30924c5381e2ff861a8667381c7f78e25049a))))) (q (q (q (ReplayFast.packedGroup 6 0x2042e985c304b6094462e8c592ed21c5c627867d26824b74b188c4d09e6311c636c549099e30aa627cc5d06c631ac2a3976b189e03d6896878080031c740408041000219f49a0809b044233f407a865f191e32bc1288cad0e2e49fc1488cbb197a31cca5f80351de503d6040871d19f60104000809b19fa1a2469c8c6d04a2348c93f92d31aae52fc465916300c2140c66580f51935323e040871d19f633f43449268800b066c2b980050f55000638e800119f91d5e03381a72d3d000667d85d10b86159402080810d12403c0008d590eae018466a92d7000233ec04086890ba2170c2b2900f1ab21d5c0308cd50082351c1288d31225a1c5c93f8d9525a6323c6cb4757810221bc439911511a6070465f93271a8e0944698871724fe3654a5f8d968003403c3448cfb01023d8c000900f0ba2170c2b2875719a7338c1288ce68eaf1a240208cfb01021d5c669932724ce32a2669c04125ad1d5e96b8cca86631c7c3bd400199f6403c344808100d2334c000806110e222ac66b85470a96356c65887230eae0c9419895cd1a7218fc8794cd780820204bb792d8800333ec8078cd300d20104040976d25ae335c665854700025dbe0c48090800315cc00087aaaedb403c669871d0f01323e807804101020ebc1dc94bf0a061b1446688d9191e069c18e8223043a18fc13b829104861b8463884cf1935323e1da83b906ba323c15c93fa99a71a2467d80810d4e44b4bb6806124fe090c669576d8d1202048fb576b832a4b62bb2c3250ae25302903d1c71699226e46688cb11a644548b183610d1200bc9038191291210d42968605097a178c44d575580b200ac0cb808a9a53174c2e585c30ba21c5c694565b96a21cf459a532780820c340d6922baa9205326c8cd910f161c5c6c4520b81021aba901c8cd297d34a66c092dd1a51461638e8cfca2fb2d5c2938b68a2d31c3c6ab50f380964c9a6cecd4304b6319a6c3c2531a613576127920a9a53133c6414d259aba361c9018d9c8c771afc32b4081810218ec6788c53090233ea652c5d30b8613b4a5584ea91bb45a463084831abd020631d80410102461497188dd20da358a46ec63b01024b8c020918511ba11d467e48dda0da354a040d17d00ca18ec237808111ba333c65287091a4a11c464f85031aed349664d85031aad333e4789144994b41d491548dd810218ec46e86730cfe41d46b148dd8c7652a4040804108de174c2e182210522237264ecc9d09fe359a567c4fb1949020623780990c7602045678ccd8e3a358a567d17d00ce18ec66680691a4a019464e85cb076a0ee487981fb06c60944196835901c22b3a040d17d03120b8c03380692cb611fc8798d29199e0cb41288080a1e718ec23785c30ba241b48489335013643cab2dd17d00ca1c743878ca10a06362a669ccd30a06323aa5acd632457354c2388d72a2fb0104815c46f012934ce24884791ac524066b08d7f08f640aa46ec4f1228a23744808d6108e235c2480c48508e6357a46ecd4b1a9a11e46a8463b88de2374931863a91e3174c2e194b12ebe13c246ec8dd2ece5d946a985cb0846080c2e187890ba60efc33f872f1b1e5bfc695846f266a45149718d7f120223c46c6490185c64d041878cb91a82066448048f185c6174439a922d061a3504043890091bb5d942378495092e23c4a5a825b04a623748978d2291bb108c22987890ba60efc2e585c30406013c96f867f25c6414c8a2933504ee5bfc39782e30d42131429e917d1a4234cc6979337069234c446e8723245552d66a890530d42360c82986830d62451426292df04ee233446c8349296a52c46ba54b5a96a3602478d76508a611bc32d88f11a9a31b638b8d5491e34b8c99a87492cb518eebb2976708de319462e92e3266a18ec32e874918d518eebb38c652eae31b431d976518ba414c101867f2dfe316423793350a7a1a0c97182e32ece3194bb588dd11b223c446686b104a21cfc62d830f18d531b6101976518ba19fcb7f8c5903fe414c3508c690b96108c2e187890ba60efc3978c6d0d064b8c171846f009e5d9c632975518c252d4bb58c6711ba236c3628843114a1c8c6359341266e316c6268251065e0de40cd8c62aed7414c3508c69228a131496f8277296a0d246335765aeca123c237848b24c6318abb4c71718cd31be38f8c6eaecb5d9cbb28c6508de498abb3c2030ce65782bb2c48d1afd064602a819122b15d8e01785acadff1e243c384232dfd089618b8224aec31e1c35383570ec95d6694d94f6aeaf3184baac49118c55d2e32f848f240d596e32d865d1b2a35e4a5a8d68abc31e243c384232cb5520e0238291232951ce3c485d3077e172c2e18d5b1a96108c39753dd8cb63b6a99cc71f0f0925de0278976a35734b47f08d8100ae125c8d552818d164a42906c0290cb651ca8f1c4cf086945f66938d231a4a52d46965159891e4ce28a9cd7f0906318a843d0871aa2121c6b850919a7e11fc69d508f8b1a49e2843c48b09223532841ccfb092233d283ec75f0b1141d683a847b090e352a83acd5f08ea3532836d06d08ea11fc6a8506d9ac2122c6a55059a8fe36522d4c19b0b51414e3c487870406108433f8656a087198c2a384c9086140c66b2947f1abd40ae6c0947f1ae1403e32f865d1ab1401e034901a9ec747dc0304f598cf65cc279cc14927fe) (ReplayFast.packedGroup 6 0x31bc00249678d161aba433c0011abe5d9c6b984231a9a1e243c382030cfa4d04b7f8657196a1a0c63d8d271a7a09449368d708f5f35340008d5f2ece35cc32f8ca501020ebc1dc820310ce32045248d7518de445446687af1af219f49a0946726ea5bfc8718d271a0631823d7cd4d0cbe31bc88a88cd0e6a259c69e94bf1aee1ebc593c25b04a2318493f8d2694931e24b7249679a9a197c6379115119a1e2c6be876f1af61a1c35748678002357cbb38d731a9a020402391c104420b8c33e8d7910ce0c3431b8cb490cf00046af97671ae6011c110867d295635d465288670f5f35e46a685c30ba235c42b2854716b21b7c59546378cbe19a43d791150c6e4a82433c047044247041d783b91a7a545c12d8c6119f61eaa3b4c86918dd00161488c80800300140008cf48dfb140c64f463ba22231ba002c7690e1218ec3b4800500023294229878916721bf427e8967290631e41298867188d259e1de83b5192e31c412882911932470452480d48dfb321c0238291232a13f4650463b8ed218ec040878909fa2c9c59c89671b123284695866518de0af4031886122c61bf434f8d8f23e235fa4b3c63b0102259a59cc2bb0d461bf2593c001143f329425849678d1247623b4c4fb1a0918ee0008d4d0c761da43848d5289631e2425848678082019425780948ed300046a680050b960ed427d84fd1aae326c15f8d2304a2094c69c8c5d0082231cb5294a2885f1bf46ab4005800200146528789085e12c46aa442f800200146a68ca5010210bc5a786df099a2c9c1488c7c885f10bc636463b89f6355a217c6730102080c4b340058002329404087890f0e080c4338a1f0ce600142648d87169d001650f8673085e04540008081040618ecb1887870e9a1da43bb82e31ae235ec69e8549000918ee08a87890f0e170c2e8856d1af2356c2a6896b0c75287e433842f007204540008ca50102170c2e88a1f0cfa15b459c86891952557c6bc4ca98b5a43d48644b399ae63634264854d16b1287e433842f00720004652808125ba287c6b984c916b9287e33286890d66233488a85ad18de3202433c001194a1e244338d75096319e425849678f121e1c4b34867885e0454000845301021e243c382032c62287c33e8b39195215245a8896b10cd32a63c487871afe259e35d86c312ce195a59cc5d30b96170c2e8868924da52446c094ab1905287e21781152c6200042298081143e1ab42578b510a9215346c24a1f885e0454b188001194a114c0408a1f1a8215345a8896b095e32a43c48787040652ac33c863b190d287e08a83af0b8602bc26581e116b229fc2a68123023a363459b8a1f071a2ce2258c2930ddd10be2e185d109624d042b2842e9a833654a558c8c8f570a448e2442f8962012c0008ca508a6020421787ab1a8232046c884b3169e133ca438d749b234d046bc804b01021e243c382030ce6521c6ba84cf1ab6361e4b4863a9a830004a558d411ae9356e5a885471ae135060008ca508a6020496e82910ce612cc5a786df164d1eae21784b10096000465287ab19020a4410e91c519f704d406a47ab885e000425894b31aea133c3d54cd18d8612ba637c03523c510be3d584c9099631bc2174ca98ce61e243c382031b2a32a432b8697197313ec6c94ca992d6151c6c04c6f8ce64b7464486ff09f6322a217c4cb099202046368b51085e31bc64392a3292531bea558d0098db000422984ae989f32945ae4b438a5a4c1ca154b399a8e25a43c48787076a0ee410186730cae1a7434c835b1a62366c1978b428f570004652896901022d3c22987890f0e080c25786730c7512c60008ca508a6020465a88ff169e58c43d58b59196e12c42a3809b197d23fe26484cb197652ac63947ab996e00042298081075e0ee410196310f5619f43399517197e12bcb2d47ab88a61e243c385cb0ba21eac2c48cc10ae625b45a98867ae4a195a3d5ccb50f121e1c27d8cbd0d3e195c4b387578d86542a000c08119f600048c286890eae4d04b188ced22b649b4465916300c232a43d58cc1225a32b48bd917d0b262d8a3d5c4530b9617443a785730b122d9a3abd1850d12000467d871d08a6020480788671ab21ad4465916300c2332c3d5854b19621d5c25a8b568f5735642e885c30aca02041d783b916a212d4020875719624b5c3d58d3890cf46140008cfb067e1a2404088670a8e15246358cbf0eae456c66a88cb22c60182433c5d10b8615940008b628f570c741798b38800333ec38e845301021e1c00084b5189e354c632805910ce19f49a0963119721d3489e81990a920c3c0da87ab1a82363c127912d1a55219e38e8c4f1aa60004632802f19f602046c6854729ee2184433886b22c644243e288ff2eba363c668912d1a5651ec6a0876f1b21313e344800119f602046278c5d04a6348c38787171aae3554a5f88cb22c623fc0308d5b225a332a627cc4f0d121c7467d8453000212d43c38c6d18de335e33e934118f70c3cb18874c98df1c5c67d8689000231bc6ca94c718cd31be67d80010d1231ec6378d8718d531be3c594c718dd31ee67d870f18f6323eb228c6e98f7020463d8d97297e233488a920d0a0632349988ca698f71a24a634c6d98b61c5c6ce8c6d298e351a636c0810ba6170c33e934125ba58c465784f318da31ea627c6890e3a33ec2298001096a)) (q (ReplayFast.packedGroup 6 0xcc628583310001000e1df8001000612ac04094b11b110efe1df842f8a160004478842f26750efe31d8081000219fc21087890ba60efc2e585c3040652c46b28c671a865d9cb7f872f2356362231dc0810a1600048298453199e52c465c8697096d18de27e8ace810318ec285800120a6333c04084ab2ece1a5c62f84fb18d1020631b800125c6142c478933b199e414c0278081075e0ee421784b72d3245543b0875f25a65a846738cc519fa23e467146a1a2aa4b8a31bc0010a1623c499d92e30cfe10843c485d3077e172c2e182030c6d18ee285800120a64b8c33f84210f12174c1df85cb0b86080c03d8ccf11e21af499d84b70c6f10bc3979154896343cc916442f800219fc02785c30ba2527a198c8f1267500166b184fb1b15000e2858ccf00030014285800100f62ce4bb38003097244ba001c00316725d9c00080050a16329407d80fd1942520c643400380060004002850b194a02043c4865b0662348c1298d0310ce232c14e90bf0962133463e92dd290618fc64d92e9085d12c6002850b189d0cc6002800300020204bb19115119a340c198825b1a4231ec8ed8685119e34ba198c0810002000c002929b2ec5000e50f8005000635542658c890002142c65280fb2906328a001c00100f62ce4bb380050a1612e459c9767000200142858ca501022d3c2588d8904a644bc696400180060004bb38c5f26b209dc6a58673000a142c652808109624b746b28c7f0cca1324637886511b60d243848d668007000467880050a163294001863b066212c463343318662259c50f8a491912080c3c387890846364c35086570cfa365432f806b008200142858ca5010243a43d582911a5a087406a873705c604d431b88fe94930cc44b38a1f0cbe00148f39115119a01ac04086af0d1629246964a1f800a142c50f496788461e243c382031aaa355c33c86a10cad0cc6002850b194a0cc42588d548663020434280050cbe1abc466911523ce01ac02084230a16329410184b1075e170c644833109fe328a31dc003000a142c65284b11b11000e001863b19fa33b44b3806b1493080cb7f867d243e1aa488f92650b9617448898d0c8d0f1a1c82149679a0a0014264865b0e6e338a467cd310e1a1e2c69b473784061e1c3c484230d42195c33e868b0e6e0d8c8cf473784061e1c3c484230d42195c33e800501021cdc434915e8e6f020401c8869010210c429e87370a8e32fc9938c708e6f34fc9938cb68c77000c211800501021e243c3820318ca31a462e86a10cae19f4635863b23b6233488a904318c518ee632868b18b20d3603b90e880070014040800318ca3174342834d188e1a1c8f3434d800a142c652948309fe312a198c0a5230e024401381270819000e198806b00820014040863b0c7e000c6a894bf11a244240488189223e15c428b85aa8007020431d867d06621a141a68081000a000c39b85d10b861594264865b0082142c65283b911b244541a491e710be09dc6468cbf043a1eac993934f01a91cde52490428007001426486850cb602046c2800308621a1e88a834c80071064342865b0d8a0204a5f88cd222a1cdc00185ac8c770cc402082210522010411082770cb60014040863b18fa1334a5f88cf069118ee020822104ee1a1432d8005010213241a488d9069b23348ed43318082001436280811aa61994264833104424b7413b863b190d0cc633e8d8d000a354c264850b194a170c2e88d7f0aca151c61b4005866200140008ccd06625d9c67e4331800a0cc48b48331000a0d3434347af80ce52b2343c0010d0e1ebc3878c688f5f128c92e8d04869b0cc4002834d00021a1e3878d66869b0cc400287af18f61c3c6cb834d1a5e1a2c4b3434da43e0d346cc868712cf531c6c1486784a6015c72847af866200143878d4504b6108c6c180810f121e1c10187af0cfa4d0432b8cbd0d06494a3d7cd832eb2365a198c00506622ce459386850f5e259c626911518da1ebc32d80010102080c638825b0d66232c46990bf06c2219c6ac867d2dfe51cc6ae8d2290cf196c040802f18de52dc4338d850cfa34a2433c081005e52dc262825b033a217ca3d915900a6219c6469483194d219e101867d2682219a638cd391a7e351c42f9341195d31b600283310e6a1ab499c4c4d8d0a196c04092a092cf1ebc32d8081254231743d7865b0da6020488a8c6f188e4b7433e8c8e86632ce459386850f5e196c0408c6d119a232c88a90bf18f6259c1988c5d18d631bc3348c4718e23132198cc7b222a1ebc32d808106624ba46918d3118de19a463c8cad18e30a4473343318f5e445463d80810662196c6988c7119030a7494a4c7b8f0e335a638cd59194e31bc038919919190cc688a873506621dbc3c58d2486631cd4356833098db1ebc32d920a967300046784b278f5e000404087551a963584a5f88cd222a217c65993411ad21e2c38f8d6c9493445490149678b961744354921f00ee444c1a6858d223d219eb7f8cac8b234a5c2c847af8e2e34023aac4a324c500166528005096235d2002c7af1a9a00046af97671ae6197c04087551aee0014a5f47558f5e00046af97671ae61d5469e8b271a9a197c04080050c651d560008d5f2ece35cc4338d790102259c693921f064a0d343aa8d7a92cf00046af87af1a9a5d9c6b9865f0102259c002c8cd222a) (q (ReplayFast.packedGroup 6 0x24fe4b58c8f084610844b68795127e1b0c25a84af10ca01ec28589eb2c2a02ecb13496d8a0225124b5cc8f10d2108421389d90f2a14044b78935283e177c4eb89d5127b22d449dd0b32785249e493893d0bbe25bc2108427283e25a44b6896b0bfe4f0c885893a92d30dc41c9493d991e2812493c521191e108421388552166249c49e89b1283e4f0c4fa493d924e216c4498855216614844b784270bbe56e439a91cb127617fc4f893c3135524ee30d8a1f0c39249e42d889312de140464788690846108449a893f127a177c2ff8ca70c3914864b78501191e10844b4893f127a177c2ff852110aa216c85988932b72186c39a85930d9a24ea290c9690a02249c1e5852106d658824b4c38d12de009400e842729ba04d46528ca30e6a4d3c16b81b312d2061a50fca1f2e19329e2858cd093c7180c4ac4969871a109ca6e8ca519461cd49a78ca700f60054a138645044204d4a9f83b10bbe0f849fa840d015e16f485b80d912d218044f14969879622e445f87cd10ba1484b10836b12d2147408049e38842186c30e84370a3a278a653c1352da532961718c8f1491328e4b783cb0bbe56e4488891311262174290962106d625b44b585ff0b26186a4ebc9d72e1a381a290c38d137e100c280894505ae00540e183e1026a58dc18c800121ae14844ce496f88465c3c4df84232e1e0f2c2808645002a1084213896f0bbe2514a0f897513f20dacb10885510b642cc44995b927861cd44db838d026a509cad9822112b254fc3018c9f13dd25be1e58501191e1084213893f283e25bc4fa962110aa42cc9e18a489943142cb674c9f8a3a187264dc5cd0c55323e3cb8c8e992f038c7364c8f8c5e149c646c86913b932263a68784990f256406f899c98fb12f4b784c7b8c16162a63cc3f9268531c63068c6d8be618aa627c3ff289131362de840c90d311bc00a801d012a21a2593d05b0902125c246904e93cf11cc23f8e3090d310844f38b27090211cc434847f0e3a38c259cc48b1c812c9e4f38869164e108c2108497091a1c748274b27884610844f388691c56122c38e8e4093cf279c593842108461c7482d4b2788461084b758e530e3a279e211842113ce38bc71f84711c95279e211842113ce11f4244904c93cf108c210905508ee419a47cc60307e25c0244dc423084e5c6a312c6011091188e27d8fe4885f10bc8dd89dc885f108c210889b0c4633bc2174623884633c423a8471167233f2217c9e71136188c21188f9167210ba311c425084e188c31285d693cf226c2118fc308e63f6244dc89b084610844f345018a0211bc211801d002a10845938b39189a3ea47d78483012a37b2626c501164e2ce4626847308ea3f42626c50108de108c5938b391f7a123c6f7801d002a025259cc42316723ee438c8fc296732ce42398fd9167211cc38c8fc4967310847db87191f552c9e2808423084223e44f3cfa908f23eb247cc48508e23eea434c8690846108447c4967891e582a47cc8f91c5611e471648f9890a11cc71e4869891a21a2478d70928ad233e2fd9614915358544d446cb87b23cd2290cf8d139d140636588a90a0227d4b368a488a03277429088a90a022c9c0e58015004603444788967119e23e24b3cfc50c4a3f62478c0150396008c4ee852101a214045938967119e23c405d89ee92cf00540e5802313ba148406888a9164e23e64f180bb0a4e3a32478c425084e320c75786231d7122a647c8a050d972c9c2f6840f0d9627bc4ee8421116a1f8c85994cb293602bc369852309dd1b2e28086cb116a1f8c85994cb099e526a365cb270bda103a2a2c5b70c391406593889b07ae17b4012801d002a108401185450a0222a445a840f13ce12f414c85fb81764e12280c5450a022c9c44d83d70bda27d44f186010c3a1b2c45a45459672148c4ee450196722774291853d0a022c9c44d85ed039610842fd88f10c02187445a87e32166584c863854b1aa2353c86f450196722c9c2f681bb0b7a17f4478861d116622d43f190b32c26431c4b385450a962124211842120c24134280870b20bd259e21284210bfa2c9c2f685bd11e2187445a90b329361b4c3f194cb015e13cc45480bb13c523c6593889b0842109c524966d13ea259c77b489b91e2226c21086230c4a33b467590de969f0454b094b39964e23c62108faa8a4314844784b27943e2772567c6010c3523c62f888f0949300c44d848a98fc642cc4549612943f142c3ab48f98842109c2f788f912cf159c47fc735022a4dda47cc421084e5d22478c4250842516427686d311df02bc9de949a919f151c2a49376913710847db486988461084249848120952196291950a8f9f123c32f889a868f479c243886886870d1c1a14639919a236447786e10c721cfa3d5c06924611cde0d595d68e5f0f748b846a18cca31ba217c42f1fa23f1423d8fba8d3f1a7c7a085771f811a7e2ba85731e8d10de21b8f130a8e3c6a21bc54b0a923eca217c42f1f8e11fc7dc442f892211e47de4081807610da001c04f00025294a354001800633d434f800125c602043a4842e8d3f020400092e30e924cd2040c001010219fc87985c30ba215a434bd335085f148c99d433180c23322040c71d2671000e000800320a61a7c3528081296232e46b24003885e0cc400186ad0d42000231dc3d70f9e526a1dfc38122a9) (ReplayFast.packedGroup 6 0x1a248a98901259235843569153000234642e985cb0b86174410880dd190531fe6318001092e11fc248912f1a2e317c6af825728fe35943858d670d0a1f5c46687fb0422037463f4c63a25e42424fcc20513f234fc8488d4709165bfc33d8d3893f327e46318205191e11fc248848b1956328c6608cd12dfe40c48364cd18cf619d46aa4cc19af241646ac4cab8916124423f820519565bfc660867b1af21c3c6cb4cc1a2d2421a655c0150f121e1c8368d691ace19ec8b94ca3991e11fc0008685225e41b46b48d1724f6095c65987d7228e4572647cd85191e3276897906c991f00540008d1904ae198410287890f0e19ec93d8657196e1a0c96549f9840a125c241848f1b0a35844fc8d5098c708146318c6b08fe122c62f89f918b93236687871f16be420c0028b5f19a62d5a645c85d18c30d94b104b5f9a1e1c6c67e4a4b9a7e0bc46c24a239ad20bc469d4a21ab223de24fec00113fa344c68e82f3195527f68b382f105ea32ba46ecab517c259b461846378d3a573204bc0011a3e0bbc660405980b2120494440059a1e1c7c31b8097000a00046718cdd049a2d5a02dc2a500b6394231bc9fd19f9025e4fe80971ae635fc24284931a66354c46e8c64812f343c51085cb0ba21dbc31b90871ae2010c23f8097211e357a510c47b092218dc8438d6111bb010c37ec06b012918debab8495092e35c2002cd0f0e1a27f4897800513fa44bc46e80010c6e3dc46af8d7716ae096463088e50df918de4fe912f11ba28845118a4b266218da525c4fb18d203f46454a238002174c2e585c30ba2317c68a825916ad288647286371939239603488e50572492a46ec8dd225e41d4a5a48dda25e2374021927c91bb23746b98c6508fa358a502c68b259100160028d7293fb1de468749f98cf65bfa4e7c517081d26fe1f683c90bc255ac0e8499d86e633324bac5330ac925161db83ad06310a0e1068282924324844a28b610b362d7a4a2c5a10b2e2d92490ca21144a164c511489b9496226a0bfc01102fd226e6108c250b2e2932322cb9f0b4228c2280c37f25fd10be28b8ed0884f0f147684015884e0052211c88f10f9005600a8423191e34045024423885e14044a2842319d626744ba44238e6a24844e785df19462444489889310ba426421185fd0c8a226c4df44238c3a142c21149cf802a273a4bac015139e24842ef8acf117e21741c9837712e927be3a794d093c7426428e972893bb177c66b49d3817639ea4cec9210b4227e24cad2a5116926161e28373081125661e591be8f8709543e14865810a041a00ec3f500390df61be9150884b3e4c7f282a51dbd00561638014884350ec30c4015991e28142138921002a108c28585df128a2654a1780b90fce1f34a2a8974804b0f4cb11401d86fa4c6a00ac4270846142c00e8c8f140a177c49080150bf2278c29185fd13ba1694043861911721f3438b8425084213cc011c0af021100563cc8c8f140a219421380150046034c0128601058a2562012c3dd004a00544b5814d1e01219643285f707ba008ca91495993de25644ca9139133921a604294d88a4314847bf48658846148c646475784b6095c70646ef8f32543a327c7992e3d19162ff89fc88471d5c646401d991e2814211842110d200744328cd10c9e19143778d0d130a274c36f8d7490cb007443485c30842109427589dd0e26219200ec79910d2277438e801d002a521404883af076a4eaa692c47b092a38aa691c7970c5910be2178a049a431794296811f2e453436287851313a5194e329945c9a0b1e2c6e94d018f2a273a67dc4cb09923a4a67ac3eb081533be1f98ceda1ca07aa675c5f71ded335e1e59130999f17844f84ccdae0e42c4a374a198bc20f2450c4cbd8bbe0f2c50c4cb9ae7e591a65ac2d72c6d32b62418e2c99534adc30c4ca790fe22e2652c5df19471e54adc44db89b61022643c5a10c322224b114a4993d649d250fc5e1120527d61258f7093e31864444945c93d7449c30c49e3838617e486f49d987e65caa4ebc5f70ac927561fe816526351b363a486cc93870fac20249b7ac8e4eb42a949b1a72a244c1cd90ba935713cc38b84ec93531b4c27949a3886e3c5a4cbd65905ed25ee63c818292df0f643cc896a92db0b5c1be83f506b125ae1fc93e8927f0e2c9f646539112187a290cdfb04963e52213c521139e109c32948a98e6a5cba329cc8d128a1b0cb9782c710ca1cd44ca89ef01725b0a213c8a90c8a0b8c6468653084e1084a0f874d2e5d24d67ea8f9d05e23dca454c521191e21a445489d91386268c2ef83d9127e24d479a82c7132e2614071894d8a2e240a49fc8690a4222a44e189a307b20e3c322813527ea1e649ed83b125ba0c62496d5e72ea522a645485010a42323c21184210d8612d42578a4900f6142c4e7838f125a1e64b0d89e3127e2562454c521139e1e4c6478a490842108c36184af0a1612d403d8865071e22a4496929d2c3626744f1873112b124b61ee83d9125924fe1c7929d133a1cc606f873091530e3c49f961b115124fe1ed83d912f626a4493c6df26f522a649388a9135225343f380bb01c21f34080492793c60f6479a8959133a321c3984521991e249c17185210f2a2922493c9b7191e191421186530842109c4b5893f124e507c3c987950e9a27d4423873d0d8612d40d684371fa9)))) (q (q (ReplayFast.packedGroup 6 0x81c00d8209040602540d684370a464a141f2892b041a114466e83c088a333cc2ea44378c8e004c32a8203126e269490a820d0e9a277c22884371ee50f9694283e49233004c00d8091017a08141018d5901fa022404289191236148c36195389ab308141018de91bce1c4cba84d578826439a6a9d753299a02426a8c2050026006c104820306c6579c04894cd0026006c10182052bce025405780211aa2004c00d8203040a579c04a80210492095c7c584ad1f0e03e40778eca9aa33da41288f75095a3dc4077926092b702bc10280130036080c01093332ea6025425680ef2d7524964ad80b912490cee166833a9a9f0dc42024d4d8d3648e26a5c0bd01762a326a4c9e71c55034600b800d01a1351ea4c81e89a8b1b348a295b09a870b5c9e549f18c0617842d289f09a830b5c1bf831c9a7f17ac05d962a9a7b4e343a64d3b8bca205a69cc3ed2ad23e3a284c6050a2a11542844d37aaaa1f82699d2ab0a2e56aa698c51f0c3d34be0ab859b051134b625e85110f9a21fc3dc810109a6141403d842908a612d2695d43b020d34a62cd861a9a2f0f742f993651a2e1032693d0b72c0a239268fc5ff195d347629d81710b19346e00f8019191934662cd8c849a2f210466294f485d30ba4b3e4d1581724044a224d1387964eec20547b58f6a4f0a686c5930a5a186492285529a030e340d94cfd8fc642ccb2b4cf18ad2522c2b241f98c1a07e2675d0af2135335e1f68cd5aa7607a2669c7e32166584c86c878c936f179c09189b68d03055c3404cd186964fea665c02d0496015c8609240999347fc9a59352998f023c0468026998b02940228014998342dc1d481de847719241c082d70c9618fc11d4cbfa5be5b1c2774cbbaa3250ba65bc0370d664894466811f25a132ce03891368e571cac2ad874c99633f3476f80fb1bf132be2ed861a995714b42ff857c847f182c11f4ca3a1d64dfa64ec6032012186264cc6a305760d0c1204015802a42e2397c0150e5d325600a955a991f0054b734c8d802a5b42190c015064131ce00a950298df00549fb49bb802a26ea635c0152d71317e00a956c98bb00549df416f802a05ba131c01504c5316e00a968496bf00549e34a4b802a58d2053c015014d288e00a8f5c93fb005495843bb802a0eea4fcc01521a9240600a958e91cb00548b848bd802a539211dc01504751bee00a86fa90c70054a904787802a516a374c01522451a9e00a86e88cef00548924659802a460232bc0150cad009e00a80268ba71224ac145d18d16015c3308255005a174492085d301160da498093488ba719848d045d18d16198412a924e852f0a5c8ca44b1a26a1924261445ba282003498943b9813612c21abc38122a10c6602592e6848f010411140dd90c64d1a040c5e52e450146021844a800b005402880dd01022404646820516be1ab40028d0f0f121e1c18c87810d4e44b4ba1865706ae19dc344870d048e33246a28d4300c247b4a5f4319802a08143c487870cf65bfc8b9831906af000469d82571a2d0c6600082471a26351412c8c5b11ca140c64c42478002095c12d8d1b18aa23942818c94812f4acc1ae8ce080a33234897805080bb00b402a808a80a3005406e8081120232341028b5f000a00043c485d30f0e172c2e185d1012e34543448319077227e43538657117a19644fe91b1009a232c8b180612912116c6638c5500a201741238357021e069c64a8f5d225527e62e885d30002172c2e18d150632162461943b9991a037404b85d10ba600042e585c31a2a0c640028b5f0102240435683af077227e43a7858917ba5c4c3c049f9991a025c0008005010224041028789075e0ee468f86a7117a0c6c5f04319800215c42b985751a3e5d846634097800a02044808001075e0ee44fc927b06322f8400a8005191a24043c38789040a02044fc867b0cae49ec2e885cb0d4e162406e8097144615cc6194a239a760bbc6594097812e35224fcc00516be198464680dd010224044fc8a2313fa1a248d8804d1196234c8b1836100c2339c178947919aa31ac039921a93f300041dc83af000a0c6c4808be086632174aba40dd810224045af800500020ebc1dc8d191a7e198412b89f91ac246c446687fb22ba32dc93d831b14962cd2040c901191a2d7c0028d0f01ba354489780011a3200ec69f82570cc21e1c6b092f523620b8c52588cd222a020429e874d0cea36042d6871f1ae103764808c8d16be001468789f918c6198406e8d391a96095c34491b1119a232c46987fb22c60d848ae806128f232c4665863518b9037633080dd1a761a24198825918b61abc34488cd119644548b1885f00c232bc31a8cc886631a24330833f236249b462d88cd119632bc63f91630661037633082572206037462f833f1ad231bc01d86610f0e44543fd8081042614f4171874d0cea35942d6871f1abd317e330878718be31ac97a91b105c6233488a87fb01024c848b0853d0e9a19d436f8c6681bb03746784c6f919a52043b38d6a81bb095c97891030cc21a2497a91b105c62334465911522c60204030853d18e603746374c7398fe3312637c787197e31cc3a68c6f0cea32ea63fc10f034e00fc92c4c63800233724fcd12f191924066468b5f193a343c0028b5f191a318c4fc80010cba31fc68c8257225e2402641c685228e1f5a480c6ad1ac2) (q (ReplayFast.packedGroup 6 0x113c226802709be14dc2eb87a3212e3f0480687bf0116219e7b18fd688f7124c7eb427b80ca4b1a0dfc47b1d3201240df8df900ca40ac0328049049a1a2c33086b311964c3c7d98fc0837f11ec74c80a5037e3f84126866101b2341c01684951a06219c46688cb053a1fec85f81fd042609ec13c934d09f63f047d5c071233111ee23d80fd1bf111ee0218fb9118e3f5c1268fc109f63f9423d850b1f563e940d5870d0b1e1a7c7f6862f0c2a2d927d5c24d0d161bcc4798faa9f73010c0328fb3893e02527d5cf1d034e3d1a7d0c48d1fad334637f8fe098ff4bc47eb40638d2a018c63f880510de4904bb2917a92cf096c6fc46a99f4a095c7be94a91fc211bc93f8fe5048612a4baf92df297e3f3474c8277119a133446c896684873f5c2378fb504863f0434486871f2649fc7f286a91f4a095c7be94a91fc252fc46688cb222a458c42f80611e3a1ebc7a346a9a4fe3f9434486a9007e3c7442f886122c601842818f471dbe0ae466846a9a5a64b5c0c481ad1e8e4b642a48f1c8d0f1a2412682511efa3e9402094a901364b5c7f08fe91e8e151c03092d910de063c88a8f1d0d420c3474c829125a9090e23784a31f9a090c7c9868b049a09447be8fa52952026c7f086871fd1090e93f86a91fca090c27fc4ff1dbd3e6e344949324da232c78e91631ef71ebc0308f469ec706640c98f1d198a3d1a16fc75d05be0d727aec5c90b8e44649dc821a9e9f17a425e85ba9e931dfc00587849e6b14948d14f1b805e12349194ef7802200340c14ef38082494268cd45d111234624d1d4272676268a76cc735120e56e2767c749108e351275cc3c910a6215485787e32136063c0e74339878a0ce267cc05f19f1292e1c08a4a9d2b0fbcab94d878a2e361a6afc5f51abd32ae2c98caa933b0f144ce4e93800251aa18cc001063125ae1ec896a93cf12044f3419184b606424b3c65b0691121e24389668faf1a143eb4d1d8c0644e268dc001262d189e2f7862687cb0e1c1f247af807e1eba4bac60f1a3923ae0088d1a86fb0fd41be46738bde25d21ddc3b30775091e33982468dcf1b9c4754c55800231523e9c3d30fa50ce61b283389ccf0f3c8694cf984a233e2729d4692305292e1fd8a4a9ca35afca824c8f87c2323a1cac3952ca138f630295809c5f0f547674e2b80024c42712c0bd287124061c089009c3f414c9724e1380024c52706c0011c49381e1c69698877b0e1cb3443bb877a0eea6f4c1372a7d374e1f695749b3b214c4c24d9b878e568a6ccc0af1afd136e26d861a9b2f55544594d9587da5924a984d9386ca0b34b464d918fc622d44e74d8f8a2e0fa450cc6011da103e61e483ed0c06286420580f92ac136361e4974e9b17145cb144d8781c6287a497c92f017225f26c2c3cf0531360e2088ecc88a303842284d7f9ac2037c8724d7d9c2609347204d7b870e593a4c5c593051126266a887791259261e1eb85df2e9e0bd48cb49818f2a0f5c20588550fc6532c42d88932166177c8cb87352e9e04544c585ff2e9a09a476889891302571c2b5843b130d09a62cc8c84845f08a4117826885371c5c14d42098412080c9134c9b8b8a326a6bcc3e91f4254aa62cc24d18b135de2ef89ce9aeb0fa42ef87951ac610226b9c79729c535c66b1840a9adb177c6b149ad935a0e6cb394d6b8c0643e2313c60b0c4d35a605c81cc995f16846574d6787c25cca6b2c5df232d358e42d8893139d35863018f8e9abf148c9e84d5d890e43da6adc52d136d356622685669aa71e5c6384cf399e61e4c31789710026006c8dd80950e3a08141018d5099e71e5c6794d519c3e37a47c5824b1ee933ce4b8862f19cf08141018f7f1f2a093438e8fde99bb1c743c249a59efe3e9c17789a493fb0f4420249f58dda13c24efc2cd280d26b69e190d1130926961789376932317bc313495f8c0e055c66b4359837a18241ac495b810e570a49bc69f1f763f5c2bc8f42922f3d3c7a4900087cb05b490e4359897a4caa103c0e301c22522069c0130042033c96080d281df0bbc8ae819b229901f64c8897100fa0f9410280130412080c010820f019e034c0e185f901de0fd41ee928d06b2439c3d795e719cd03be009802101a6081400d820904060b241fd91a7040e3dacaf388c9012a53340b6852301de3de2103c0130042033c102801b0406083410395e70492095c04a86c31f15081e1028013040e006c101802119ce4ccc635871d0e363e6c3178fa71f3a18544d6420f840a080c7428e8704923a2203ec3e5040a004c10189371d0a3a1c03e824d04963a446d192cf0e3a1c2474a407d870208141f289371d0e080c742801300360c944af820f070e024448b8da3010e01f44b282350d863a4249bc9710036080c49b89a512b6379a4d2c203040a3da41298f750e261c6c3bb8f771efe1e2c7bd493780260084067893707c208344d9495b870e232249bc0130042033c1c280d30bf2070c3268647040a006c32a8209040610344b882c907f627f466e8ce30496314c0d688c892570fb4ad0491b81c63b321f2c3e512e12466764827d1db111467f7839287cb35444c883e508a20e1c48c4451840a004c00d82090406354a1f2c99112b602e405e80af040a080c48c837f07060b241fd83e51ab203f4228871d0e2e387c7ed827d1ee911461028203086f27d47c343e58026) (ReplayFast.packedGroup 6 0x22e7c9920f1f723b7a016c02b00ba3f747eb8481011600b4338804d1a12342ca4a86951e8e05247e6932d094e1ffc26e8e99089e3f842b08667042209f4a3887f91996062485f832501ee4d4c76f829d03e257d20a4c02d02923f5a045c02d005601747ee8fd70ce20134989844d1f82129c7e6808b1f26092c0a4d4951e8e13f476f806d08f5022e02e8fdd241e3fbc26f405d805601fc237808b1f2608d47e08689029240147f48fd700ba3df412c94c9118a06740c988cb1f4a3d1c8b18073069652348a5405d8056052403f8fd701163e4c11a8fc10d1211bc33f805d21e64cec0398fa50a7a5dac7a3414981163e4c11a8fc102923f3427e8edf00de01720a4c07f08de00ac27284e31fae3a647f081491efa0964a388189032615747a3414989c2139403f843d0876022c7c9807b0056013402e90f3003201cc0db890b0291022e03f81bf087a1054015808b21e63df2045c08b06c2234c129868b00fe11bc95441bf81160d84469825300fe11bc015900525023fa2045c05704a601fc237807b005613d47be8661005a022c0c481bf09363f5c7e081931e8e043c2ae90051fd223144658803217e01b4b0392948abb043c026843b09ca1384485914e837f3f340df8cb089eb10541bd802a882b094c03f846f00563e942e88f7d040613d420a8e99052246b4a128fe90cba33e47a38cc50aba139499d939301a9157603d8cb089eb1a2c03f846f00561efc1b090bf11a647f49488f471fd2043c8029425215a25da20ac02908de0afea3d8fd680bb00ac0268d0900ba096c12c8fa51c263df202ec05d21d23f9202ec2351f821a2403f846f005601346848fd7057e3e947098f7d082a3d1c0c9806122d6017220ac2050056013408793ef0696338451185031dbd0afe015819d29923df433f92dd29663a647f0802927b908d603f849b1f9a03ec76f82b908cd01fe03f83630d5a00ac93d878080ff00ac7d2807f06f63df203fcfa5046a3e4c27a8df9082a0afc015804d1fae1bf47a3911327de01fc039834b0c7e452c227860f0aba41f220ac18929920e1c90f8fc0846b13d46fc802d057e00ac93d8fe90cba015c11a81891fae125c8ef9348846b13d46fc8057005a0afc015927b1fd219743568fd7092e4d2411a88cd064a1dec3fd8415254e084a37ec4970326287227ac02b035a026215fc02b057e3e941bd8f7d04b209346fc87ab1f250dee33f90f2857f00ac026825b04ae09446fc8f7d1f263bcc33f9335027a088a15dc689069a3f0203ccc99201100ae03c8fdd1e3a34247eb82bf1bf2125c0158fc105763e941a6837b1efa013c99b8e931fd23e4c32e825324850dee03c8fdd00563f041a68fd7057e37e424b8f1d0cc209641bd92431f250dee03c8fdd057e37e412c802b1f820aec7d28f1d1fae066424b911303622874233849b057232c21a6c68b0d0a3e4c1a68fe4857700ac7e080791fba3f5c15f8df9092e3c7412d837b1efa174447980ef1f261a141928fe5057644721bdc0791fba3f5c15f8df904b600ac7e084971e3a34247498f93253213d2015cf1d1fae0afc6fc80791fba125c0158fa504b64a64baa402b80f23f743448f1d1fae0afc6fc8199092e00ac684837b1efa013c99b8fe90cba152c76d92db04a63d1c7c980731c250dee0cc94c8857f3f5c15f8f7d0c723f0403c8fdd0d120dec3308f1d0dfa3e948fb80791fba1a24021806125ae3d1a37ec25711e518e6021849f0df913368978f9286f7010c03c8fdd08de11fc37e8fc0857f3f5c03c8fdd057e11fc2488fc10eaa3f3215fcfd7057e3f043aa849f18210afea548fe10cfe4b7474c84cd0086088c171822104ee01e47ee865b1e3a1a244b28fcd057e3e9404d8fe90a9618e492a42bf8d12196c683819b0d5e233446588d111b242fc42186e1069213f43648fe51dbe0afc7c9825123fe0dec19383cb19913046a5480430cfe088c96e9335228a17d427887492ded259603c8fdd0d1219fc96e8e9900863c742549591200e025476f8f9300ce07fc6088f46899b1314266914509523f3203cc9651dbe01e47ea8df8a01b3b7c7ead4c51fa901e64b2807909bf1c7476f8fcd09fa137a03cc9651dbe01e47a380751fa93ee67dc87072013140c7f240799e3a3f5c0cc896500f6054c0d8807b1fae3d8c7be8fef1f2601e4125849d143a1c742498fcc9fdf3b7c03b8fd58e3a3f0e7e08fb989fa3f327b1cedf2eb603dc74c496592ca01940378df91f261e8c681cf631ef925964b28f7d1a063d8c6fc4fb381fa3f327b1d75b1d3203f44054d03809e12acac8496592ca483c7c94cd18eee3e924b2c47b10171c747e647a384f637e4125802d00da01c47a38fc1292a3f5a273c7131fc1137e87e8fc088f706fc7ee827b1bf2092c23d84df093a3f04273857122f621d4405935301fa0a748cc8e9889cf06fc7ee827b1bf2092c01684df093a3f047eb94951e8e11ec2738f1d021e015c6848d0b0f461efc07e808b1d3206247b191eb234a060c1fe90e68f4706fc7ee827b1bf2092c01684df093a3f047eb94951e8e11ec80691f9014a062427d8e991fca51c466844e7837e3f7413d8df9049600b47eb94951e8e015c08a923f03321f043df935d0ff615c4a3691f91fd21ddc0dc44df837e3f7413d8df9049611ec01680570ce23424685896501fa3a6402480a509ce))) (q (ReplayFast.packedGroup 6 0xc8c3268866813700547ee80291f6a233488a86a123ce3f8438b8fcc80ff00a47da802b1bf200547ee833f1fad01b60158df9002a3f740148fb51a0e3e9403f806d1f820cfc3e7949280ff005494c8fdc80db01b47e68fa500523ed40158df9005e00547ee865f01f6064476f8f4711423f9434286b5068e233474c91151fae4d1ca3d8f1d1f260814662406d80523ed40158df9005e00547ee8063119a4454a5b84c50a521e5c3c1406380523ed400a8fdd0cbe46c435a8fc1002a3f7434584cc80ab015c02a8f9322263d1a02dc01505763f72015c02b00b63f047eb80151fba00a47cd8fb480573f5c0158f93002a3f740318f7d04ae3e943d58f1d00b63f0434480291f6a217c430916300c23d1c0d587de80c700ac8038f9280b71334015c02b1efa00547ee805b00523ed49318fc10d0e3f5a02dc05b1fc200ac02ed4a91ef9016e0158f7d00b6498c7e0405b80523ed400a8fdd0d16197c35988cd222a1a8474c88cb217e4d4c9879606805700547ee824d00b62334015405b802a3f7412680291f6a00ec3fd81fd222a52dc02d86df1fc1016e00a8fdd049a1a2c0148fb50cbe1c0c38b8fe51f9a4af402d8e99257e3b7a015c02929723ed200ac0151bf201fc78e802b035a026400a8df900fe3c7401f802b035a231c76f84ad094a3f0a015c07f1e3a01b47be805d002a37e40158f9300523ed47d282491fae026c2528fc10de6018c7a3409b80da3df40158f931f4a092403f8f1d00ba00546fc863516823d1a03fc02b1f2601b47be805d00523ed403f8fa5049231fa03fc7790eee3fb47f4878b09cd01b67eb80151bf24b347e0804100ba00ac7c980291f6a01b4994809b1e3a3fa4334886122c645ec96b869e80db01b400a8df9259a3f0402e802b1f2600a47da8fa500fe15c42c7917b10e2442404e87af1e3902762a485a880ff3e9400a8df9095a3f349668fc100ba00a47da807f1e3a00e40cd809d1fd2496c30a8fed09f61c147f2409d9f4a066c7e680291f6a152401c80151bf20174bad94a919f610cc30a87731fd901fe7d2802b1f2600546fc92cd1f821a549ac824707be01740148fb51a164d047f485472ed63d1ca60935b24e20d4a036c02b1f2600546fc92cd1f821a5412382e300ba00a47da806d00ce3d1c34f858f00c221bc3ea92291e3a4ca47d2835f065a2ff2036c015203637e202ec0151bf200a47da846f1fae11cc4828fc0802b00a47da8fa10e123f943898fe10d8a00a47da866500563e4c3478fd7002a3e9402b802f03fe1064683805d26523df4125806d1fd2151ca7b8f1b23e621844358193217e23043d9823324821c9410982a32cfe20ec19d406d802a334202ec02b1f263f5c0148fb50e263f843328f1d00ae03741258d02802b00ac7c980291f6a00bc02e801510120d8415f405d80523ed4244880a802b00ac7c980291f6a00bc00a806d10d5005602e8f7d00523ed401780151f8201fc7a380751fae4504a7b8fcd1fd202743328fe11d5a0c5c78e90cb2eb6132c74c409d80523ed421a81c10992132c78e8fe1044a3a6203fc05d1efa00ac7c9824f00523ed4985868f1fca1bfc7f086a12eb63a6200ac02b1f2600a47da802f002a21d4036c7c5057d00560158f93049e47fc19393530abe01747be917b09ce181402b80291f6a00bc0ff8d070cca1c4421a852d0bc612f400a884d0f821edca3d857e802b12f43028f47040600a47da84191a0e14b421685e3109a1edc2bf81c11e3a02ac02587a1013a039400a8ede80bb00ac7c9824f00ae00a47da802f1a0e19b402e87c31e3a01b43e087bf222a1fec85f91632642530c8b08213263e178c17282ed00fe3f3408684a11f824d4c8ff917b04ce0cac2968605097a474a086c27700523ed499084c52986458c85f802b1f2619b40ff84191a0e3b7c04587011fc21a8413c86d91d3208548a08fc10d2a4d4c8bd88c1054214b44278726815714c408694ce81173e4c7f28425263101fe0148fb52642131407e85d31d323f84022829701f63b7a036c02b1f2600a47da805d005e0afa02ec0291f423ed2015c71d0056483c76f806900ba48847e0405d8a0600b693f8fe48057483c658402980563f740148df904f64032015c07f005a3f0402e8f7d005621cc469866108de1a24357402b805237e403f8fd708de00b47e086891ef600aa02ec02b00ba4d047f4405d80fe11bc0168fc10d123f5c02e8f4700c221cc469925480bb00a46fc807f09523f340168fc11a12019c02e8f931c3e1a8c311405d805237e403f802b021e069c02e8fe90cba019c237802d1f82200c128837b1f4901762b18800805b00a46fc94c5093e01fc7ee402980ba3f740458f4700523f0403a90fc805300ac02e8fdd005a3df49948fa51a1201340458f471a363e4c127810f1fae06741018d0b0902052476f806d198a005474c80ab00524bbc9ae87bf0ae242fc8ff8325030e07c42b09335094e3eca0a4c05d1f723f72045c02b00ba3f747eb802d1efa4ca47d28d0901163f0447d8f93063201bc7b1408b805601747ee802d1efa4ca403d8153036e3f5c7d2819d0ce2013424e90fd264a4c4c93d844f00323e4c7f4853d049e161417191ad215a051a016c05d1fba00b47e0849d264a3e4c04587a3227d022e76f805d1fba03ec405402d80ba3f74016824b011500b602e8fdd005a) (q (ReplayFast.packedGroup 6 0x1074304913303d5132630381bd083e10742cb8d3b099107a60de841f083a16ec3fb81e88993226425044ad8982083a253c5ed0bd224e2252c7352c65128e9c8884c8943107c20d81570af9127e285862e893b183c9d3449b810a0dd40d2447b87b245da21ac5550b621562219d10b194910c630f943b28a910b66218ac92cda2fc2212c8891b0910561f793e28827107420f8816882310ec2fa8137283e06fc94185370a6a082406182ed0d7a12e21b0c5f526ee431c08a89112bba4a0a1a9c6c30a4612e2040c5a12786020448885b5112632ba1a6c4bd03d61fbc3f9887b0f9a1ee4269810108ee14121a3c60d02de07da00dc79500350cfe1f58ed0867702f413395871c5d0cae2f58902864f00c45ef4325804e051c0a680c12ced0c861f181de86130c241908a0b02462942190c11b023e2aca18cc36706ea28fa184ca99147204745ed421385ea084a180c723255d084e8bc82128027004c66242ed8026331a11dc01304750b960098d26857f004c68b42bb80261cba15bc01319290a8e00995e08543004c647429780260c82149c01318bd0a3e0098c5c82df004c0b742638026098a145c01318b509f60098b5e84f7004c52540a78026029a13cc013144509d600989f8848f004c480424580262392121c013117908d600986fa844b004c431421f80261e1a107c0130dd1082600986a6840f004c33b42058026195a013c013004d080e02f9200809f013c99b41fd897a38f20e0c13d037f357c2e7821a832307640ed83a9029316f40fb41258a4e18ba086cff7021a40e41258e5a821b09641268e1a81cb0f146ca40dd841a371a069d26b03b102ae46f90231ffe092c714409d849240f204dd049204609347ff407f9312148203ec60b1ae5016e38682c080ab1e5465e4021810a36e200dc6031a71004e00d879900360b1c16286510c9a191c10280130caa008404d95fb12e201f402a80cf00fe016c49795151251016e63a805b0822083a03fc07d040a251c4a4892300fe253a02ac01b013619543238651058a1934afd897107ba081c10282031d963b2402a82491b05026e00d83f9038a0814009897101360f74b8f90e70b96318c67181f704964b5c629409b80360b1416383f900260084067807d038a016c494892f0452026c20983d9040a3e041b389b28137081487389990452338a03fc0b904523a1a036c5df273e4f0a029c2cd0f8d006e4e5807f0bbe01b410183cb0f2a3dfc00d82c300a6250404d895d07d6465c4c3974f0e6a26cc08a8208813701b403f879519ce145c7e740538f2a343c09283cb0bbe0f8c87383e71ae1006e03f87950796177c036807d0592026c6c782031efe0814009801b12c225f41068521133e014c048409b80fa1e5410280130036080c0108941019e3a6c07c8925125e02e44a3852107d226041ff94490121022e2ef8d63072501fe6798a0080db33cc0368a0080f342bc6b0406d8e3e1c6c10282030a2e54e44b8406388aa37ba02ec5ef0c1a583438f862880b731dc6ab820e80ab324464990e680a70f8409a80d327e900ee30685251a4500be2ef87951a2500b696f804b0ad500ae90f96fa80531e5c9c34015802a3f740148fb50056122c7eb402b805a00bc0148015096a00aa017c0151fba0d340148fb500b600547ee865f249e3f5c00a8fdd00b600a47da802d1bf200bc2c88fe900763b7c038805300ba3a649778189033a064c0cc8fa51e8e3c7402a83112226043c7c9929524820a7419280f101e6452c00781f10b060534a2f91bc80bb00b46fc80151fba4cc48cc8c811f25014e0148fb500b6005490b8fdc80773f5c00a8fdd00b600a47da802d1bf200bc2c88fe90cbe00ecba5853d234200b46fc805b002a3f740148fb500a6479478e80f722b23a640c4819d032601147d291fb1e8d00ee02d80151fba00a491b8fb4807331340fb402d80b600a47da80151fba197c0318fe100ba3f34264802d0d663574a3e88cd007200ec74c91151e3a3df41488431284a3fa42a38fd6805b00547ee868b0d0a00b47c9406380c61c0c7f2406380523ed4a548f7d00b600547ee868500ba3f34a3e8e99257e13fa02ec05b005600547ee80291f6a128c7eb8f9b1f81016e02d8fe100ba018c6fc405d80ba3e4c00a8fdd1a12342c12d82591f4a01b47be4063805600547ee80290485017600a8fdd04a6093402e8df880b700ac01480151fba016c7c9825300c5016e0158029002a3f7402d8f7d04b2018e1218df880b700ac03180291f6a00547ee865f1a12016c8748fe50d0a384c02387691d31018e00a8fdd1f4a1aa44b3405b802a3f746848d0b002e0034037806900ee3b7c6fc8fc104b63e94147805b051601e202dc28f043a0884180863f0c820adc1208275068500ae0148fb5002a3f7432f8d091a1600ac6fc802f00c6096c12982591f4a3e4c7be805b00da3f8435788cd222a52dc35084c51d32011c14882151c2501b633c8293290e087c007800d06120c0412282b70c9209d41a18ce080c7018c03f8fc100da00a47da802b1bf200bc00a8fdd119a234c88a8361296e131404d8e9901163f342d680fb1fc23b7c4508fe50d0a00a47da80151fba197c02a9483052e45647be8045196e3c72045c02b1bf201fc7e080151fba00a47da809b1d32234c1b0806d00aa456404e88cb217e1c3c897808a813b) (ReplayFast.packedGroup 6 0x266c4de8279281d0e7e0f68a03083e10741c586cb2e3e266c4ab81bd0c061ae46b042b793ee07b450185df0832107c2a7888b111e42bc4868ca5139a0f74162899b1ac2255ca7891b9115e0ada15dc6030bbe132a0ebc94305760e7c0eb83a3099217fc2f18419083a13644e2851d0b0a185c79e88b512fe21ec1f1940b09a513662ff841f083a13ea211c419083a1364b4343a38746132220dc51109a50e8e0eb8f0129e6178c1d185e30846145c20d44a3871e1bba20dc5ff083e107420d85fb12a5106e94685bd083610740a483f90a8e42da211c5ff1e0202bc20c841f0836107428e84d310f221f443d88971092223c45a8cab037a153c30b81530e6a1cf43c981490e52252a1d1c5ff015e106420f841b083a278428e84d310f2225c424857d037a054c1d141d7822a04dc09a85910afe02bc0eb89f7084617fc20184a2884707b44f989e90a22108a2c8c1ed140604dc09a8591022a178c20f841d0bfe188c27d89c68c4717fc20c841f0aa2223445a85850a3a185a2c8c1ed13d227144f08591134d15fe4f68135026e04542f181ed0832107c2bf89f3135e154439e888f121a4f5c163898c8aff44142de85e3083e10742ff851d0afe255c2fdc1bd195115fe1fc81f702a606a42bf971f0e3e35ba2f1c1ed0bbe17a44f445d3883222ec4f645b18a9e24249eb45918f2a16422c2c79513990e7e15d84c90bfe0e7c2d8858489971e5426545b1837a107420f85df102e22d4a7984e70c32142c28f8411138116161cf94f3099217fc2ae858512a1157609b81dd2d1616c21cfc9f7099217fc2fc90ad258a0e7c251c5df0aba33dc251455d8832107c4d0928d022a154428b9736873f177c20f841d0f2a139c2ae92b9117e25e41cf83308ba3567c45945cb87da366a2d8d2150756030c9d78263004e0ea485e81f28b530ffc13c81f28b2317942ae44a38832107c20e85e50e7a128a15dc2bb123d132e20f841d037a4ae2209c3dd27c10aee15d89428733177c1e584ca857713242ff839908260aec4e68585883e10742ef84fb8f2a33dc95c44cb883e107426d839f25710e8e0a489548577054c0ab841b12ae0fe40f989f7057601c47dd43998992104c2c2859112861e4c26589572e3e0d8c20d841f0bfe15f444c882f13ee177c2fb939309f64a344da839907460b1c08a82f712e608344c945918992106c20f85ff0afa1edc45b84e713991616264841b083e17fc2be87b7116e177c30d44e78bbe1e5430d44cb8bfe06f42ef84fa899307b450144a784ce1052172c3dd07f20b92250c16f298105261fc81492519104e264894303da10742f28a0312ae17fc20987930f2a27341ee896b058e25cc4da89932d52083408f873d19b62d0a209c1ed140617fc2f2841f083615742098d1f136a1d3c45988970afa054c0ac89bd07fa0e0498d4413883e106cb58910f1a3d07b625389fb0b0a104c2d48591099612848dd841b083a276c4a184e707ba03840f6944b137a055c9b0891e8847106420f841d0845161625091bb0b961612209c4a713f616c430385d10ba6104c0ab891e8827132c2d885d10c0e174c0ad89bd07ea054c25085e7037616a41c193610756104c1ae45d38942179c0dd84fa8ba312848dd85cb8b2a276a2d8d1bb13b612842ca89570b22132c250841b083a53d42a388408b5b14948c745a98f36132a2c8c50b231e132a209c74f0825151e0a980d92895128625084cb89962732250c4a113ee250c8c7850b037617bc20f841b083a1e6c9c694ed0bfa255c2f6884b0f7203842824413883e106c20944a18b0a27dc3cd94f30be6072c8dd862b0c5e139c48f89db0bfa142c2ce84a1113a21dc2a34585894e27ea2bfc5e909f513863cb94ec8847178c26984230aa1129e253860b09961384253860b283217a426591bb138217cc498851b0afd13866b989c4894f182c253879b18d9129e20c91bb09c2131425385850f363f647db93df08da112c7ef8043092e37ea2c2c4a709c246ec49988f1058e260a253c60b0f2631b424f84e1098a129c4a1857f8832107446744e18c1613843c9862b0be227b20aec33502b913863cd84e08af7584c2f6929e89c3182c8dd84191fb23edc31593df0c5e138422487a513c219ec78f854b1fd513ee20f841b09f5132e2bf879709961336292862e899713348dd89d113ca132c2f789e10b2a15ea265d1bb099a27443cb94ed0996254a2bfc60b099a35cc4f644cb87da1454265457b8832106c7dd8fad0ac7119489b863f001a11322aac44d0ce5133626687970c5e142c4ab83ed0995133630684cd0a1b17bca0c44cd8a1a15543cb84cc8aab14343cb8c710aa9157e2258449001a4bea2aec419083e4f0c39e91648ab347342c5875f064513368dd8c710c5e24cc28584cc89970384265450da376276c4ab850d0aab15544a1450d93ee46ec4ed85f30a1a165401489fa8a1b06f44fb85e32376276c20c841f083a1824286884910f2222c269854f0aa202bc39e81151ace26d2209c413267d155628d84cc8a8f106420d8087093114c61e48373247a4cba27fc6d30e4113f616b918a86c310ec1b087352a26450c36988ef223113ee20988990af91366487887f09b113d639a878f0da6544a273c957057e250a01dc5f10075138e30685f30c59137e2bd88971115133620c841d2a1217ac2fd44cb8836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ea35ec0b917291ae608d811d17cd1ad62f2873d2cf91ace1338e2e8d5f021cb4146a981c61a9e05d85110d474284a6546678a8a199c61383dd058a03cc59180e10f3a4e6c0c08ec102aa302a066c6ed019a028a350c0af06411a7e25786a523a91a5699e87a52275199e33385448d0f0f840224667857e309a2f1c5ed265d15166228a5f0cce178c2a285170d0d1a267c68bc68d0f1e542ef868906aa1a1c4e78c3b116a22fc859885d194a42641c9873518160dcc33c8bee8d131a1c1618ba28d0f1e541e585df178e180419f465187d62f1a2a2c651184d135e36f80bd121e244443f88930a8a135a33cc2d307c20b5c1c093c102ea23ac149867784f2590a336c8b5117e592cb904669911235da333c6510cce0b0c31185df184e2f1c6b18f8c8ccf188c563865fa8822e8a32bc517143d194662282c50ca11956a959615172919462f18a5f058e25bc3cc864d07ba4e6cb548bc717462fbc5b38c0b010a08341148de727f63da2326cbc7158e361c5d144ff8de213fa323cdc52745178e2f18647184a29740188bed06e60f2c59083ed23ad19261b694ea8c8f191c2ef85e30c46258c59146478bc6309a27ac4f50f1918a63ca86259ada3e3200dc3cb003503e607c89be8c471e5461345e3988a0b142f1461385ae4e922fdca7115da361c57245e394be2c8c2f182c7178e2d9c5d18d6101be347404287f318761f34a8d91068bc7297c1638b23178e2b1c5b38ba301be02146fe43af9ac242bc1d745d38a2e164606f83f310d116169fe8ce100e64a2a2bfd643004d0d1e10683671ffd01162f99365081a01141fe8347014a46da2bec0e71d8115ee1c6958889f717c429294d28993177c9ea910b193d108e1f696df24e900b610e93750059107e2ee8c9e825f04bc10d441d8f364e6a1cfc539040902a621180a9099217840dd841f083a18041cf88491166327c27d89ec873f132430089f7084602a426485e10376107c20e839f10924ae4483854b218d151e1c08153263513ee05483d7084613242f081bb083e1074424839f0fc222cc483811529961874863878f015e142c39a86d30f51136633d844889a31d24b1944438e6a49ba211c42308860b1c4c94443899202a42f081bb083e1074a9586250fc1108e21189cc855f0a3c3be86c1055e0812211c795099110663af875b04090e7e05481bb083e10742bd42b78e6a35020f6c3eb2b5102a60f680a91405091606f84a683ab0fe430782b718f105061b9892a802707540a0839f00260914038849c83f7183c10f81fa86a710ec1a940a98152250a1dac0c30192009a0f4cca71175075e0ee83a9289102a60eb81e90152247c2d089f68153177c1da87930f2a184c4e683dd2736247c2d2859b0152107c20e8957137a06f435c90f8876b4e4c2fb85df083e10741da9105015e247c2d2859b0152255c4da89db13f606f430183d1109221e4483878d0e6a58cc2e943b5876a247c2d2859b0153276c05489fa876b4e4c2ef841f083a255c48f89cd136a06f430183ed109236721ccc7950796177c4d88ca483d3075c0f4844313ee44a4a799215015e27342ef87950732108a0f4c1d70b3e0ed40f489cd2e5e276a0f4c1d70a7a0ed426884190bbe2734a78838f12ae06cca57860302a626f41f881e888331cd422184c50bbe106420f841d022a04d4802855719d2222c4478849121a184c9e189b4876b075c3ca83cb0a7a110c26285df076a1e349e187350a9626d409a838d13450ed622185df0832107c486890f111e21fc26c899307c613ec9fa81d9076a26d227dc419083a02bc28e84d289b31e541aa8443888613643ca89ed13ee4b144da93c3122621744b4897289b313444f689cd13ee17e4b4591070b3e4a3406189db024e0bb41c7941d004d13464fd859313ed110ea7989cd03ba0f0c09b85df083e10743ca8443037a180c1f681e91092054c42996bd0365110e0ee83a9088651244ab44438c021e5409b85df088627b421d89fb0b32276a221c419083e1074674856b10923b62208c52308210ed608a873d0aad0ebe4598d76874702940d890bd007a009a054c60f272614cc2fb81c3074642d4206856703b61d141d483af08861cac0fb80a9043d0e8e3078533025e05041cf945f043e009c22f849c873f183c29985f7038607d485b8cc1043e0ed491d4331866222fa15bc01303ed075e0eb894313f60adc4f681ed140614742ef8419083e10741d180af09a621f443d887f111e22d448784d1139a0f741cf89f70aa2153c08a87350e7a26d41c5831f063a0ec420b879305224f544c944d18f2a187a1d1c1ed14060e8c08a81d91e020f8c4e689930f2a0d521d1c1ed140614742ef8419083e10741d184d110fa21fc447890f0aa227dc1cf89cd0f2a5a1a1d1c1ed1406177c20c841f0dbe264c19082c30bee266c4fb8551112a217416389cd0f2a3e321ccc6df13250aee0b381351a010ade0eb89fb12860adc15689b50a6607b4501839f139a1e5415d895728ca26f41b2860107310e7e1ee94f3123e0e7c4ab860f05c90e7e0f68a030bbe107c20e81bd0c0616ec95c87f70f26358487c899b137a0e1494e42b793ee0adc39e89b5074627343cc81ed1406177c1cf43a385a607b450182bb12ae4b1448f83a3099714ec0b8812d250d0e8e0f68a030576255c3ca8d6d03da280c3ca8f8d2132) (ReplayFast.packedGroup 6 0x2be4581824715e1200e05287bf161d20062d08fd88f7f20040099453215a200c3df960317d62f9451e8bcf0b42278a3dfd45302e25c643df48038026514c16185df2e32200c6b18984900728dc52d84071489200600990ad149e308c60e85a10a3a1ffe7ec871f1f8905c630783ff216e07dc0b88278814b0f8c0ee875b014a0b0c57c8b0f15e22c7c1f587f98e7a3592052d44904d60f9c3df80a48fbf14cc2fa93b482c3058401347d582c2049c0d9475bac061d6a3e8c65907811f2e01382ed28391d6e09a92f927ea0304013816b1a01004e1f185f70642004c2064675818202b42e08320814b1f3ca26945327fa0aec0eb80a50ede1d9c5db8bfb18462d345eb82290e7a0d9c81040a58f9e1d6c3e182bb289a059c0eb83e30c1e1f2cad981b72d2e049c01380a5064216fc2c592cf0f0a4c143a6867523191f3e3e1944d02ce163c4ba91cd00e216fc01380a506411f2e1b1944d28a64ff415d81d7215a177c5db8c1d17f6308c5a68bd7059a1cf49e182290c0212f49ca8907206e34d42a088488f8b0f3cad347c18c061ef63de8d608f67358406f90a88f4700fc91547a194be1684620468d8d1a126a3c3c5112b5912b61f68d32837f55946af81bf2e0612b23b4c5a122611d5638b8fce8a6f031c013412f8a6e04ba397c27102ea3232395c38125fd1ca604286f986ea068a36cc3c519151a9e1e5964b28dd1a8643d910c84d70ffc13583e30f8600e42d4827904c6585c85b403982be049c01c46898f324f6a219c3cf03a109d621982c504e9197e02181b887b71b4cacc427584ea10cc2d683db039609d40228433231e0e3c3cd82c70e3a03543b487850f06478432f80f30f4239b232fc79b0c1a4e744b587650c7e34f21edc433058a09d421985ad04ea011421983db0cbe2a4c55c82c70db1197e3cd838f07ba4da49c79361024e46ec16385fb842a529ca0a43db8c1a0afc1fc8a9315721e6ca00938d27fe0f6c55f8a9b0f462a2a219c275086617ec61346518a4a028a2fdcf350bf61e4c61d85e90ca22b1c05d95090fc242bc32f87290ea9197e30683ff216e18bc06c850b0d45194663891bb0e522c8c39580af017a42ac5d145fb85861e1a219c27508661e5c2fd84cd0f421a9c61d45fb8f2e18343178d730a162f1c37c8c3a8867309c13a8ac71aa617cc3288797237618bc2928bc718762c8c2f495430e561a845d1413b827606ca13acc450bf60f2c2ef879504ea5c2c394842e84eb17ec3ca8689008a09d456382c30cbd09d63ca82750f821cbc3d98165218a5a2c16ec5a90b8e049c16e42758f2a177c13a9129139e10cc5f7873d18811a2662285fb0f2a35b434447c387c65a9a3e0c7950f7f0f2c6b6840a8f672e8c27c8c3a8e070ed4883464f871e193a2fdc5fb058a309a37ec6fd0e051ec62fc91072d164a34061812704c616a23d6c9cf224e5822326c5df0c3a442c9ea45fb8bf6309c62280450bbe193416387ad0f622dbc3d0894c8f63145c5918ba3017235fa3d6cbc7058e1e6456383dd27b64e6c9628b231746302c1f38bef037a35841ea82672cf51eae39a8eec8f530904325863f0e9a58b2326c799071e0b1cb8f864c8f4f187481790171172096caea47a181c2038c576479f9f1e1bde90294448bf701142fd8c268cab16f4a8f45fb8f3e1bdc16385fb178a30e45628ba10caa55e435945fb8ed217ec07085171afe1a8c54946f78f320e3ca7983dd27b60ec416386f70f422f1461c8bed174230fc3d1c73d28211e865918bc7187634745d1479f8f320e3c1fc82c712d6586cb8f83ab01aa3b8c3b48e890c9a2fb45b2836718111da63b480bd01762a2a3b4cb9501722ae237cc0bb01c61a8a35cc099066501160228a5e84e702ec35140458cce0f2c2a280450d721e7c3b487930f421ca45d18b230eaa03840a087f3215e2fbc3e68853045e1014619836306da1b0c4238c0b1ae61e0c13d85c904861be413986d08f431e4c30694e28ed31ae433387a117461ca4aba876910a51e862a2803b0f3f1ae42a28c3b174602f488688830fa21abc8dd8c328f0f30ec1aa8ba28ed342bc3aad2ab16451cbe1f48c0a869b03841a6472b98660384304834d8a220d32394c3ed16451ae61618045808a199c2a28bc700761ae41e58b2324ea42bc429840506ee2d9a382c6e111b61c12117c0872b6901162a280450ccd02a6054822e8e4f02a43d8472581521e9a388c0a90f3d1c1605488a48e0702a445347018152230a31ec0a90c791bfe05488c08dfb02a43d646fb81521e82374c0a911ed011602286e88de7505c88646e998762f1caa18ba28db3550c5454045808a30eca8480bb0fce1f34b178bc68d7b09b40b74045987601145e38b230a2218242c88b66808b30ec5e38ac70c1a1e5c2f983e30d7a01148dd937f081a1f2c6198c41022a0024605836d12b51af685580af2c5d1ae61f683eb15d9199e52f8667184e0b1435c8545158e1b6429284fb07ae0b1c6b98b230d7a1fbc3f1952b29ce3d745cd46d98a8a2b1c35c84fb0bda0b1c36c86bd0fde1f8c997952b29ce584c5bc8b9b022a1d246b985c724591b665768b1515ca038c0438dfc8d7b49d45e346b98a8a2b1c16286d917761ae458c92750fde1f8c16386548d731ae416386bc8db358543f3881f058e2e8c3598bc68d731e74306896b058e4dfc06a814b0d72)) (q (ReplayFast.packedGroup 6 0x2d3404c800300e918860cb8517014a184452786210a5222f42d28fc48c43065c05285df0b9b1b0c60e96dd10e618044e78d2d11711716079830d1da915a628b81972e3a1ffa29cc0e724691006079840088c72fdc5fa842b17e51006769830d81c2038c575430585ae1d8c1fd83810a024c6c18e8303229d085e3a386c10f09000e16b8763070205ec18d858f0006487203ac53308022eac10b892d060a01d43b695e480eb1ccc03a85cd22aa1aec63942178e921de46a8830d1c5617142b440cb9fa23eb497a8fba818b473429c81670b1e222c376838d018a1dfc3c187470d861aec89f8205001a1b9c22787070c4103160b3858f2862222c8e686ed25f2032c0628523014213c44058808818b14e437692f9042e18fc231844f101203c40629598842f0e3419188c301ae0ec410c40cb87be085c065813910cd230e3768205226a1b9c006870b11c9202e06280f08d331a9434c84b68e97112433d8e508c8f1d2c40540758a66162403a91e8843f183c0e287490a6658cc91685f52e8a22c400285611076087a0cbc2c3032d110e1f48b02832f065c22180f90792191c67a8af08c8f110c2f08d62832f110c28b85e1139e22e43e688bf10ba22d43f1909d11860ffc30783c9001613f432390b701b2102c1c9810707d2065c52248c3888617844e788bf10ba0f2400584fd2e32102a221c0a50586177c22148a7ab76503a221c9cf117e2174221464787fe4be41c6816701ae09e406c8139036a01ec08344439f1a2a5a1d9c601097a143c28241ed81ce5ad2005c00b08860ecc0f680a50c8e17844e788b50fc63be408a963b10c1191e0f680a5155d110e05281ed0c8e178422189ce8c8f02940f683b31556176c49e89ce888722d43f1839e87672f5c0f6c517001602941d984430c8e178407c89cf116a22fc3f1885d2a124274b23945d0a6e0454453963b142207b457e48a7942607b457f4653ac6623fcb1d46478bbe18044b1861d117e21744b48a6288870ecc00586470bc2273c45a88bf0fc62174a84909d0a6e045422185332c76519460144438bc2273c45a87e3117e217429b945d2c8e42cc3298c070ec60e1c22195b88ca7514c52046478bbe02941d989cf117e217429b88b521664f0c561853328ca2a9a1d9c3b30bc2273c45f885d1f1a0b0c5d443b3814a2a7a14dc53328c907b61c394ae801707b4052800b05362f5c5578d7707a222d467e87e30bea236214dc39914ea0f2c6bb88b50fc633f4a8485f5163907b628b80a5001607b446888c30bbe23742cf8963163d07b67e282c303da1bb446888dd0b3e233a0f6c1ed11a1087e260821f00970a3cb49400b814a002c299860f038a51940258559239a035c3a783ff0536191a025c00b0586012a14dc5f510760a3a025c0a50a66183c0e280050ca617d4376883b0bae130447183a907660a3cb49821f088e032c29d856700960a6a147c75f051d14ee22380cb09dd0e7e6118bd72c8e2aba005c517014a184429d8529114e234416185df11ba1c7c00583bd1189002e36086bb00161c1c8e686e7073d2316b8c83cb1431229e29d80a5114d230e38f8fd8914f052c38f8fd9118a3c7a30fc59f14b514ee05288d1014a230ca268c4f0ab214ec06c80a511ba059cadd814f114e167c30f88bf10ba54cc0da807b10e1229e45386ed119d230e0a588c31e2a231646283088ab3059c307855891cb113c31048df8e9a1dea430cc1d17ae36145574803961e30745db851d0f8107b640180f9163a07b45784803952e006c53a4647900630745eb8aaf17f62edc5a68d85059a0d9c3234803ae32218446f88031a7e07b41b88b3290072efc601880316b9237e5f281ed1751218654b8a9f15062a9c401c2290671194e299946510c2200c60b8a4f17ae2abc2d2865290c35c6445e886110c6237c1e5840891bf215442d87e31126187c2d28a57147a361450748d9983a585455748d198462f5cb368aae919f237428f85df17d62f0c56183eb1b1a465c17982f52c563dc405796e2918b167c2d28a5a9187052c78b8fc50a3e0c22460c36513bd22f660b8bb9185a07b455a48a7986e2b0c61181ed1785202640480c5004d2296816832d20810f96b87912f07c922860e182471af513f61c084fc913b180426d487990f24ea2445c5bf25f921f628796b490f34ec447048099012009a43ac2c301e5081e260820690e7038c5db48719a56187a435c0012bc521a68348487195a412a433d1ef076e5b544a24863909a29141b28a3c90c3147c28e8c2c909f16942d08c30909b0db41b98bce8103047c040484b8c7e1d3241dd4610dcd0a3e299828f0832202e22297449013196493948038a3e5b1200fc01f0a764dca280c16d0a011efe07084bd2c1214145fd84532e1d14de1e28c6082c305ac0b04325818214da052c0a50f7e0e6430190ad07c6070c5278c1d0a3a177430e88b3116a42bc88b90b31ac243e45db8bfb0ec6091c40185f7231253a4206832502f6038425e850508a6163a401cbd72786308a3dfc0a507320f8c0ee80a50c0642b460c8c1d0a3a187445990af1ac217461618bb68733177c4b141e98c06174430e40a5900602943df90ad07c6070c50b8b1d0a3a17744048b1f0a6617dc9c98321081a2be4057811506e60e6439a8565085207a44e748098b42187c45a88bf216621749e190991f1a) (q (ReplayFast.packedGroup 6 0x7b619b829f0f8d000e35f81ed000628dc57885df0c06187445f885d2d9a0ddc599400383da1afca168bb10c9a000c5b541ed8bbe1d6435f81ed163a1b6c0018ae88eb31d642ee8c1c8eb31d6435f942d0f791d6635f8b0e8db70fac36d474b8dbe0f54a2b80bf0fce207ca1146e9977e0d545b845b78c9a4f5436f85b726e11afe37487950dd21afc52b86010bbe1874385c8bf10ba549c5ae46bf8dd2000c35f86010c9a2dc2383c3c728651b6e36f802e8d7f0fac2ee8601193e22e445f87cd10ba1b6c4c2870116fa13f435f470187d655d236dc6db14611ba660e8003176e1b9eaa18b888db702f4b1746d58b4a305a2dcc73d06d20b3408f85b88d9b2dac05e8bb08d7f28c484c8b828d573a347e48fcb1f8e3dc464182108d1b2edc33acb8928123072323c3d1239107461eb81d08c431dbc2c745d18796136a200d3fd08011736afc858e8b8b35ec5d545b582963c7a2c6c467175648643b1838500e6599a2a3c84b0ef91006a0796190801117622e86bf0a8d0b8617087d08ad31f74004888d116e4f3c30c45478ebe1aaa2a0cea5049e3bc229fcd2d0fcd10de21b8df08a5f1d5c73144358b7a47d220cca57163a5cd46014401a81e57140fd43b9808600fc2b3439f80ce01ac9d34341868230da1afd12f26f20d7a1a0cbe50102295a136c0e101c62bc2135c1970b19091e7b882471c46092c80b424784aa385204ed333013a0944aef409d9eea09247c5409b8136027412882571ff5027604e9014832f4c8c2c44185830a37246f5819b1be505ee3f790af02a31f8c85988b302a105363a28d5882030b1c00140ed8c062922062d1e1191102b6b4e80ed0299029611c817b2439018601383250159004e13686748007004c0cb80030c22018405284d10fbe305c04c8a4f240e16940448df2814b01840cb86010a2e004c0018611184642b455783d7014a293c06282c30a2e10042e285232de903163c9838d042e13f41618bfb10e62edc06292071756106411486e70de20aac415870f0e121eec80b902f04b6041a030c1970a2e177c00986ed000618445eb83d100c242b455781bb02022c3c0708247182e27c452783e517f615a416683f10fde1fd41d387e304ca532cb0980af022a21d42999121088e48b43a2927302c206c40d98777077249f4a9b9206848f148c361956508763e8c7694101955e17d429981c50c1e519441d8bfb0096059c6788a4f0e6a4cbc87d857a80c3065c0018bd707a2180428b87930c22308c0808aaf00c202943618a4f077a09aa080d0ad002501d62f0859f197101865eb8aaf0bda0e7c61196f50fc61cf44db88b50b6a1862009c061032e004ca168c1d161e038403a8aaf11b20f5c3f095a7215e0f9c2b481e70ec6151a03ac19700262c3c07081bd183a12f4030942d0bba147415682471846228409a856917f61fbc8578817116618642a082c3169a2eac5db80f304523afa030c013032e30745eb8061285a177428e88612dba2c3c3f087e70fc6038485791170f9a22d40f387bf020218640c98a4e80c3065c0098c1d00c217dc1f1819703be02bc1618b0f01c250b42ee851d0c222edc2008d610a5201d43f94061832e2c3c070942d0a3a308c39e84350ba21cf407081bd097a0f444e485dd0a3a15c41f98d610fde1fcc3f890af2166205c3dc883d11661e4429785052cca186436a86db08a61bd42cf970f0dd21c045fd886f059a01848bd8340886b2c3c0de84bd285a1774527811f0b4220fc30c8bfb116622d43b190af222e2124446801503ce1414297843508561d62123c1c3055a50b45878a4f1846168430c88b3215e358487c8bb7048e2fea24ed0f12cf9004e24e80130bbe065c60e851d2dba2abc46c8601097a06ec3f087e70fc621243e6887f116a22ec30c84290a7e308c36692ed149e05c42ddcb4d10e6219224ec0130006065c5eb85df183a147443096dd155e0f4430084bd0fc21f9c3f287e30fd606ec2dd911710fe20c445a852b117643fc30c878b0a7e51946118bfb0af6293c0b3849d08a60ecc06c959510e515ee166811b2cf109ae6118bfb059a501c1b392068027065c0018013055a0b0c3ad85df0a2e18446118a4f10e618042d0861911721f3443292068027004c28b85df032e183c6118bd70e7a18045a68463149e09aca2687cf218a21cc5db919117f608a41b3957f0ed63e42231c11f0b421a3430c421f892e122c71641978f2a000a052c5e1190d01d63618d2c8017169464e40038006065c03a80a508c6087c0054075858601d2231c2c308c515a65fd9609161d118e001819700ea002c00181971846118c1c68217014a13f40628419281a2d343738569208a40dc1288709211915a6b7a86c30a461882231c801149d02960cb80a50bbe2abc60e89cf027b2224b0a407581e60c3477040038586000c0058075027a065c1ef87df0e92381c1c6857b0bbe351428b8d4124de5bdc1db86c304fa1064a068b4d0da21c2c2b440758016000c03a85df071a065c23186c30a462d346bd8bab0b9918862ef85cd8a2e15a65db887317f6180411487a688c7065c60b96f50a3e2d34044887310e101d605285df032e200c2e6800302ce002c27e81970a2e0e34308874b0a525bd482a8f5b08c62eac4524003801615a40cb86210a660f7c3a4821f09a248b4ba288b10c8e03cc00281311012) (ReplayFast.packedGroup 6 0x17fc2ee813d0c3107b61f881ec8347166c45b800903462c0c2c68ad6834722dc00488b3215e055c87c81a3010a2d1a427d0f92dae535a426c7490f0920fe2ff8d288ed31da4488482b8c0213223bcc7791fe5107e3018d97083d1be64268392829320ac0a4800304ea1474a6a88bf10ba549c2cd85ff0df120ae1618149000609d428e94d5117e2174a938f8d16651c1e57487071605200e1e383c516f91f461b983928f7317fc2cd96ef0c351af635e92ba8ed3224c20f45bb87420bda0a4c003029209d4a28859b0a3a3cf45c482c328a217742cd851d0c3222e43e685ba8e5721945a64613872a59fa2dbc3810c250d0628e85dd29fa118c5cf41498bba000c2db82750b3617fc28e8619116e002416383dd0f320d044b5939b02921be21a0c5dd000609d42cd85ff0a3a186445a90b3058e0b141a046f99e7a2cba0a4c0850b1a1be40a48375179d1be6042858d16062f3c0ab86f88b1b05642c645b7858e03546a587991d3505260d281a3022a054c0a444db800609d21adc59b27f10d062ee883f027e20aa0cac78306ba0d6c35d956e827f0fcc697400380aa295c00187950329000e02a81950796000c09f85df068230dc3008768827f01540ca8003027e0d061f48c02827f01540ca800309b60ab409f83cb1ada10220b9c8931aed000e0b980550006136c052834082e701540ca853328ca177c4b18b1c827f0dcc2db40a58ec60fec0e183e10702080416b87330e5602948b7820502e609eca8b813f004e0c6c13883128de7021443844db80aa136c55e46af90a6150e857959a89b706543ca80550202150a0cac40f00aa30720c6c3c90bc2180c1f681950c36136c0c682888d434cbc5e945b786da2f2a2c6c08506de068a2a1d44117310b964358a8880ab145c02a82e5081e12b63ca8a4e85cb103c08080550c2214fc90394fd0d421f22123c6a11169015628e8055048e17741728543078e18042568a448a8704041238a3086530ca43e344ad87d23b42123c50f095a040402a83cb048d12b628782e580060b94162810117110b9605e85b680ab514c02a42478c02107c17288bf07d20db485d405580aa285c02a8101146202f420784ad149d01561238055081e066a123c40f00aa150c080851d0c22481ca7e87c90f9a1f8c42c94570ad2091c1f6837729c115a63ca8aae8a87040429fc7951711135e2318b2e881f0b1400140558bba015428e840e80ab015408088b5084342cc41f40558c06107c0808003116a42cc162851d27aa01545c4433b87f645da172c64d1705091e25e8603037a42cc43d85dd17121b7c9eb8817276e1cd429584290a86275c611419b8f2a2c3a0cac3c903361f44a3787e1032a33aa0cdd09d07921f440cd946e83db143c64e400b8c06107a001c00b177e002c001810103da2a5c1238003001628dc0808b71017a145c30182e5175a1bcc87c42e58bba10844308bb883db002c08081ec848f213c57841ed924e2dc2005c5df0202000c0058a570a2e07b458e8247109e2af2123c00b0202361c5cc41ed8c0616445ae400b8202000c005851703da285c518860f10060cea0f6c00309ae1e4c005851703da550c0808ae9151a183c172896b0c8a2e7c5be8b2f023e1cf42b4849a83db1d2c08085170396352ca6587e3116a18042e896fd0d8614fa005c10100163474518400b89ae1e4c08085170006180c45088b107e6002c12390f902aa1fbc3f987f1193a1ee441e81ed055a347432241ed82aa0fcc30181bd0202347406f8b7d07a20da416681ed2cc9091e68e8b828017040445088b107e6002c07688610c3d002e1c28763020214cca4785f70b1a218440587830d5e02640a9871d0016091c5ab48b19a3a2a32450c1cb1a9634dca654875a8ae02fc808486f87aa1b7ca2b80bf0fc21f9c0e48845103e4e223f4c51701d914660dd87e9285d002e28c800a8d5f4b7c9b685668843169421086ae8f83083413f44d789ae2efc2ef87c090d74cbc5bb47c18f82040426b8003163a213c5cc8d87157921863b188608f83145c3e0486781be1e647704861870a1bba26bc50f09ad16de2ee85b689af04042ee88611056135c5b8484f87ba213a430c0030f32040443083dd10ce213e1fc860f109d219e2ee87c109f22ba2430c61101aa352c75a85290d86502429fc5dd2e0a1804071853e909f0b94abd95bb232a25bc0fb919d03b1212e05e96c8907f4f54574483b8c02222420f482ba7aa2dc2405c763070a564a404ca170b4a2c5a30fc84f0c3e2952401c0d92af506360c6899480c3196403048018f2a35923e8c5e11d711efe1b989ac8e8317fc3a0457b879e15ea189c31310d51ef62c98d1e8f771e5c423447b87ea11ea3d3c5971a41110e1f684428eb7040413a423b80ca2322100c3fb047502a610080a88eb30f5c67e47418bb63432372c3ed1a8d03be12b80ee8db717bc65146d187a6345235fc25726a917462f086188a0f095c97543b387d60fb4578426f8bbe1742001c51700061e545db80030f2a09ba1a5c37313f90a7e300861884df000c35f8a4f285a2c3c2ef8c1d149216842d2879324ea039c61184bd0fde1fcc3f88c1721661ee441e86c30a0e0ecc3788453053e2fec3b192190ef61e0c909834b0e6a1d043a2845d27ae08145c4826f0dca1b4214fc7e307e606f40aa88d9055a2f5c1e88369059a)))) (q (q (ReplayFast.packedGroup 6 0x1c1216cc51f287d04c61ef890082230b64098811124590a3e1e395da82ef183c3a4804b0a661344147877b02ee44fc2c446298b265cfa2d9c03d23510aee5cf952b1585070613386d0805f18a42d98ba90f2a070410c838d110a1d6cb8c8a970796177c2ff95a922623b448cb802f177e16642c9850b0e6a1b4c5dc9513178508661ef838d038a0ff416b89d5043253fc11241c18f2a0aec13a85ff0dd22dc49628a97288655042cc85930da62ee40e08bc28577177c27e82bb2e322dc48538a9692030e343a48e0727421dfc3c282db2bed221609a93f52a22031c06085bd04c607d4acb81ae8a130a7c442850890b71d24ae9429f8a2e0a7a2d9c5b30c5228da2d9c85b0b662ea43ca85df0c2213f42a2883f117e2174a938b3290b716cc3ca85df0c223e3442d8893107e514c2a245b38b6618a45d645b392020fa41e587950b6524162d28d3092070f2c6ba49018f2a35da298c5ed0a6123fe121877c91f70b341f78996850346cc14048f782b64ecca8348f3859a08a4a98815b2765097e1e8873d0bca097c296859527990ba61e890b305d123c61c381b4855312ec21489a884bf1cf4aa7422d845a0aa4342825e91a32344705901304a63fe2477c81f2199044e1d5811291cb0044006818691a3234412682591c39234681d824b1cbd1066468841904a2096c70d4419a072093c72d421f91ca087c20c48e5890a12442498e3091a3411c71382532039233e78b8f0d03263722462c04d0899208e4118ae691872b9c4118af6917b043c8ba4887870e3b8a441cb3b059a2d1243acbc92a023032438c221238521ae1b390ee9047083456a47eda7ca46ba3edc5971bc91f461b990e106951f261068b448f4f0ff477144598792116237ec22b045a1bf23c3c74f02a6330a3a5c1290272009a397d65517e11c2e3f695308d53221c88643598a5a0d62350c5f3005116e625e85e90dbe02f4886932b11060e944118e2e83f31814a10406380c60b1c0318a61058a07e2172c60d271907e652b86a10f3a0f749cd85b903f20b9435494cb0fc242bc93a960914651aa6503954314111a865188a370e96283a2dcc2bf142d07e60f1936904da02bc51b85110c1233ba031c0630586295c0fc8a4e89b71cf44db445787ae334a0fcca61146e07e43cb8a1708ae149c5138a55011245fc3e487e32c2a31c450744578f2e138c3548a0e83f328dc0fc850b0a4e18243988457144d07e61e580df07da078c07985110c12566c39890af10a61014513808904b629543618f0283930dac202406394c2136c52b8a4f1462018c05e83c7144e283c36f9457039221d43f38735073a1f34a778e2506c61eec52a40638be61e5c51385b923764e1c0fc8a55013209d489b808900c516e605e8a1707da1e1a26dca57146e550c5184459ac8e0dc491e40bf817e371ca2b44578112295220cd05720fe12347264341add22c9c6a44313946223c450742e5817a02ec503405387a2014a0a4c3dd0291084e0ab8341265d07b633582128347115c22c86fc82931e4c9cd40798bbe05241728795183a000c61d859b034601e4163896f08260b145cc8be5180607b45df83d504ce0fbc2dc8c3680f3166c58e815700f22f9436587e9177d01e65ae82c50e522efc03c87da85cb068c0e1814900060b9461d883f079622cc45a88bf215e42cc42e9707194a50cc58e873518060ff420c83e107020b5c35e93c106060c6c5cc83130e021cbc5df441982921f445f242e58292307420c8be512de0b9220cc003029230ec3d38c370346000c17282c7082607b2172c79903460f7400181491876166c58e8419027e0e1494e8bbe8347177c0d18795034605240018c3b0e1620fa0d1c5df05ca068c0a484db183a1e4c4b544db89b6052455e859b0bfe2f9428b8cce85cb068c0a482e512de3072172c4db107e22d43f181490d422af4163952b05c91a863508aa88347177c0a48b1d10d6136c0d1879300065c2c0a48c1d0d96091c42787ef0fc62af4163952b173121ae0a48b1d09b6052460e8abd17ca276426bc2c5177d068e26d81490bbe20fc55e88b50fc64cbc5f28b1d027e30743658bbe829305243ca81a28683046c76e424787b24e6a0d1c149000621c443581a306825144311859b0bba091c29f434182921e4c00183dd12d64e6c13a81ed0a3a166c2ff85dd0c3222d445c888d0f9a135c1a088a129fa2cf21a0cbeb06822d8a26bcb7d09ae2e7a45dc20d0a1f08a47b441ed87ba0fe42fb97472a3e394c0f941a390d621c40a48003034622ec311819b02ae166c29f85dd03da188c0cd83e1291e0e04611850f02ae166cb8585dd0c32327445988b507ce0fcc44b90b3176e436c9eb874f0e6a4c6c8a893c1047246920f6c1ed17f522ee001814910e221ac0d18c270a7e066c5eb86df02ae166c5a6820d117605fc10e8f7291773d849f38f4a8347000c0a4827507ba5c2c45e851d0b36177430c87931176068c1b1929c917b0f743c98385253a147445dc59b0bba186445988b9215e1f3445d94fd017a2b5c6bf8b3291772ba45b880df272d21ae438800304ea166c2ff85dd10d62a34123c51d048e1862438c14900060b1ca2888710c45228639e968090e30b0c2cd85dd0a3a186445c87cd0c222edca9292068d7b0f7c0e283fd07020b5c9e08303063653fc10c8313044a1af2435c51d0b36) (q (ReplayFast.packedGroup 6 0x177c41f88b3112e22d42ff83ef02b22c7c57490db19b23d4c13383d50651006e32b8287003607ac0178a16850f293c0f5c0e70cae00bc0f58795050d0d6ea6b87f100121fbc446835a850f0a1c27b859b07e6055c03c85df0bfe1d2429c972d022a54b42108c168a734e4c55744f7850e166c1f981570bbe327461194d70fe21edc3f78157037a17fc2968cab09ee34ea1adc681055b1d3c1ad942b06c61cd43bf4287833607ae2ef883f117e21747c68b0f027f177c09f40e784ea015607381eb005e195c02a82870202180c7c787ef0fc6352ca6588b082f74f541ea86df02f5015626280550202229453a870515d10a1e08084c5114a01520f5c2ad050e039c32b802f0a7204040f588a505772af4301879f173107ae079826d07124b1408087df0c4a180c1f981eb0fde1f8ca6580af215e22cc2ef87e9288a0aec30a891f1722218429186ef17061d7cb128241165e01ec2a0462582021e4c1f986031f1e037c3f990af105222cc2ef8ac3151a247c8d78ab50de21b0c291828b0ddd14e632b83af050d0ab615682868843180c93a851313d50ab60738657055a1e4c001810108420e2c3a4885b042e552cba04421820214e43018f8f0fe620a406f879300060fcc1c5861f0c8a1b0c29186ef235e1bc4145c28b0e410ab6017865701e6219a143c0e70cae00bc1568286883f1aec384871305db4c7410242ad82020ab457188a505d90ab69628101055a2ba2176cd8714d90a1e32b802f02022ba414382ad9b0e29d2143ca170bbe0ab458f85a104630aac56b40e781ce09d20bdc907121e211440f82cb04620a1a073c0e70cae00bc0bd841f05da05ec2ee884f02023e34210885485db05ec176841f8336040468e853e85db05ec20f8b0e82f730743ca8c1d2aae2c72073c6570c4a039c61387952aae309a0a8c3d702f5039e312865702a21e5417685df07e618443ad8aaf01ce49d429f83d70fde1fcc3f18829039e045442d8c232c46293c6bd8bfb240e099c9f142ed8f2a0ab42fc83e1184614e430a85a1149e04d41764539a4ea42bc45985df053d0bb66cc81e082a3054431295570cad054632b862505da14e43ef8c230eb6180c93a8b89155e1fbc85783d502a114e6527853909a21b5443e45398bbe0fcc29c8c2285db195c15685df05a617e41f08c2311b24be41c681352d6607842cf80c302c206d41768c1691b30ab461185df149e1684b59487d8bbe5aca312c02f033600bc32b8625161d213e073887c8a73168429c4657975206560ca802f109e0b1c5b8865711b1247e2cf851f0c31195e136865691b32a5c452c3d9071a04d43448f0107624d12427c889109d1b3e1e585df0d9d213e427888587322eda427c02f15e11b3e2c991be8b6f1d2c0dc45458b3616da0cacba9146e0654442802f15e21e4c3678bc707b24e6c2cd8603109e1fc400485448d9f1e4c57883d9273604045b885df175a35ac3f790af0fc622cca958a97055a2f0c2d0829e8b6f1b3cb304195946e00bc442819515e21e641c583d90806199c2ef8d2f07ce105a0cacaf100f206542db85a50b4222922dbc1950bbe180c30d85b711b1065615685df032a307c46cd735175906563cc838b07ea0b5c3b18194914b2a5c5e18653177116de45a83d90b6e2a5a442c88511131e545db4885946e00bc03c888915e22edc0c683ed0bbe34bc549858d0b4a16844424889a726307c57885df12b22eda442ca8f09a22a42432c43b2aca59c473446cfa24e0a7a2c6c5df12b115165d6858d166510de44494448433144c30e8759116900be10c802f12de2ea2017c219005e2eda10cc437043200bc1638bd6886f10dc10c8544886f10dc32786ce8e6f02ec05c8b768d9f08640178bd689eb148c27a40cb81963dca049d5bb012512862508699abde4a2a21bc02f04322f5c163802f04322f5c34c83850b0a1b3c28b8b3d086e1cdc10e8d508e6f004400695bb12f64a2a21bcb3d26d61c7421b46cfa49a55249458c790e6d1a66017821917ae1e64b8f85448ceb01bca23454596fa361c54f447b98de58da1edd4cb293602bc1ed43df8d9e11ea155c085121908664b7802f0a8a19d4432810107be08643ad8bfb0d321e4c4808c230b2617840e58873053e22cc45a88250fc623645a68229121a0aac04486f1182e1b0cabb469984320f7c080838d0bc2072c4398517139e22d445c87e321664e943e688d9218e0b6c0838735169a01ec0448c170a4649bc34c876490cb19d46c38b888e5722947ad467592de19d4557838d258a221460e95430a7d19d6557838d258a221433a454590ca00bc2a2879312d61caa486c51701c634ac14f472b805e293c01788650a8a2abc48682750b36177c4398517053e22e43e6872a921b177c08084fd055a14fc5fd8c2304ce21cc2d0829f1166209420a8b4c8a8b25bc2a28a4e8de71df497b96f28a8b25bc3088aaf121a15141568c230b421bca486c59b0de721cc28b86f31699103e20781d58bf24a340ea81de92131d24268843b0d3e1dea0bbc60f038a05dc3c484bf22910d862fa83610eb2304a432c02f1212361c48680e30a2e361c300861110ca17442cd85a50eb615145c884d10c89219645c87cd0e560b1c4328b2e921b28c4485c2c7149d242603c8a57149e0b1c51887058dbe0702374c59b0b26296a368c59b0b320d8452a45898cc6) (ReplayFast.packedGroup 6 0x1b2c00d40cf808a1e4c067807f92d601fa067c0450f260b8c00d8611019e0f842fc813f04ea17fc4b592070a2e04441b184ad0b3602140a280af03c204540d28009116e050a0a2c59b0bfe51543e688b90287177c30c4111ac860b4c09f84c107c20ffc0888233049e1b0435d87130e12108416d82ec82230b4c09f84c107c20ffc3a38743044207cc11a96a1203e060c03982c106661aec1dd40cf808a1e4c171801b07fe1844365920703e642dc2de860f02220e041188ef728d2033c15a8ffd0a461c74861823d089d04461ff90b703e6044416b805b06520c0c1d682cb086a4b7c45e831e82230ffc85b860f0b7a07cc1188ef728d2033c15a8ffd25be1c748e140ab808a1e4c171801b07fe24fa03fc0790959016e10087470e8609ec1dd8209046a4c72022c2e300360b0c02d8003008a17fc28b80fa80b702ac171801b0d961d241ff81c500b60d8c1c0814503f6180408888c705720acc1a98e0d00fd0446171801b07fe07cc171801b01560ffc3a486cb00b60e040a281fb0c020d8c96b946906a604440c1807302864b7c03fc07f0561050e2fa856b02860ad202dc74907fe044415e82d7040205d40b8802704f207cc85b827105960ca421a844500b61c6c20f875d0efd016e3a483bf0f0a44b402d43298e2a1c4c47f42cb8e3e1c7438795470ef90af63a4811107fe05140fd827907fe07cc1ff8749028a51a415e92df2aa60444013807305821c348da42bda8d20ffc0a285f527260ad606790b70b9226aa0a2c5f5088e051488d856d1dee57fa0b8c5f5088e05140b8856d0a6a0822158cb57056216645b342b18bbe132a14bd6e906822c9c4f38b38849f553420b82872a8907ee3a483ff038a183c2688111000a09e40fd914882e3111c0a295c12a6902ae055860105c6006c28b82c301f701e451880790c9a295a055c2e300360b0c365829701560d8c1c080fb01321b0c2918171027e0b4c13a88c725a60ad427b86e91ef24234126903682e3026429182c307fe08c4307873302e242dc02184ed286a082207dc2b1052e03ec307824f04e903ee14b82e300360ac405583ff038a42dc15c82b301f6383429042b181560d8c14b82e300361b2c36182bd04ea0ac427b42b587fe071470693f305690ac61ff81c51bf63f7c12982591f2a3dfc1588e0c857b1b0c21f8170847b0a1c3bd40fbae2e3f62055c29705c6006c16180fb07c250dc171801b05860a5c07d82d308ba590c260813f07c20ffc0e282bd000a085c110844f059602ac158950d1376107c11e93f085972d5cb8b846926c6576451342bd85c6006c161829701f60b4c22e85231dc256fc6fd423387c21df4646828704425534aa982db046a587c3b240fb9f4e03ec04c95b708de1b0c2918e9b197e3f7c7bf82570cc200cc98140fb9f4e37ec119827501f6093e1948fd881f70a7423786c30a463f7c7e7825b0c66232c85f92951f2a0ae407d8ee0846737ec7d383ff053a183c85b82b9057a3e547f3824f00ae1a3c11990bf1196145c7e787550e3a3f8c3eb8fde852f0b8c00d82c30d960b2c1f0813f04ea1c7c38d871508c20d8c27b86e9286e0b8c00d84c105a604fc1ff84fd000a13bc14b80e901d60acc63544ef88ca487c31f82211fe50a5e171801b2c861dbc3ba813f04ea0b4c1ff84ef25be1de414b8073122e14e412c908b20de15e47af45399cae377c2bc8e3e89fb12e425b92df243e1de227bc5ff0c22177c49084cb8c3622fc42e839316991186171801b05960f84a1b82e300360b2c16982c308ba1c3438d871f098204fc1ff8461099613dc3c0828710e113de169874710e1132e30889210a2e2d5c72596c1010e4d8c90f872b14351186b2184b70972487c96f843d05822514aa982930e8611841dd42cb8e360b8c00d84cb09fa0b5c1c0817505860ffc38f87152a3a0b2caf291c305724b7c277c435216d0b2e308892105950ca62cd832889971c6c171801b0586132c11883ff0a821c7c38a84f70a7251a406784ef01464b7c85b82b91aa11506171801b05861844265823107fe248438f870d0e2a13dc29c9469019e13bc96f86ab1be603f4747453983e607dc8d480a289ef3bdc0fb80a3009210d2118c3ff01325524adb96a10a4607dc2d485bd0b9208c2265c2e300360ffc0e2829d0c1e05c485b871f0e361c3438a82b9056613b426595e51c1a3542276c23b2939132e28b8df11f8e3f2c7e48f8722da1f5a260c2d707fe07141f0867908f745bc13d445d87c203a4075829308f510861db83ad082f19bcaa642058e661174102430386062c02194c5930b322942165c5170ffd09161e985e1039d07ee26081fa8463010c276413f87fe132c16982792c8607ea00dc657005e006c1ec813f04621e4c9cd8a17148a35843f98829058e289c1228a30846304fc00d80e70cae00bc3cc838b07b215c49cd8417058e08c41d887490606553437982878c8618fc3b2423194b61ef445990af1ac2285a0f5ca570da2283a09fc01b07b204fc3c9939b005e195c07381eb02ae15c40c080f30af907ae2cd85df046104fe0738657027e006c1ec93e1003600bc32b80e707160f642b881810f320b1c0f582871606177c41f8893116a0fbc0ac8ae914ea336413383d5274a0b2c1d342878e921e641c584410286466c18f82db25ba54a431f87650ef907ae2b881811606))) (q (ReplayFast.packedGroup 6 0x7a458585ff09924b1458341e9801601140128143114a2b7c30081e909922c1a0f5cbfb07e2056c4c58c2283d31ccc1c692f9026a0f840f4400b8286002c0f58025026a374c42990af2136054c68041eb804a050c0c688a503d60fc45fd41eb804a050c2ec8128825b58245fd400b828600940058275031a04b41f685df1706056c0c38288825b050c01288a5031a177c096400b804a050c0c68b83004a050c09a85df25f20e340c688a5025a1ccc1f0800b03d30b4c2fc963703c20ec41db80c3076a0584b5b81b500d20b0438682170469002e0f4800b16520dac48141e9917e5c841b58b2e831b04d41f081c305ae0fec23d8d40830f2e7c2c98ba28287050c0c38a8d01f21b2c5c44187a882050c36581698bbe258c557414382860114a208a74828b1d8c2804143808a2ba209fd0c72e22299209cc84b1fea2b8a096c7ad16fd04a628b81e88223056c37240f58e6a5b62075c0eb0a5e38a2075c0eb2bda3ffa075c2550eae4052065d3f5258a5bb410a8186814f03a407585b6808b0ffc0128045258a4fd409a90cf0b7a42dc8ee96d2808b009402282d702ca0dfc0b4944f01d21d2c0d94045804a03d406583ff289209d41c695630bbe04fc3a3804526ae3e9c7ec8f7f0b26029c12b82491fbe18dc7ca40cb825204e4088404585c600941ff944904ea558c07a838d0e6a1d1c3b99357019601140948111834e16a2022c2e3004a0ffca248275071a03d4ab187350ee61d1c9ab80cb0ece00543a182350bbe18040d9894502be09e438f82c11ef2487c02285930ae6029c7de82571f3101167ce861b1fa2095c02240cb8086023c93c81111f3a3f447b98257019504462cc811081eb00941ff9449071a558c0a181b9036e04a409c816304f2009c096827101ea3e9c6fd8fd91efe211c12a96f8828700941ff838d038a06e40db812902720c54183816304f2009c85b8271232504462c9811081eb1c3438d80f5058104fe18f8041025b088497b82870f01011645a87e3008a2cba053c0a7139d04465598eed1719029e45a87e316560116a228a82804b009417182c300350096022802500f20b8c09f801a808b029c0128079008a523c1898a56808b009403c80450222285c0a28a31148a1c2c9ea41118006297a053c02500f2000c02282e300361b2c088402585c6006c01286cb095a029c01284c5025a4e4c0a18a5f03d616640bbc52314a9050e0128045025a4e4c2ef85f509a2285c5078a550c060862096c0a7025a1ba43d0412d814e0b8c00d812d0c3e0b4c2fc83e10e661b0c29181df0286117c25784b7087a13a40338069046a163c11082050e421d9c3b79553263904b609680a705c6006c36580252db603e4527412d804a011450b40a785c6006c3658025095a029a088ca1714b6293c3678a5e814f0094171801b0d96011450b858d149d0096171801b02221e4c01285a10b4a1b2c053807f0d86148c48440a78d9602963ca8c22804b0444012879505c6006c02286cb27264b0c08a87930336029430181bd1846188c2ef852d06b60fc40538bfb11321edc69d838100b6223445b84bb0efe154430c824308523282052c0a50f2a180c365861117f60fc40aa8cd506de481a012c2e300361b2c0888793025a180c0128177008a15a429f818d070208c403f82338a3e033a118c6c310990636311815703023d0a0bbc85b09a215a429f811500fe178412285132e7d0096088879505c6006c088812d02ee1b2c0c681570bbe180c3c985690a7e308c08e80250fc21f9444b8009111e0ab486d418d85c6006c365862282ef1b2c29f87950f261b2c2b48733184600943f090af1ad62fec1c0805b0ec60c143be83ad0d82107a096c04505c6006c365819b02230b8c00d812d0b36168408881772726063430183ed0796192413a80a5180d06362d08045163d05de088812d0b4a16842cd82e300360f2c0bb8603031a0fb4324823104ea134455a423195662a8c1198abe82ef16842cd8045163e2c8c2688808822304b42d0811102ee4e4c6114177808a0444096859b0b4216940bb82e30036177c55782310472309c3298c16846316942d0859b02aa35ac47c87ef0a161f8c1b082308473184444d8a4717ee08ce361838100b64992118caab2a562e120bbcb09160a1344585412d85c6006c096860302ee06341f685df09ce09bcb9a8397051222fc1b1837701b2054c42e8a832586590c1498d431ba62e0a0fdc377199905de096860302220b8c00d85df2e6a186c459889702ee4e4c96180a787c2070c5fd8c230702029402d83fb014e309c13881570526534411c874f06ad05de096860302222e24a218aae825b01140888b0f03f64b0c096939305a6177c58f8acf008a2ba41f081c30bbe0b8c00d88b3116a22fc44b90b310ba5c44383873507f60b5c1c080a5014e2c8c1388177004d07ee0228a7515d2060e300944282ef08e49e5835702a627ba0baca75285e2ba20b8c3e91139051603c8a56828717e48dc82a081570ae411c857e808b0b8c00d82c3008901fe3ca8c16808b011403f8079015504fe36584ac80ff01143c9807f05c6006c36584ad0a7e05dc300851704ea166c06793930ad1033e21b85d0814f0b5c19d8001063501fe0228793014e01fa055c0ab0959029e171801b019e03ac0538045019e0364088853f0a2e287c2b4411185c6) (q (ReplayFast.packedGroup 6 0x180c074838f0f323d2439a97111222224c12a409b8a2e091204bc00701d20544a79824902d2002c01680970bbe5cbc39a813f12224294a22409794c60e3c3cc86c30dde0d1c04d80eb14d244b404682c507ea0d4404b416981d20544a79800702d109260038b1701d2177c3cc838f1e921cd412489112e210926074815129e6001c2ef90a51126092412ac51f0c3909262d7817482a309540a88b9e84834dac3c2415184aa0904074815107ba176c005838f0f320b14b548fa71efe09e42c982750b8a3e541248b2e84f35acc5b8415182a259b454641518c0603a40058a8502a209c66b0826084df1474a1e424184aa001c0058adb01d20e3c3cc826f07ba0b149cd8ad915ba5aa4565822906ce408c9fd82410d7603aa137c00700162b6c2ed8a651b22591a12ac0e904de095434483e70bbe04a212ac0e904de0f741c78255000e002c57a879927365aa4569834715fd09be12a94411585095612a80e92e5e1cd42ed83d502e71e340b9891084c75a2c88380c30f950986162865682d3002c0b48a6684ab03a4005838f04aa167c2c9826107ba09d43448799058a0fd47d396a917563dfc7ca824916ad098612a859f0016237212ac0e90f323f6211ed2d526d657920fec38f036d07e607081fc839f07e445940e9839e2e2441581cf01d23072107c3cd041a083a0e7c399047a073a127c5bb04fd08f600380e90b960d5458e40e9847a2e24074823d0016001c6bb88b910ee22d485988b3215e2c3c5eb85df27865c446118735026e1044470856b182e09d4214953117f60e1c2cc851f01c21154949849902a657aa122c5231ee108f66bb88b3215e08f4003959b15d108f62e585170016001c57c86010bbe001c30e88bf10ba25a456b420f86ce0be20e8cc232cda2f5a0e7c00715d1068e28e81a282d3002ca208ada81d3001c074816928822e220b4c16914d503a600380e90bc2073c4b18ae8839f5104074ca8d0b9603a20cac2cd04c254c2088ca9f041a2a0a07ac365022103a60038a7480db14cc30781670b160ffc06b855900e203a4107400781ea001c13a806d0a2e075c0ca8601039e2a320cac0f5000e09d403681d7288208f207ac06d000e09d4025c167038a17d4299860f00961b8c25f88e8816b04dc2fb91cb0ace1d14a6d400781ea01b4003813729e617fc00585df03a22df405a8b890c3a065445f86d917050746003806d01ea48540ee80af078653cc2ff800b0bbe145c0e882450c3a3b4445a88bf073a206c859885d04fe0e4c1789710848b13e460e41d189f22f9207ac06d0aba001a05ac51d1731001e28b80f5016a001c2ff81cf8bc2002c5cc8b7d0347109430e40f5951a02d62ff943f000e17fc2648abc800f145c12280070bc217fc30e88b5071e1e641628fa72c9600ba003c2450bc217fc30e88b910ee22d485987e3116606ec07a806d0bea1314005864703a2073c05780b1016a526c3c684570da6198c2959599037e212421486c70dc2235c5be81190e72263c5c88711034616640038498848b2a3407ac5ff048a03d4a1f850b00160e3c3cc82c5005e5aac4d240f58a2e091403683f90ae20e3c3cc82c52c3600bc1d583c3110e03d41278aa114fa0d9c7d3424f871e10ec29186c30d3e1bba07ac5df0bfe16647a480f50c2d091628b800b048a17fca1f8aaf0bfe50fc2ef861d117e21744b48a82848b17fca1f8a9e847b2a3427c8abc841f083c10d412b8b5204ac0d94187897a50a2036c187047a00bc0368bc30bbe0f4430085170c9e0cfc611423d80da061c0898b9f09f230da11cc3a3032108168628165070e08142de81332ca6076a0cac3872d11044eb45811302be19dc131411387fe16a40fb81270072171c089406d832a08e403694f1189e1a32036c19500da09d211cc00b100608e413a9449189e0f9c017840b1276215211cc19500db14b42c985ff0a2e01b428b800b16fa16e45f24195830e0654a788221989e0b220cac00b04ea18042c98221032a180413a8593047106563d8819517ad088613a85930c025a2c11082050473065401742218bb6065400588032d962f3a102d0c502ca0b720c3c205030e0856a208b9e840b2b0c0c3c1870bb6002c6c8964729be2df20c3c215040a00bc2ed8601155e53c40c387b4842b081410a87f9005d08561f58a96840b176c6278601030e186c45a90b300164f0c54f41eb927a1ef20f4c20d2bb5065628b806c830f164c13a417b88524ab20a1c2c5005d002e2ef82e3001600bc0a1818702f60094073819503d21ef4ab18b1e83d322fc42e8701161d061e012956305c6002c07381870b2616640bd8143005e009458988a52e5e1eac5374187804a2294171800b01ce17fc30d88b50fc6050c017817482f7050c171800b005e2ba20a1c025040a17640c3822105c60094102813507c2002c073819503d216642c981eb04ce04d41f083f3037a0e343a495b10882082c057814302f608520f5c0250dd61fbc85790b310a61c040f582b72e21088601288a5040b177c102421598463074a9e8c16840b061c171800b01ce065401281e90b26558c0228ac2830f0b8c005819501ce0094ab196b30ae2061a0f4c2e300165acc0ca41438e02525c14740458dee1baa005c0252ac600940228143031a07a40058d7708860cc2005c04500162ba20f4c045001600940a188a515be) (ReplayFast.packedGroup 6 0x379c04d80988293099c1e6817515ae06f41f98d6101be1fbcb3f82cd02922d1a0bac093022208340ba80851bce0264af885231ee209b430a8ee882eb099c1e68a17037a0fcc6b080df056629140a4c3f5070a1d8c74b4111871e5a2c6bd85c5220e02bc061816103fa01ec3d98ad72afa2c0a059c09305c60f742fc80b70f260444059859b02922ba41578b2e82930f442b88267029205d456b8b4707e606520bac20d010a379c04c95f10a463de20a4c149012502de8e0936d03c102ce50b8a31144e24740de86eb07e6037c1e68267041a177c3f787f3068e206c3e382e91052576c16782d10d8a1b7415380b3016e1bf2088c5f907ba0b8c1c794f327b65a2c946910727365aa43d483e7024e0ed41e88111055a2ba2088c57104ce044456b8195168d0446496809d041a023438e8a208127067c54b8175047a09d40cf875b29e2283c1fc82e3150604441ba80850126100455382cd07de08a412e823304ca203a119cc5725aa3442049d4f102f2503c1c28861243a024c9b38dfe833f05d411e827529e21d6c16094f104661f9c40f83f90556046c0cf8d87165d067e3f280090fce1f341ba80850936067c30a81532b1a041a155c3cf146257a4513423d847a2a5c0ba8213047a177c507859b05562a0a11ec2c7047a05d410982c0847b05d410982c704790ad6b8195fc847b08cc3f280091b0e28c4597811b0b36126a109c2e30f260e3c163961b07560f0c3d3858504262a0c0888aa706ce08f47b5421384260b8c5b88b33175a0a3c1b3820d056a2f0a109c21305632cbcabe8b82842706eca22826701721f843f3938b103e1f045a3417582ea084c3ad82b1152e0b0611987e70fca207c4188a3716e22ccc08d80b9063e0b02158c2e30562283c53a8a830222180c2c8850b0c2a5aac7b942b184661f843f387e5215e1f340048d61142e2b5c08d80850936185408480b915d108ce2f0942f28ba28c2109c23315e22a5c2f08a371666166c10942338466283c53a8a830b360abe0ab86eb2c7a1ca2119c2af058e08ca157ca170236166ca2e87e506aa2b5a119c5e1008a27645184175871e08cc13a875b02ea2bc454b8d7b16e20ca45d641759af605d453a8aa7037a0fcc6b082cd0fde0996b3f8a8c82eb35ec0ba83cf0bc206ec13287e1215e35845748b0304ce4e2a132d42f2c8e2e7a0bac3cf0bc206ec6bd826515d205d4581826727161f82132c5330bea0f3c2f081bb1af60fcc6b087ef0fea1f8ca1784331df22e0c0578115059a159c1d3844704ca03cc9398161036508ce1198a970466178416382af17860cec158851f0e6a5cbc5dc42af84662bc41c785e10f262dc4a2287e10fc642bc45a953105c22eb45dc82af037d08ce11985df06b629d437587ef215e22cc17082c721661e4c5468ac3156a1ad41a386c30a4613fa1adc2c706b601141478b1e86b70a3c5cf4233858e08cc53a86eb215e22cc3f783f3037a2a342ef826705c20ba455a86d3037d08ce16385e104662ba437587ef215e1f8c4598433015e0d6c156cb83055a2cba1adc5e1071e1e4c157956517220b862cc829e846717fc02281c10da606fc58b8599046508961c382250f050abe37182432c220aba01cc1c507c658143e1803905c10d56004849a8663145c19843518b26033a1a3cd6101be0fcc3f64341a14210ca19fc2670a310cee2ff86292c8d06560de81948663166c2ff8cce86531bdcb04431f8f160a0a18dc5df0a890c562d2808712190c4e2cc8508860f0f146a7430588ca4e64325854686070fc40ad85df19390be61e2837113850bc61e2963e85db47049b681da85bb40cc812848f1c2d0b6e1fc935085973e1c30a8f8885830f34106837505fd0af60b09405004d0ade30892070ad21164052421386ea084a15ac02d1ed507b610682cd06ce07b2159c20d04ce0fbc166836727d61e2c40a42b18b26356a156c367055902fe13380be855b0fcc4794071a26e4d8c03881f285431e545eb428f8b260a3a149c38d1d9d0a3e29684da85131cf4984427b841a481a13cc42b0e7a16c20e7c5ff0b26073c30c40b5816a4852088c111151909a632b966d17850956161800684930f3c45a966b117d091657c82450bfe039a122cb0f0766277210cc2cd06ce0fc447b41ed879e573a05fc3d3017d07562f3961c838f0f7420741698bca228202ac57100a905461ee81d4827f195c5d3409784ee025a075c1890049006e171801a81cf0b8c0734079831201e2074c5db08c5007e0e3801e806f00dc0f64007812e0544074800729e609141248603027e03ac3b488a9218d04f628e813c81d704fc04b80e9000e0544a7980eb048a09243018169043204f609e861c8493002c56d8a6510763612122c151048a025c075800715c6180c07494f315125cbc39a90c7120e42bc7c782c516d9091604b80eb000e2b8c30180e902a253cc544816904322e2c30e838f0f3222d49e28f488433147428f8b8a82d317842ee8a8881d705a409f8151012e2e4421d85e1139e17d445a87e3216603aa0b4c151027e17842fa816904ea180410c416981d20e3c09f85e104d222d485983d70f1a1cd43cc8f48827f054407494f3012e2a32075c3db08ad025e07480eb012e180cb9787350bbe145c30e88b521665c42075d44101d603a40a8800b0f3253cc54c8a7d005a5a3a075c5df012e))))) (q (q (q (ReplayFast.packedGroup 6 0x11429f90ad026215a40a180a4808b02cc03682a101ce195c01280451afe4f242b4415b9a5a1fca0a1c5930ba102ce163806d02860b14017801b00aa02cc3c981af15d201b40a182c5005e02cc53a801b00aa1e4c2ef83890cae039c1339445038202e41e987e70fc61b4c3e6881f116a09fc170820b02b62c5c25186c32e5e50343a195af15ae1c84a7d833282b7050c3c982468167050c01280b3058e2292059c2c700da1e4c0a183d9004a0e2494e86571ac242bc45980e700aa24042ef82e103ce1fc43db8b9109461d3c0598b8302b653445cf40b382860094036879307b20e2494e86571ac242bc45980e70bbe0b840f38b912e5e1d1c36184a3044a02cc291878904861c842ea83de83cf01b43c9814307b200941c4929d0cae35843f9882901be0fcc02a80e703c609dc1338045054e089c0d789011586164c0f38aa7082a2a0a0f3c3f512da1e1c1ab41af87120f6409a93ff26c2032c0d783b121c5050e036814300da0984301806d03ce28f42e98b3c83cf01b40f38143828601b457c41e780da079c1638b7c83cf078c036838f0f2609dc0f38a9f07ba1a24a7982c507ea1ea432b8b3d2d52037c496809d00f61b0c38987b32be624620f3c06d288a1f84857827083af082429184f081d30dcc42e883727a60d2a049d6092b362fea03ac5ff14bd01b60368213014a01d425686110a2e1804074920680eb18441099207042601d4361806d014a024c0eb8569039e066c0f3875b03da14fa0f3c213012601b405280750d86075c2b481cf03ce066a0e7c5170bb60ffc0899449013609d425e859319ee073a0f6c20d079a180428b85db0f26079c13a83bd025a0b341b396090fde42bc41788b3041e0bdc2a5861883cf038430085170bb6164c14f88b3117242bc3e6960903ce041c096815300f60e1c39e81b5022a1d020ebc6010a2e176c3c996470fc622d430c859304ea1d6c1de853f03da04b203ac21300fe024c109806d014a01d42cf85db0c220b0c29f92070112147c14f88b90f9a041c71280e10136044c0cd40758a3e15a43008074818b03141438782825b1e545fd406d842604b4256861100da01e4097807f010e024c161853f0bee0b8c9038099041a0bb46f3412d81260b0c109853f0c2201b41718793240e00b4106812d04ea075c470819b0c021cd407085171ee21c741de823d011201fc2088c7d013508f6a6c962507da2fea096c2130a7e1844903820d05c600b4036812d013614747b887170dbe3dda096c571025e01fc2cc80891c0a49e4b9c406d8f2a01b4161809280db184410985690a7e511405c87e70f9a01b4256851728aa481a036c2130ad214fca2287e710fe01b48868c1c80db084c3088093048209d42b4853f288a1f9c40f87e1215e02e4036823d03360f940964241842615a429f94450fc622d43f3881f0172177c30882e100fe08f460e9207041a4d7a11ec1bf0da60a0c9034213858a024a0bac0bd069904468868c2c8127024c4448175012604442568079215a05d43ad8093066215a2088c23d02ea1d6c2ff80930c22044489480a50bb6164c856809b0a3a186445f885d05f2481a088c23d07d6024c2b4811104260ada088c5690bc2044404d42138bc2184404981750eb61bb428b80e3042508f611e809302ea1d6c2ff85df215a307428e9129014a1cf42c9852d0c3222d444690b30a9e1ad42638cf71a7508f60498569047a307428e80bb10e61a8a11ec517012605d43ad8569051e029437685df0c2221cc109c341015e559403f8599121a0224903420786ca0bc20cfc5ff06a104be361852306a610ec09784af00d60ed488c82072c9905d604982c88223147405d80e30681026e3ca8c1c8127026c0498079146e0e3c1718793166604441ee82c727365aa45b8886b17590446163809b152e2ccc0498079146e0e3c2ef82e30f2603545b8820d285e02e408887e504ea20c46bd8bad041e0d9c39a82411d39044604d8b3316e208340498079146e177c171942f01721f9c3f287e30f9a207c41888b505c22ee4361972f0e6a4dd49248ea11d3e096c30a81088137024c03c82e3013605d41ee82c72d52067c52b8a31144e02f410684131d0a16148e28110833f05d4327809a82eb0b1c049809b00f205d452b8a0f1b0a55e41554175a9e2084c13a40dd84ce371a04dc2c7012601e4171879301360374518838f27b653cc1fa87a905610376049807901ba295c68e8a1681bb026c1ee809305c61e4c1c793db29e60fd4b5487a901ba2b5c45d8b0281bb06f468e83cd18060acc5ae409b8126037404d82750006024c06e809b04ea03541c78d7b0b8a05d456b8b030272065611483671d4505d668e82ba81bb2ba4059cd610fde1f8cb8282ba8137177c1e68267013629d456b813901ba50ba04dc0451a3a2af2049c17501662dc404985f907ba0b8c05b8b33041a026c0a8928d0c9e441c4578a37018602142508de6813705d40598af116660b8c04983dd0bf202dc1068195013628da0cac0930f264f6c88383e7015e34ca0bad0ad012502ce04985f907ba0b8c05b80b302a24a3488388af04ea02bc06184a10c9e104c2c281751aa2044438e8b8304520b2a0baca270bbe05262cd8d8b28760a7a088c20d1176379c0428a4481670b8c04983dd0bf202dc0598275022205245188ae9165e180c2e9409b810a) (ReplayFast.packedGroup 6 0x3ee3ad80070046178430d88b50fc65174b239443145903b6012802302e22a9a075c023237e29d2045c0231a32022a06bc02500462abc0c18b8881170a3c52d4025804a022c075802300da2f5c6bb80b3917e2174a938b3c8137177c1b980230f71022e012809b06e6008c04540a781d6008c37c409b80360b1400d802501d6008c0408c2300f20b0c1e885df0bf2062404d86670a6635dc45a88b7216600243c68735025e42d460b8565022a169404391ad034a0d8c49a409b8036009407580230102308c03c82c3171206242cd812f182e021c5a69691013208347024025805e00940118a3d014e35dc45f885d0135029e017801b058a293a04dc969144d01b6162801a80ab0b0c00d402f8036008c12a401b80da029c04d80790312015400d802f05c6008c0808bc7152e035c16d811b0bea14cc9bb873519e101b604d80a7003601b413a859b00f217e488280af00aa008c28b84311665029e04d8055003600bc0118bb706e6022a04dc055013628dc003c0230eb6001a04dc0550046029c04d8045141251041638a28814f029c04d8023003601540178a37176e2a5c00385e1139e22d445f87e310ba10cc77c8d850a6e02bc08a8bbf175a1bb40b295651772166422a964b070e23c41af903e814f029c04dc0550166026c51b40b380aa006c017802303d62f0a053c055003600bc5e1828f152d01d60b286b680db53c40e34055803600bc011805501020f4403680750eb609d404b80a70cd25172053c5df00f2008c6bb88b51172038c85987cd045e1e342528ab4812f008c10a8ac280eb0f4401180810bbe01e468c883f158622d445c80e321661f3411784f5156901b600d85df00aa01e40368151220e09d4057814880db006c01783d10bbe015403680a70bbe01e40118d77062a22d40768c1680db006c01783d10046015404085df014e308a02ac02300da025c50780550eb651045184055812e01540368a0f003600bc011966d14b617fc03a8a31287e03eca214075812e242c02a8097003600bc011806d141e59b452d85f50bbe0fac12480b314be01d4642861d01f7142c36840b3803600bc1e882e3004614cc3ac885528ca218c20440978046001c163801b005e025c1e880fa812f006c0178023000e1d6c0f585ff012e015426283d10bbe01b455789c9184606ec2fa86ed10e6273c45a90b308ae1e343c7852b0b9e1ce439d88171abe1b1c60b86e10626235c37a86fe80ab006c01783d10bbe01b402a80cf04ea17fc02280a70165033e067802300aa283c52b80750345033e2f085dd157902ce0118aaf2dba30742f0826f086501b600d802f0bbe0f44036809b0166033c07dc5df014d033e0118a4f220e02bc4e7943b1b1502ce00d806d0136177c017802300aa295c03a851d0166242c07d406d803600bc01180cf00da296c0f593c314be244c0e3885d149e1c048568a30819f177c00d802f0046015413a85ff03d6296c61b851d0166193c61140b380460fac21340a78c020fac011842e803702cc57880b3014e033c00d8a7501cf008c50b8af900f251740408d190fc62c7c59188b50ca6241458b40cf8046001c3ad80a7016629d40738b1f019e17fc2ef8023027a2c741d98801122a363439a851f022a54b458b40e78046001c3ad80b30b2607ac1638244814f02cc053801b142e039c57c40eda16613d2073c02301022c7c2ef8079025e0c5458b40a78166008c003875b01ce2c7c05394f3163a2c3c28e83b31229039e01180070eb602cc3de88bf10ba3e34067c2c7161d026e011809a8167180c06780ed01ce02cc080875b04ea01540118a9716e2194c16c8bb88203195c0118a971a3228da073c0ed0166008c00382c701cd03b606780b301da04b408082750046195c51b8b7104da177c0a0851702522edc94983f102a6202c5d6412d819e02cc076875b02030c6c51b40ed804653cc44240e780462a5c07c8bb681af008c1348a96819f008c0598657178607ac040875b000e28da059c023075d029e0118de9000d02961f48248813744a4003407f875a49ca036c023215a001a02ac02300060404003404580460b1c003402381661e4c03682a1004a011414980a50136008c0cd802f028602cc28e806d05420094011819b005e0ffc0e785690656067c06c80d704e90116059806d054200941c68023033600bc1ff82c3022614fc2b48601288a02e428b87e7019e1f34098827501ae036486e80a68047145c30180b300da1e4c15080250046026c14985dd014a011402a82750eb6051429f812d017a039c2cf807f0d8603840ad960881cf02cc03682a1008a009402a8275028a04b41f8802301361d6c29f80bd0bba0e3430180cf0c3232742b488b902a604d43e690190369015602280b300aa050a022c0b30046026c2ee806d054200941c6865701ce04c40764023816601140118143858614fa011c045016601b41508025071a1e4c02a82750e661f7c0528217046a008c2cf807f0d86148c1458782804702cc03682a1004a1f7c05285db008a051409683f1071a180c0678619193a15a445c815307c217e409a87cd036a078403d802280ab02cc03682a1004a0e3402a8131816601b415087930b32164c03f823101490156059806d0542009430180cf0ad20634181812c808b02cc03682a1004a180c3c9865701ce01546b090af1166)) (q (ReplayFast.packedGroup 6 0x6dc9fd958500aa0182014c00704ea1f3c079800704ea1f0c0098161111600a400382750f9e1f0c00981610b1e222ca1883e3081a00e4050807700d606dc1b183e503ba42b42258529016a1ddc045c08b00ab000c02a40b58006029c10f887505b9029e0018c348117000c5da8bd5161a2fe46108b4b0452037c39e8ef480c3000c5da8b0d17f22d2c06f958a80ab5574592959b215e0f2c18540398266049c0304007807204d4003838d00aa4fd496290cf0b7a022c1ff959c8117015401c838d000e063409a8571019606ca01cc0070072500c01c8f350072022c2f980c500aa13843cb91bb18da171c2fe80b515f20fb45f28b7d017a029a062c039011617cc0038bd305862dcc27091bb15e6035c5e840a797d62f945f085e50699022e01c8007280600e42f984e10f2e0494636862f0b8e17f42858525016a1a5402a80c5011603ac07a852d0b2a033c07280a681d730c429680ea8117015406280390f2e049463685c70c5e149405a85fd0be613842b88387011603b407acb1f07da30c461b8b9f0bd205d2076c62f0a1603b2067cae9019e2c72076c52d01d61654a9740eb972216e461640c580aa00e43cb812518da171c3178525016a142c2f984e10189039e10680b281af1aa40fc40cf8bca09e2062cc1d17122c3c61186df0bd202f41ac40a797fe300c603842b0b2a3eb201cc00317e2001c1628038814b000c5b440398006001c03680a5014e015401c8b25174a044c61e827b01674434672935e8073000c01c40a78006001c0538113164a000c003806d014a0b0c1e8860701ea172c5c040a780060b0c61e800309f22e92052c00300da001c10280a52d5a2c948e386af060d02960018007040a01b459286070b96000c1618b2d06e2114204dc0031749025e2a189068117119434d830480b30f442f486df29f20e8424e40558586001a01cc0e51819001e01c941b000e2ea4017c0390ae200bc15f83dd26d24e3ca00918f071e049c1fa91bb058e14942fd402f807217cca0d800717ae13841e58039000e506c0178af88063000c01840398006001c018802580062fc2011c3a92a3d001e0038d5300062f2400380230c9e0b22011c0030046015400382e3038606241f190ad22521f0c0458793181a30f462180e30bd212f4288873d00b216f42e085c3004a058c0af865900c20c940f781d9078206a439680390efd0166296860507c6103402c81151b2620b441a91171072220428280971159009600180072252015401190ad18861cf42968c3d097a17a40718605181a0f8c2de81f52cea2da4012882d1b2604541d181d8812f15d42a9405980060f8c190840d015e04546c9882d106620d488b87cd1102141408180590aa5022e001808180ea101c621407580063032011c003000e0ff40b2944f218a0e1c16f85bd0b9217f403a855d00461d3c3b08243188614b439e85e5010246640c884f303ae04542148c350aae165422a84de81030e1ca2781652d29008e86285bd070e513c0b283fd004501d6001800700ea30f4aa18ba480f3000c6214075a18a16f4a279675070e059419096950649015600180070c9e30a2011c07506ba19d41d5919903bd001e00380550f2e46ec636862f01e6171c29280b50d2a2c7c58b826d00462c7202ac007001500964128849074a1052005c0031649001e005805500062f240058007004a01563cb91bb18da18bc2e385250169009630383d11a7200941b891c68017001c1e8800b005e46ec0798bc3177209b42ca8ed4805f0fb43038403005e02bc85582c88017000c5e48003000e0fb430381bd07a2009437587ef0fee310c29694cf187a17e400590ad1749002e133967f00160b9c0578054805f037c69c8ced0f26127a003c2e30ae2001c01783dd29e61e749b0918f071e1c74062402f800e1e5c8dd8c6d0c5e171c2fe8525016a00bc611850b0e7a01e45b58bb10d9a061a017c5250d2a02042f983e32156103408a802e810303cc5828b0716120c34011402f81e606f4186802f17662ebc0408bb0805f06f4611802f181e1cf4045402f8a5a06f401787ef0dd5022e057850b0a5a17942ca825f0aa63bec144889105221c7426387cd16923ba47828259020502062ca84bd0bd214b414440798dce3072003c06d07ba1e649cd80068037000c00d406d800630a202ac5e50e7a22341748d3b0552155a017c5e50e7a22348598d3b0aae131c35a402587d60cf437540238856165477d401b8f922e02005c81b0c25001e0018b25179221d45b48c0d01be0862001c02300060154005400380360b1401780250006008c54f8bd7147a178405989ce800700bc00180250046001c036966d00f21d6c13a80970ca65104b7e40798046166c2cc86e902ee1b42036c007004a008cb6d8a0f0b3616942ef83d104ea2ad4b19873502e501161c38080800f009403c80ce800701b40038045005e008c04585e101361d6c13a80d7000614cc43185f508ae32ec42a80a71461026e0118d19190a29140528a4e811700941e88a0f155e0dcc2ef80ec808b01b4022408182ca04ec09540458046011401780810eb609d406b945301f2039a040c0231a3232143368a4e808b00941e88aaf0bbe00bc50780eb28a6026c13a4007804602040458007008a321433681d081170204045860101f502060128023158602040f58007141d) (q (ReplayFast.packedGroup 6 0x3aa134c79d024908a60cf822901a509961328161079203ea132c3c5079e044a0cdc16d00b205c200dc01b0335098613f938b103106d607080e30369097e06a82451d11096e21484b8819f038c06742459a9609140a0414382860084546414d829a05c2127c6af069509260188d8502c1064625e841a81f3047c2cb849a80b3009402c807f0492093c12a80ed041a4d7c03f8249049e0954076820d079a207440d81911062215407c825b04be0bda12dc0ed041a131413b80d5017a096a02cc07f0492093c12a80ed041a016212fc39b29c1064640d88551042429403f8249049e0954076820d079a131413b80d5017a00b474e83870392064212dc54d0a963a7c96f8ea684ab5424a7787e7073a207c717424f80fe044c2f5824f10424294a17424f84ee01849af41f5879a07d40e94249817a09dc018807f027e0f341248061022617ac12781d30fce207c9af424f85e623bc9af4249827e0dc4052413f80620092099c133027e0dc40674245817a02e4080410f84ee043a121c2771a9602e455842418aaa08f6339804d2e6108e6436862a82c701b41f580c4823b04740b142098a92082211ac1032a12032a0c8c19f2a120642118c0ed017603aa117c16506e204ea113c2272052092c801422784b2094c7f842258b7e4bca110c5730aea3d9a0ccc3a92b49063e1108869090e34920c5c8cf031e062c0cc8f42831f37cc0c78dd6844321a4110848908e23902110ce3108fa413a10fc7490db507261f481c884370f7420e42198e925cc20a6c219013646ec0a68ae10f2e2a3408d82e3031218bc29280d5027239ec747814b0b3a4f7c572414da3761e5c1718189043617bc9bf93df0c5e171c292827502ae087c0bf8cf1237a053210fc0d5151a3d0c741859d28ed086e54682e30312052c5cf811b1e2e46ec2d18b908433026c306850d0c1a08648dd82e30312052c546811b1ae6035410d85a3173d086e4e98b8a84332a3408d82e303123c5c0a5805d013508563cd896a84270b14062420f81da008409641f787a64f6414241f58fce1f9440f8831049d07c69b0838307561e9a0e6c92d22ae470a0d7c109213e07320a8c0d3026606bc0428031027e046c1ba8f111bd65524b07410f9a9601be05c8abc80430b1c0108c7901b20544a2982bf058a032c03a809b018a07d41f7826728261aca010c2bf04ea001c0108152804f038c099402184ea001c209806f28d20b1c10782c507f20afc1ee88e30b7a07c4882928d2a460314250810f004e038c03981f500420292037c275000e0afc0fb806f02a507de20982bf00e901be13a815925160fe416281f70b7a44148cc806f0d32104c15f81f5014a02146ec420f882609d400383f907ba3bdc457928b0caa07da105c4ab0086113a104c48b2202217a102cfd10aea3ef2040c1150101000e001966e83f3000c44141f5800621d20f7c0031045018e001806283db000c21641eb80060c9a0f3c00322f90786001958483bf000cb5641dd8006598a0ebc0031c1d07460018eee839f000c4dc41c7800628520e0c003145d06d60018aee835f000c51a41a9800627fa0d2c0030b4d068e00185aa833f000c552419b80062f320c8c003180106360018a58830f000c6024183800629ca0bbc003163505d60018a4c82e7000c60d417180062dea0b6c00317c505960018a3a82c7000c5f4416180062f520adc0031485054e0018a608293000c506414580062e020a1c00315cd05060018b96827b000c5c3413b8006289209bc00316c904d60018b3a8267000c598413180062cb2096c00315a904ae0018b448253000c5a5411380062ab2081c003159104060018aba81f7000c54e40f980062b0207ac00316c103b60018a8081d7000c5ad40e580062d5206bc0031779034e0018a94819f000c5da40cb800630f2062c0031791030e0018b8e816b0f4c6b44019801a006406983208143028453b80bd14fd028605c80bb1651025e0018ac9181a2fc44608c42810317cca88407f800e09d4350807f00d900a600382750d42000c03f8029170e306c03080b28047001c13a944d0046512203fc00704ea1a84003827500520884014800704ea028409b88e10a66077490a93a9012e086c1d58049018601fc15e816100d602043b5858e8143000c59280032d5a0f2c05a879301421b04062808b23ad02d600180b4812f000c39a809705aa2e1a04bc00307961cd4b56800b0c12025c04d80a1187a1b0c05e85e9069a30d204bc003012e1e342f485cb172d03163b1838702da35ec1fd877f05be1d3205ac0972b3642bc429957516f64f0c5ce40a180065ab43c983bd0116026ca70809390a642bc02a408b80061cba03fd68b03624a140618160804f17e41da802700fe077a040c5f7026e14cc90a83b910f21f540d9816b076901de272933c80ab000c02a406180062e1cb4d8bd480ab024c59240398006230a014c2c700270b0c00183e303ba001c13a80290e9e1d8c0098d53289a059cb3a80d900aa0d8c03683cb0072481c5e48bf11886303474a873d059a20b417d811504710156003827500521d8c0098d5304fa5134b3a83e303ba56ccb4b918d064a0c842df85592682211c3c9806d0073000c5e4808117e1004e00382750d42001c13a80290ec61f0c1f181dd01e6004c01c83630ed6491c04540398006001c13a816101e6) (ReplayFast.packedGroup 6 0x115400441478012021c13b80310396062408d81471b92497c6d14147856a39ecade9222822f026c1bb8255019504460b2822f02e903a6259818f0011030e14b8008814f0974aed881b101d028e77285b31d39020607680fb041a0f3496a829d00f64fec114819f04660acc7fd401f80f6084c1f9850b022d00260538009182d00761fc860d2c0a53d4420879d058a091c92b4009803e002406180e901022ad43cd801d046a532c057811116ea58545ec80a3003e020455a80092c2a2f6429280c28223020405c8ab4803b007400480810bc62ad2051c6ed0146264200fc01f0012020455a811129ce54ac1638b8c8223020455a800901d22944a6f82c71455007e0408ab500122d3c061879b043d0026004801d81d22952004c01d0ae2002200ec01f018600740a38bdd042a04420a3c14701861e6c00f87e70f9a020455a93870c5e17c428582c70e6e515459a41478186085458b401d803e1f8485781e302220074b048bfe803b030c3cd83850ec61e0c0a3837d003a1a74162956e828f007c5f0411181861e6c0748bdd07b20e2c9cd8b5315f6060200fc0c30f3a007c9ef8008807709ac3c1401f81861e7417187e5111e03a401d8111003e020455a85ed00c6294452985250e7a09c429686d30aae10a4b9e401f803e030c1c282e301d202040a5803b028e0dd4788414782222d4c3f2888f02d22d42088c2e301d202040a580c30076007c163838500fa018c12180d51d0239f404c819d1b41007e00f8bff01861f9441887e1215e051c08882e502ae5824588415780fa00220a3cbff059a03a40408ab50e7a501c2bd8319143904460618c2b09f601f45899531185d007e0408ab517fe030c3ce82e30fca20c407484c500c6046c2bd873502221e2c2da800501d20b8c04085ef0012182cb98823d0482051c320801e82231f9c43f8081156a02ecb2f40e98186463c3cc838f19ba03a4061918f071e020416385250e3a4dd412180d51d0a3a44744825703cd03a63cc80c3231e0e3c1ec93ff048e0ec41fb82c70e3a085caa681e70f06503404e95e5062e0104aa840e587e2569a061c081156a030ca9587e7103e02e40f583d301ca07a410940c3858e030a053c0e9014e100c0048bb90c161e5c6b98c2d0222142caa180e3172209cc55a801318e2295458b86090b222d5a088d1a3014d03a600480a700fa03a40408ab5185a515c3f3887f02210206040800881d30b0c5c840818d42029a01dc115271e0c22004c17b156a002401d939317c100ee053817b156a00ec6a98b16807700ec52a8c330102305c1b9899d0f2600ec52a8c332e0e42bc42983ed014e05ec55a862f0a4a30b4144828a810300ec52a8c3302ae181c053817b156a0f442f9928d043604545ff83f106d20b34a988bc10fde1fc4417883d16ae0bdc1258336801300ec52a8c331862064460b83cb00122f8408f873d02d203a444a4009986600ec52a817b156a30c40c88c17079617942968597014e17cc1f0800905ae0e043438b17037a181cb8387ef111a42cc40b84bb0102045495a831d266a1cd43c8854f0da6131c616852509d502062cb828312bd00261f083cb0bca165c05385f317fe05641b68081162e4d9420680af022a06843ee800910f6223442b942b2c421e2c3c984e30a4a43fc616408197fe0db40ac80a70c0e020466b4191986600ec52a817b156a165c05385f300424a3410d8b17022a2ffc57d860707e233541b78b5682f700ec52a8c33014e05ec60b879b03222f841c58215162e055c5ab8181848e2ffc0c08f3e8323029c2f187e10fca42bc447816918620b94b308b1682f717b41eb803b14aa30cc05381fb02f62f8408d83730bc61f843f387e50fc642bc43f8831111e2154b838169162e18346b98c2d022202ec0c8965f0f160bec17f839b060e47ca0bdc3d702f630c4b1187e10fce1f943f190af103e223c42a970703aa2c5c39a878b051e2ffc35e8b9116ae02e41428377073a5382147c15906da1f6a0bdc5ed0376029c2f782930c1a18146b98c2d2c2a02ec25e87e10fce212443f852b02f606420fdca5503f62c5c52a828f10aa549c5ab428f814e18343f195091ae630b20fdc3d703f62d5a01dcc33051e0a7c60b80a70796138401d80070bde30b455a8c31053206ec29687eb0c0a3d3a14fc28f182e30cc0038ab505272c5c14983c907da029c3cb95a7185a17c4a7185c92b361fbc3f194cb2a5602bc4fa8b9085270f241f680a70a4a569c616428f98660a3c053918f0a160b1c29282c5000e090c13686a315690a3e053802107f22ad4163879d09f62e44b0693ff185a30c49c18be0851753845c8428987da13141e58403002609d403194d7215e214c202828386ee2d5a13ecd4b156e02e45c9418d8316018a08ec0d5048a052c08e416582ca0ddc1ba816082cb04a41b98134823b39ec001c00302920594091818c8007000c08e80fa8487090c543424f8062093c012427b87961012127c3ed049d09e699a97148027506c0094251889a3d64225423583960c24b0940918122026403584ae840f47f412888d4812f00c4081815304f201b404580971af2026c10382c30189081e081806d1af2026c103885510b21f8c3e694cb046a02bc3769565014e038c28a81070112471a13cc38f058a1614062957d014909c6b2390ed0d6909be07681350f8a)))) (q (q (ReplayFast.packedGroup 6 0x5a044308136817f03b41638131017204fca9581470fd6244c2f683d1003a0b1410d97032332009c75e406fa4be55940a54003800604fc171820d058e05340e04003827e0f441718213003a0b1c162806f2d563dc405f8de72a920264b078f0f000658ec9268f78816b02e405a40bf81fa02fc07680b5026102fe04281c1029202d6aed95792a5501be09f82e3003a0b1c2918717013201740378de6814303b408d813a80df5a449ba936d000637546828dd080bb0224043813a80734314a2781f12ab256ec2de91a90e3e559a00ec2c5058e01bc06a801d1a9600e402e8213017e1e6405a80a105061b7c359882110a213542948eb30e263ac41428eae817f25bc01c40a180ba00c416282c700de035400e8d4b007201741098799016a1b0ca0887350f0a0e140e8813f04ce352c05081fb01d902d6098814d02e2018c1c781f10b0a06540a240a1841a038202ed18f0072149c00e82c700de03546a581e900c653d416295bb2cea01743ce83f927fe053c293838f2aa100e6163801d00de03541628039017e1e7405080b5024603fc6a5819d01ba39bca5493590e4103fe05f80b50246028401c82c7003a01bc6a580d5058a1c74293819d013239bc9ab867d027102d605080bf058e00740378d4b01aa0b14079819d016a367a050c0bf058e00740378d4b01aa02846d182c701fe02fc9ac93570cfa049409cc79d00a21e12092d1bb013103fe05f80a100720b1c00e806f1a9603546d280ff02471e7416281252be503fe01c82c7003a01bc6a580d5058a09b473740bf80720b1c00e806f1a9603541628213017e00c4070ce8526ce4dac96a8e871d22094c6d140bf81da02fc09840dd833a352c38780fe807300e4163801d00de352c06a82c501e6067406e80b51b3e038407fc5111ce9038616380d50f3a100c38e85271cf2026402881891ce2141c73587851cee49ec1428e72816b06740798d4b01aa144473a871d0a4e02d473c40dd842600c409681d704dd02d61198e7680730b1c00e806f1a9603541628039014202d407080ff013203746d8870f049a03cc6d98da71b3e140c2338daa81ff007416282c700de03546a58039014202d429385111b5a57c41368e7481c31e7438e862e81bb02641418dac816b007401c806f058e352c16380d5052502863ce8125011100e61638031007201bc10980df003a352c06a82c52cb901be050803104260f74010801d058e0b14b54851101c601bc07983f30c123b24769873119da1c7405e8ed704b204c2050c0dd0f3a02d403182c7058a00849b49571003a144407180a11da6149c04340dd8f3a02d403182c726d20b140109571003a0374566964115b10376070829d166502d62f982a080df072caa18142803b0b1400e802101e6135c071812300c60b1c5ae8085014201bc0bb40a1852e4da2037c12300c6135c00e8b5d010a038c93a87f30f9a03fc0579369019500760918063058e035400e80a101d646ec0f4401d858e135c0918063016a1e7400e806f0272182424f859080df007416280f3058e035464b84d6803b0b1c26b812300c602d416294f5249a021406a80e31b4601bc00e87e70f9a0634083401d858e06ac546879d0246018cb1185e304fa2ddc9ef801c80df048c16282c709ae018c05a94f5249a0354042806f1b4502d60a0824502020f4c09f811b041a037405a415f81e63b22091c0cb09ae0b1c162879d053e035415380a101c6597453f82c701aa09a43ce82c500ba53d442094f102be0fe40388b592b7609d49ff8f3902ae2cdc0918e7e854f09a41628089054e53d4a7883f900e256ec13a959102ae37ba153cb1d09ae09a4304818f0e610a7e2f9802f053d0a86003829fa70e09d214ec189010a0a5e8e28db4852709a43ce838f231e1c7474787831d2209241198e8b26f2368a0f4c1890132021c6d141ad83d239520d5c3d707aa2a32049c92d26fa470a028c093035606b479a91bb00a108e64459386815308e47de8fd1046a3eba028c797051649e413a89370ed61dc436d80a900a208e2147c04304a108e611c8249050a3ea211ccfbb04723eb2145d3870b7e222c9bc8c7a840b182c2c586210b7e18aa054c2051e89024e1c38093071e01b2049c0a9012601d210fc39b280d02a6018821e8127100c0188265020606ec01280a506c6024c03d82cd07262164409885521661f8c42983e90c7635e4b0994cb1cce21143648121023202c4054825c8127100c052818907960e3410f80250392025c04941a388de068a004c48d00110a262478008850b122c004408981120022041c08300110a0e28d800885031224004427389260022138c59d001109ae241800884ab1204004424988fe0022123c47d0011090e23c8008847b11dc004423988ea002211ac473001108ce24b8008845f125400441d5892200220d0c1d5034105ee6a5817a840f1a2c1034221aa12092200cc3e30031087e201807e805f0a74017420b8ce2082a10dc52310c9085e1e287d0837f10440df421587aa0a020fdc1bb10dd07ae33888c483d312140044197a3d214cc0cb41e78b4600220eac2211ebe15e484541a19eae41bc2bb907a833b03840718acc8323182c11c4087810e00220c7c5150011063628a91bb0011060631891ce82f7043c5cc417583720614031415983620632000c001228a4cd426e914882af) (q (ReplayFast.packedGroup 6 0x18c16483ff019e036403d813d00c202cc0b9407b8042059405e885510b221ec3e680bf010a01ea06cd0b703e616f40ed87af1ff901ee06c807b020d03e604d80a5041a0092040c0210102016a066c0cd020503d61978014805f1a4c01740f38b024e6206bc8c50ac2005e31f80d7002e44d2076cfd31bee08cc00482551fb63ec422d8fbe81d73954123907081d33d346f0824b1ea1039607280e9049209ac72a40e99c8608cc83840e78ef61b6c14388c481cb396c844825520ed03860708e551c660a1472d40e181c24174119906281c30a24004908881bf037c7218e55046a38ca06fc0df20ba095482840df801208f483840db850209cc82e40d78c82111426140d39be609246f740a19bea02846f9403b8b7a16fc01d40cd823604fa055d0c7293654ac2c4405b80b61e5c0a9401f82a61e5c00f8a31003a293c1f6815300c64aac3f787e30a4a1bb405580cd29c502ae0a980630a4a17c450794cb0c5a02bc328401f803e1e4c02dc153099a018a00fc01f146e00742118a4e803f00745278a27078e09dc1f6815300c6149403e92ab0fde42bc3f188532a56538418381c9141e0d8c51e8a4505a6016c1f082d72c7223ac10080ab196a1eec20b8279234e1ebc00f40cf804e14a202cc05900f714440654059803a009c36180310206099406584bd0bd602ec14c87e70f9a21fc08484d300f6096a016c51102d9009e00e85270062148c013806d005a0b0c03f806302ca142c02c8859017b0e4c8e3809b0196039c012405980c61f3443f80bf010a042404d80bd019500b629380310a46009c03f806302ca01b40b1827b019621643e680c52a4a0292013c5270a46032c2938523005a009c02c810300620d8c13282990fc62154202838703b90166018850b025205cc08980d701760b0c06740278a4e148c0658527004e02ec0814027805a149c0188523004e035c06980eb00b204c206bc13d00b205ca069c5270062148c016802703360dc412f40278a4e00c4291850b004e0b0c0678113020203ec069962f29420be2067c03101ae05cc0b080cf0bd60d0206bc03104ca037c3e6810502c6036c42a87e30442038c06b40db81b61014b17813281bf1f9c42c822101b705b417c80d6804f00c428580eb026a03b42f583410586009a016c5270062148c0318165005a097c16180db1d12572c0688291233207340138ecc81b705440318231010a37ac926891a805b149c29186c3005a036c08180bb0195036e018839100c6099406d95cb014a03760428c5318a20a4414a828d0686354206dc50b0e3e3a6c9038103010a036c09f402d8a4e00c4291806301aa091408e871f005a3a6c74292070206045c0304029806200a206dc11b035d02fe098910d01d502dea29827501f257440b440b5816a02dc2bb85791df902de7628ec2816b3bfc78485751d8d02b673182851c75029e73082851c71028e71a82851cb902861428dec812729ec5688b3f16920f5c072408b9cb2398c1248e48800f001c13a4081806201fa039c0a9009a197a037c1dd0206032c0458d3e8073182c8a4402f84060cd447e401f88ca03a200ec01d0b5a000e16382130006099c04d400380de000c09f801d058e0b140178039003e0b1c04d82c5058e007409f82e30142000c017803900e601bc1e88213016a060c06f815e805f02840378003027e0b8c00e82c7058a028c00f802f00e75aac96a93e7043a4dd438f85232b7602240da8dc2805f0b1c109813f000601bc05083d105c60b143cc838f00e600bc04980b5010101ce9fd8ce100e606da017c50f0289007e109802f04ea0b8c2fc928d024e1c0c0b583dd016e0e3c00581fd04c6037caf9801f00d63ba47b882431dcd028e05082c50042161405181bb0452337a051c2c701360084050806f027e0f4410982c5014608a40cf83ef059a0d9c9c5967f101a2064413825d2bb603dc25340a38042084c0e882c7003a04fc17183d1042601bc05c827f10324e2c41090a52702061cb4885ed03a6073c40e8811104a028400187d3108a08b416882eb042a1b4c36e86d7037e18f404480a704561c9c06d838f014637fa050c06f000604fc1e88213003a0b1c09882670142078c01c820f025606ec05c82608143084c163813104ce01bc001813f07a20b8c162812d037a0fcc06f8799071e02841ee94f326c203d40fc873d108a2064416827f05fa02bc05c81151e0203b2050c13101da17b405c87d3182901be03780a480730fe401082c7058a00e2037c2c7027e006e106809a8007007400185f9251a0b1c00183dd027e0b8c00e85f9016e008410982c5022a006c09d81c1038e037c03780a10d8604bc3d180ad1dd5028601081c7037a0834109826707a20d8c47d838502b501be10980030042006c0e380df027604fc16381c1041a0f74171801d0bf202dc162809900ba03cc6db401b8006008409f82e3058a006c05687a307ba007410988af233a002c06f8db51d82064c76a401b80060074097879900ba026408a82c700060f7409f82e3003a17e405b802104260b1400d806f06ea0da49cd812a80370084171821306c60e1400583f301be07940aa801b1bcd01be6ff81ef01be03cc6dd40038f3204fc1e882e304260074163800301da04c409d80a1037617b413380b92a5607dc3f087e50da64e2c447812b028e01bc05f80f50e7a) (ReplayFast.packedGroup 6 0x20201bc03109ba03ca017ce5503aa393c63386ad19fe1c8c01b803109ba44bc70d80550ae2016400085d7021a160c0178de280ab09d49b185771bc500de63386ad19fe4514704855f0a7a44bc08680371ba2158c02c8020802f005c7d8402181ae1e9200bc22f0466420400b85631966139478380f71d6d005e119822f2102360467f80590002402c12c802100aa14cc2eb84dd002e1134007800d096100862af912f206a01dc75b80590ae2360467f803109ba175c2c085831fc23d8419a8203100e1f6490880f71e6e3c1c0268021064501060208e4704923982020c255046641ea017c723005d00b60508041051208cc7d64029805200b4846828920c1010602080a080cf05fc0ac40419fa200247d7403f81a608cc1358fba806749ec0dc401fa0723c2c1529092802b007c00a80b0803f007c02c806700d6023404d85bf008e02dc0544015803e01440c48033011e00fc00a80411e563ca479692cd050a3cba020c57100823e5c1048f9c80833e7c9668f98802b0144019803f0366023c1f28041003e15c40c48069243e161c966807300f201ec00a809d261a1ff48848fd10a92069200ac2ef0412095c8ae87fd10863e24059801480f701e47d78fad01de03d47c140799e323c5c1428f1280e701cc7908f25050a3c8a039cf6d1eea08247b940698e3a014404780728067009c04a401f80b2007c02e839f25c1007e021801f0cfe1a5c03d401f8c723dbc00f863900a23e6200fc20b0c723ef4019820b00b218e402180510ae20624330825700d25544a5781b30952068c03c88a30056234c00f80bc80d3198431c81a7013601e497080691e82081c7c24033841618e4021818920de02fc79881a701363d5403c84a925c201dc86180691d5241cc0199026817f18e4105906f04ae010c028811522ba55443fd9474817b40a47938ff122ba227c0d140b98df6201411b40b78eda163a019c033065a1afa059c32f06f102c600c804a815f01642ad40038516000a011c023000502b614780028157081400140a58472000a04dcc7b000500e601c8002812f0864001407d80fa000a048cc9b000502160c8800281030944001407f8482000a03dc181000501e6112800280eb31b40014071847e000a037d731000501b6b06800280cb4e1c0014061a7be000a02fd37f000501768e8800280b746ec00140598c16000a02ac5ef0005014e2928002809718bc00140478c56000a018c5f100050096001860b0c4e1db40cb40218c7e113a00fc68b2b91006e25a80c280331e5c001400b98aa31646324003800601b40188059003607841e5840510a642bc00581e300a9002e09f801b00b2006400580750026008404b4019827e006c1e5805900620784202885521661f8c4298839003206a400580750026040c010806f03765424b0994cb2a56526c863805b0096014c09080b10cc61ce413a86c9008e1d44055401b8062009400f800b0062016400d807f0206566c3f790af10a61a9c18392068037007c00d405983be007c0ee40478fc6584c0dd811900a60ce445686c900be1b8446d8724808b589ca65403dad5e44d2016c23300124192014c0ad1cb1008e073973a803f007400f4021820614c409f401f803e008401880130222040c04d80b902a6029409f80cd041a17b40fa401f8042008c00f829b04ea0ff4014802700e2055c04c805d1bdd00a6376801f0a7600a40c786c306a610ec04840298dda007c1fe82c32ab2357c04c805d1be1008e036801f053609d401080630026040c066813f00b2584c1b9808704e24dba010c0210586008400f829b000e040c01480af0176001c018806d0196058c13286ed2aca0314071818f004a00b408387cd10b2008a016c089014900a60b1801f00620a6c003826500da007c14d80070206532c3f1885500620094011c40b060e471a010c021003e00c414d800704ca040c01180b90135008ea6587e310aa1f9c40f85ed02c6009403680c5013610141ca833e8043011400fc003003300c4012806d00f2008400f801902a61efc05b91c68043007c036807503ba0b3403c805b0e7a047c10b401f806201fc081806d004a01e4052845906e2087a00cc031003201b403f801b8016093c00f401980da00940ef810303da01e422c91c68027354c018801b004e004c2fc90ad05da354c00c809900ba03e46f3401b8036354c00c8021013201740c78df08043004c00c802300420e441fe80290d8652ec8dc802d250a03240b7818a805b004c00c802300420e441fe80290d8652ec01681f31ffa03248ce402d8026354c00c802300420e441fe80290d8617e485682ed05920ae46a880a48053004c030928501b201942b74023802617e485682ed0042354c00d816501f23daa00dcd5301010066010807e8027008400c801b002617cc011401b8032008401440198032354c01840199aa6008400c806302ca006c1c880a5010a37ac04c91c5007a4b4c14886c30139006e031802102ca006400d802d1bd60214052402d8476511c464401b87fa00640318061014a0214023807b0036033c0168df080f70214629945304ea0ff40e180c1068a03740b781f31a9a24da00dd1c10036379a023c0a5010a031c0238de7019e37c400d802c80c308ec01e92d703e500666a9806107c6076419085f728c60064b0080cf1ffa0b0c07840618042))) (q (ReplayFast.packedGroup 5 0xc00c8015000e1e0c3c293990066006a003c015000602c413a8019000e014c1c7838d070e005c00d90a3226e4e642329363001a1dec325863f04461d3403680211fe600242bb8089014d00267f98009046603a200bc387002a000c05882750032001c0298563004a005c011844a802f1dec8a2838d001a0124026920902ae007c0178017046641cc8008f31204e1974502946c802f380c00b8dab00563912017cf3320063aac83c802b85ea2cdc05d8a78803f089c00f40258ac61dac33d84d911ce113403696a311ca02d40d0802504d6092429c40258342009471f80f71d51009602082330aee377200ac051003202c40298785002a010c9d84015800649e405440038032019402c805f000605ac02d8025002a44d4917864b0c7e00ec1c688de802b0054012800300b2016c1f2801900ca16fc015805f02ce01d403e801b09b200743c2838d0042006c99a8d50804b006438e804a802b000c00c807d00b6005431a804b015a1c7422980a88007006402d8003036e006402d80248043024c2218020804b0e3402c807500be02ac05281b10ebe00f2010cb3d15ae2a0c3e28b5c803f35f470140179b9a373c1248dca8013377c6ed82851bc1000600480170002091c12a90808003005c000800920d609cc0754017800200247218e4f048603aa004c00100121c747df826b1fb500260008e4301be039472a80090eee1dc47328fe1002e1c8c3488573266a5b84704804d0cd637442a582f50e7e23b447a8752802f3f84038857304e9002600080df01ca014c0f581748003000421480e10002005c00f8e4f0012420200bc719002d007e21480db0359005eb9380590096011c01880ec800300840008025002e44bc0178039207207fc02b80370106043420c9335009e0decbaf806f1e763aec2329363196649dc9cc86831eca3c2c00f8fe1066a042c04f80b8806f44bc81c803119fe4224139908509ba00dc7f0805526c609d42bb8f6480ab1a4c67f857100b2175c2c18f65066a080c40387d9115648441808f3b24f6425201cc02f004200040128cff2e4e44fc00696e10072137402e402f80420004831807d2e4d0086000802519fe3ec4007c56300b20084040800f001a44d4258863f0892156c03f40259b12355433882a2802f00047198e5b0ce21a6c00b94bd0899005e3388c6719fe5c9c89f800d089e00e426e8024800333fc35680171c66319c72a81d51c9e00bc732927b1ba201a401884dd006e44bc7f08e1b00aa15c402c80010bae04342c1815d1bc501a633d84d9089a003c0068563096202ba017ce5503aa393c6338cff005e3f8423580370d4a4e640109135001a) (q (ReplayFast.packedGroup 4 0x32000c02700060264000801d00a6142cb6e8045155d00060138053001a071438e871f000a1c5c000878b0006018c6f9827104ea001c00d914500160b0c004800f03320044200940f02f21732008c02700a61c7400d91451aa1003e0138053228a034403b94db00e219ec95988d0801703540bd80108013014c285800b002d001e0138053001a071438e871f000a1c5c000878b003a000c0318df304e209d40f3870f0a1644bc00480a3002a004406880d505220b0c7d5940f000e003c00bc0451505003e138827503ce0ddc35c88d1001e0e441428311012e38641528bc2802b0074001806302f6043c161800b06ee003c3328035099e10e41a4400f9c62384471b8e21049a38041879337114e0e42005ca8301762d72004d12f001e31946348c5500165914342865b0d6219ec46694db0ff608440084005800a002401440119b6236bc6238249050a36ac0078da8801b003400a80270e3a00b2006c003004e014c00a8063002e003422580110e3e0182008c2750ac609c401f8fd0801b0054026800d0022000c0298063004e05640c2817f02fa0d3c38f80590122021402385c3001d005e029802700061c6423681eb251e018403340158006009c04c4009801e022a003cc491896014c013800f228236f46e082851b7d000e02d80b10e3a) (ReplayFast.packedGroup 0 0xc804b004e014c0008003010e018a000c0010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37382 : (runProg 6 (evenMask 217) (s37382,get4 s37382 0) p37382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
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
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h62 h63 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R Z7532 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4706 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1604 u127 127),Z5675,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6796,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u8 Z148 8),Z3677,(R Z7798 u108 108),(R u8 Z148 8)⟩,⟨(R Z1117 u24 24),(R Z5083 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,Z6072,Z1827,Z1827⟩,⟨Z2574,(R Z6910 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3861,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨(R u39 Z1989 39),(R (R Z6332 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2869 120),Z7144,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z561,Z4330,Z561,Z561⟩,⟨(R u124 Z1443 124),Z5449,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2229,(R Z6636 u108 108),Z2229,Z2229⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,Z7585,(R u65 Z29 65)⟩,⟨(R Z932 u84 84),(R Z4945 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2461 u16 16),Z6829,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),Z3729,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,Z5128,Z1165,Z1165⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,(R (R Z4120 u63 63) u127 127),Z476,Z476⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2067,Z6408,Z2067,Z2067⟩,⟨(R u120 Z2887 120),Z7205,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4427,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z5494,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2255,Z6714,Z2255,Z2255⟩,⟨Z3318,(R (R Z7439 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R Z7705 u108 108),(R u65 Z64 65)⟩,⟨(R Z984 u84 84),Z4995,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1752,(R (R Z5842 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3765,Z281,Z281⟩,⟨Z1200,Z5173,Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z6228,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7053 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z503,(R (R Z4186 u63 63) u127 127),Z503,Z503⟩,⟨Z1386,(R Z5353 u84 84),Z1386,Z1386⟩,⟨Z2140,Z6512,Z2140,Z2140⟩,⟨(R u124 Z2975 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4515,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),Z5567,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7459 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R Z7753 u108 108),(R u1 Z103 1)⟩,⟨(R Z1014 u24 24),(R (R Z5050 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1801,Z6000,Z1801,Z1801⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3817,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1304,Z5212,Z1304,Z1304⟩,⟨Z1961,(R (R Z6298 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2757 u56 56),(R (R Z7081 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z542,(R Z4266 u84 84),Z542,Z542⟩,⟨Z1411,(R Z5398 u84 84),Z1411,Z1411⟩,⟨Z2180,(R Z6576 u108 108),Z2180,Z2180⟩,⟨(R u124 Z3034 124),(R Z7378 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z722,Z4595,Z722,Z722⟩,⟨(R u93 Z1532 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6773,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R (R Z7481 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7546 u108 108),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4907,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u16 16),Z5693,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6801,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3684,(R Z7818 u108 108),(R u8 Z160 8)⟩,⟨(R Z1121 u24 24),Z5093,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,Z6084,Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3874,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1344,Z5261,Z1344,Z1344⟩,⟨(R u39 Z2002 39),(R (R Z6342 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7156 u108 108),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z565,Z4342,Z565,Z565⟩,⟨Z1451,(R (R Z5463 u63 63) u127 127),Z1451,Z1451⟩,⟨(R Z2236 u108 108),Z6656,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7599,(R u1 Z36 1)⟩,⟨Z941,Z4952,Z941,Z941⟩,⟨Z1712,(R (R Z5746 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u108 108),Z6838,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z5139,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1857,Z6172,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R Z7002 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,⟨Z1364,(R Z5318 u84 84),Z1364,Z1364⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6424 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z7238,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4436,Z594,Z594⟩,⟨(R u93 Z1484 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u60 60),Z6721,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,(R (R Z7444 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7722,(R u65 Z68 65)⟩,⟨Z991,Z5005,Z991,Z991⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6855,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3774,Z291,Z291⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5186 u63 63) u127 127),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1936,Z6252,Z1936,Z1936⟩,⟨(R u49 Z2688 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z507,Z4198,Z507,Z507⟩,⟨Z1393,(R Z5364 u84 84),Z1393,Z1393⟩,⟨Z2151,Z6528,Z2151,Z2151⟩,⟨(R u124 Z2988 124),Z7311,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4549 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R (R Z7463 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7770,(R u65 Z117 65)⟩,⟨Z1065,Z5061,Z1065,Z1065⟩,⟨(R Z1814 u103 103),Z6016,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6882,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3835,Z340,Z340⟩,⟨Z1316,(R (R Z5221 u63 63) u127 127),Z1316,Z1316⟩,⟨Z1969,(R (R Z6309 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R Z7088 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z546,(R Z4280 u84 84),Z546,Z546⟩,⟨Z1416,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1416,Z1416⟩,⟨(R Z2185 u108 108),Z6592,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4603,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z5633,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6780 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3456,(R (R Z7486 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,Z7552,(R u65 Z21 65)⟩,⟨Z906,Z4928,Z906,Z906⟩,⟨(R u88 Z1637 88),Z5710,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2435,Z6808,Z2435,Z2435⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3712,(R Z7831 u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1133 88),Z5108,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1835,(R (R Z6110 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6349,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2878 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z573,(R (R Z4366 u63 63) u127 127),Z573,Z573⟩,⟨(R Z1460 u84 84),(R (R Z5472 u63 63) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2240 u108 108),Z6672,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7420 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7611,(R u1 Z40 1)⟩,⟨Z953,(R (R Z4965 u63 63) u127 127),Z953,Z953⟩,⟨Z1733,(R (R Z5773 u63 63) u127 127),Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u108 108),Z6842,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z249 8),Z3756,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u88 Z1175 88),Z5148,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1866 u108 108),Z6196,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7010,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z495,Z4147,Z495,Z495⟩,⟨Z1370,(R Z5335 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2090 45),Z6440,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2934 113),(R Z7258 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4452,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6725,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R (R Z7448 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7736,Z88⟩,⟨Z998,Z5014,Z998,Z998⟩,⟨Z1763,(R (R Z5970 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6862,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3797,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1261 29),(R Z5197 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,⟨Z2731,(R (R Z7073 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z511,Z4211,Z511,Z511⟩,⟨Z1401,(R Z5375 u84 84),Z1401,Z1401⟩,⟨Z2158,(R Z6544 u108 108),Z2158,Z2158⟩,⟨Z3019,Z7326,Z3019,Z3019⟩⟩,⟨⟨(R Z695 u16 16),Z4555,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5598,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2323 109),Z6759,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R Z7777 u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z5067,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6032,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6890,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3847,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,(R (R Z5234 u63 63) u127 127),Z1322,Z1322⟩,⟨Z1974,(R (R Z6316 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2787,Z7099,Z2787,Z2787⟩⟩,⟨⟨Z551,(R (R (R Z4310 u63 63) u84 84) u127 127),Z551,Z551⟩,⟨Z1424,(R (R Z5430 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2189,(R Z6604 u108 108),Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z768,Z4652,Z768,Z768⟩,⟨(R u29 Z1565 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7581 u108 108),(R u65 Z25 65)⟩,⟨Z927,(R Z4939 u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5718,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6812,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3718,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z1840,Z6128,Z1840,Z1840⟩,⟨(R u113 Z2603 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z4082,Z465,Z465⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨Z2041,(R Z6376 u108 108),Z2041,Z2041⟩,⟨(R u120 Z2883 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z580,(R (R Z4418 u63 63) u127 127),Z580,Z580⟩,⟨(R u29 Z1471 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,Z6696,Z2247,Z2247⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7435 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7618,(R u1 Z44 1)⟩,⟨Z979,Z4981,Z979,Z979⟩,⟨Z1737,Z5802,Z1737,Z1737⟩,⟨(R u49 Z2499 49),Z6846,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3761,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1180 88),Z5159,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1870 u108 108),Z6212,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7021 u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,⟨Z1382,(R Z5345 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z6496,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),(R Z7277 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4493,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2308 45),Z6735,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3335,(R (R Z7453 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7747,(R u1 Z92 1)⟩,⟨Z1005,Z5037,Z1005,Z1005⟩,⟨(R u39 Z1783 39),Z5980,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2522,(R Z6868 u108 108),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,Z6289,Z1949,Z1949⟩,⟨Z2744,(R (R Z7077 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z522,(R (R Z4252 u63 63) u127 127),Z522,Z522⟩,⟨Z1407,(R Z5383 u84 84),Z1407,Z1407⟩,⟨Z2162,Z6560,Z2162,Z2162⟩,⟨(R Z3025 u63 63),Z7369,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4572,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z5608,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6766,Z2329,Z2329⟩,⟨Z3427,(R (R (R Z7473 u16 16) u80 80) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7784,Z139⟩,⟨Z1102,(R Z5075 u84 84),Z1102,Z1102⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6895,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3854,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1329,(R (R Z5246 u63 63) u127 127),Z1329,Z1329⟩,⟨(R u39 Z1980 39),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2817 120),Z7122,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z557,Z4319,Z557,Z557⟩,⟨(R Z1437 u60 60),Z5437,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2209,Z6620,Z2209,Z2209⟩,⟨(R u124 Z3096 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4672 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5658,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,Z7498,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7533,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4707 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5679 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6797,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z157,Z3679,(R Z7802 u108 108),Z157⟩,⟨(R Z1118 u24 24),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,(R Z6074 u108 108),Z1828,Z1828⟩,⟨Z2575,(R (R Z6917 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3866,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1336,(R (R Z5257 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u39 Z1996 39),(R (R Z6334 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7146,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z562,Z4331,Z562,Z562⟩,⟨Z1445,(R (R Z5453 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2230,(R Z6640 u108 108),Z2230,Z2230⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7413 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,Z7587,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R Z4946 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6831,Z2469,Z2469⟩⟩,⟨⟨Z218,Z3730,Z218,Z218⟩,⟨Z1166,Z5131,Z1166,Z1166⟩,⟨Z1851,Z6152,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6960,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,⟨Z1359,(R (R Z5302 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u120 Z2068 120),Z6412,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2895 49),(R Z7208 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4432,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1478 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2257,(R (R Z6716 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3319,(R (R Z7440 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7711,(R u65 Z65 65)⟩,⟨(R Z985 u84 84),Z4997,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1753,(R (R Z5846 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3767,Z282,Z282⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5177 u63 63) u127 127),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1920 u103 103),(R (R Z6234 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7059,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z504,(R (R Z4187 u63 63) u127 127),Z504,Z504⟩,⟨Z1388,(R Z5354 u84 84),Z1388,Z1388⟩,⟨Z2144,Z6516,Z2144,Z2144⟩,⟨(R u124 Z2976 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4516,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z5571 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6743,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7460 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7754,(R u1 Z104 1)⟩,⟨(R Z1015 u24 24),(R Z5057 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1811,(R Z6004 u108 108),Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z6873,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3818,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z1962,(R (R Z6300 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z7082,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z543,(R Z4267 u84 84),Z543,Z543⟩,⟨Z1413,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1413,Z1413⟩,⟨Z2182,Z6580,Z2182,Z2182⟩,⟨(R u124 Z3035 124),(R Z7382 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u93 Z1534 93),Z5620,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z6774,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R (R Z7482 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7547 u108 108),(R u1 Z18 1)⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5697 u63 63) u127 127),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2409 109),Z6803,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z165,Z3707,(R Z7821 u108 108),Z165⟩,⟨(R u88 Z1122 88),Z5096,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1832,Z6088,Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,Z5262,Z1346,Z1346⟩,⟨Z2030,(R (R Z6344 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2874 120),Z7158,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z567,Z4346,Z567,Z567⟩,⟨(R u124 Z1452 124),Z5464,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2237 u108 108),Z6660,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3169 62),(R (R Z7417 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7604,(R u1 Z37 1)⟩,⟨Z942,Z4956,Z942,Z942⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,⟨(R (R Z2484 u80 80) u108 108),Z6839,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z5141,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1860,Z6180,Z1860,Z1860⟩,⟨Z2626,Z7003,Z2626,Z2626⟩⟩,⟨⟨Z489,Z4138,Z489,Z489⟩,⟨Z1365,(R Z5320 u84 84),Z1365,Z1365⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7239,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z599,Z4448,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2267 u60 60),Z6722,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3324,(R (R Z7445 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7733,(R u65 Z69 65)⟩,⟨Z992,Z5006,Z992,Z992⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z6856 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨Z1254,(R Z5193 u84 84),Z1254,Z1254⟩,⟨Z1937,Z6256,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z508,Z4203,Z508,Z508⟩,⟨Z1394,(R Z5368 u84 84),Z1394,Z1394⟩,⟨Z2152,Z6536,Z2152,Z2152⟩,⟨Z2992,(R Z7313 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z671,(R (R Z4550 u63 63) u127 127),Z671,Z671⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5589,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2320 109),Z6755,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,(R (R Z7464 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7771,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z5062,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z6020,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6884,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3841,Z343,Z343⟩,⟨Z1317,Z5224,Z1317,Z1317⟩,⟨Z1971,(R (R Z6310 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2773 120),Z7089,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z547,(R Z4288 u84 84),Z547,Z547⟩,⟨Z1418,Z5420,Z1418,Z1418⟩,⟨(R Z2186 u108 108),Z6596,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,(R (R Z7487 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,Z7554,(R u65 Z22 65)⟩,⟨Z907,Z4930,Z907,Z907⟩,⟨(R u88 Z1643 88),Z5711,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2441,Z6809,Z2441,Z2441⟩⟩,⟨⟨(R Z189 u72 72),Z3713,Z7833,(R Z189 u72 72)⟩,⟨(R u88 Z1134 88),Z5109,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1836,(R (R Z6112 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1350,Z5270,Z1350,Z1350⟩,⟨(R u39 Z2035 39),Z6360,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z574,(R (R Z4367 u63 63) u127 127),Z574,Z574⟩,⟨(R u29 Z1468 29),Z5474,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z6676,Z2243,Z2243⟩,⟨Z3264,(R (R Z7421 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R Z7612 u108 108),(R u1 Z41 1)⟩,⟨Z959,Z4967,Z959,Z959⟩,⟨Z1734,(R (R Z5778 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3758,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u88 Z1177 88),Z5150,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1867,Z6200,Z1867,Z1867⟩,⟨(R Z2651 u56 56),Z7011,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,⟨Z1374,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨(R u109 Z2110 109),Z6444,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z7259,Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4466 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6727,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7450 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z7740,(R u1 Z89 1)⟩,⟨Z999,Z5015,Z999,Z999⟩,⟨Z1765,(R (R Z5972 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6863 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1266 29),(R Z5201 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1946,Z6280,Z1946,Z1946⟩,⟨Z2734,(R (R Z7074 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4219,Z512,Z512⟩,⟨Z1404,(R Z5376 u84 84),Z1404,Z1404⟩,⟨Z2159,Z6548,Z2159,Z2159⟩,⟨(R (R Z3020 u60 60) u63 63),Z7352,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z696,Z4556,Z696,Z696⟩,⟨(R u29 Z1508 29),Z5599,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6761,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3410,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R Z7779 u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z5068,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,Z6036,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6891,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3848,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨Z1975,(R (R Z6318 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u39 Z2803 39),Z7101,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z554,(R (R (R Z4311 u63 63) u84 84) u127 127),Z554,Z554⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨Z2197,Z6608,Z2197,Z2197⟩,⟨(R u124 Z3089 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4655,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5653,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3464,(R Z7494 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7582,(R u65 Z26 65)⟩,⟨Z929,(R Z4940 u84 84),Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2458 u16 16),Z6813,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3719,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1146,Z5121,Z1146,Z1146⟩,⟨Z1845,Z6132,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z4086,Z471,Z471⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R u8 Z2043 8),Z6388,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z581,(R (R Z4419 u63 63) u127 127),Z581,Z581⟩,⟨(R u29 Z1473 29),Z5488,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,Z6704,Z2249,Z2249⟩,⟨(R u124 Z3309 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7620,(R u1 Z45 1)⟩,⟨Z980,Z4986,Z980,Z980⟩,⟨Z1749,(R (R Z5806 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z6847,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3762,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1181 88),Z5160,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7022,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z500,Z4164,Z500,Z500⟩,⟨Z1383,(R Z5347 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2964 62),Z7278,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4496,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5553,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6737,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3337,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R Z7748 u108 108),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z5041 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1789,Z5988,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3813,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,(R (R Z6293 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u62 Z2751 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z531,(R Z4254 u84 84),Z531,Z531⟩,⟨Z1408,(R Z5385 u84 84),Z1408,Z1408⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨(R u124 Z3028 124),(R Z7370 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4587 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z5610,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R (R Z7474 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7785,Z141⟩,⟨Z1113,(R Z5077 u84 84),Z1113,Z1113⟩,⟨Z1824,Z6060,Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3855,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1330,Z5248,Z1330,Z1330⟩,⟨(R u39 Z1983 39),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2820 120),(R Z7130 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z558,Z4320,Z558,Z558⟩,⟨(R Z1439 u60 60),Z5438,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2210,Z6624,Z2210,Z2210⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7408 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z776,(R (R Z4691 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2381 u126 126),(R (R Z6792 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3489,Z7500,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7537,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5688,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6799 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3680,Z7803,(R u8 Z158 8)⟩,⟨(R Z1119 u24 24),Z5089,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,(R Z6076 u108 108),Z1829,Z1829⟩,⟨(R u49 Z2576 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3868,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u39 Z1999 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2871 120),(R Z7152 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z563,Z4332,Z563,Z563⟩,⟨(R u124 Z1446 124),Z5457,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2232,(R Z6644 u108 108),Z2232,Z2232⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z7590 u108 108),(R u65 Z32 65)⟩,⟨Z934,(R Z4947 u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6833,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z1854,Z6156,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6984,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,(R Z4126 u84 84),Z483,Z483⟩,⟨Z1360,(R (R Z5306 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z6416,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2902 49),Z7209,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4434,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1480 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2260,Z6717,Z2260,Z2260⟩,⟨Z3320,(R (R Z7442 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7717 u108 108),(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R (R Z5001 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,(R (R Z5856 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6853,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3769,Z283,Z283⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5178,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1924,(R (R Z6236 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z7061 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,(R (R Z4188 u63 63) u127 127),Z505,Z505⟩,⟨Z1390,(R Z5358 u84 84),Z1390,Z1390⟩,⟨Z2146,Z6520,Z2146,Z2146⟩,⟨(R u124 Z2986 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7758,(R u65 Z115 65)⟩,⟨Z1042,Z5058,Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z6008,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6875,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3823,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1309,Z5216,Z1309,Z1309⟩,⟨Z1963,(R (R Z6305 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u120 Z2764 120),Z7084,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z544,(R Z4274 u84 84),Z544,Z544⟩,⟨Z1414,(R Z5403 u84 84),Z1414,Z1414⟩,⟨(R Z2183 u108 108),Z6584,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3051 u127 127),Z7383,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4599,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z5624 u63 63) u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6778,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3454,(R (R Z7484 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R Z7550 u108 108),(R u65 Z19 65)⟩,⟨Z894,Z4916,Z894,Z894⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5701 u63 63) u127 127),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2412 109),Z6805,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z176,Z3708,(R Z7822 u108 108),Z176⟩,⟨(R u88 Z1124 88),(R (R Z5101 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1833,Z6092,Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨(R u39 Z2031 39),(R (R Z6346 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7173 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z568,Z4351,Z568,Z568⟩,⟨(R u124 Z1455 124),Z5466,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2238 u108 108),Z6664,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7418 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R Z7605 u108 108),(R u1 Z38 1)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨Z1729,(R (R Z5760 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2485 u80 80),Z6840,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨(R Z1172 u24 24),Z5143,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,Z6184,Z1863,Z1863⟩,⟨Z2628,Z7008,Z2628,Z2628⟩⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,⟨Z1368,(R Z5322 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7241 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2268 u60 60),Z6723,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3325,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R Z7734 u108 108),(R u65 Z70 65)⟩,⟨Z993,Z5007,Z993,Z993⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3794,Z293,Z293⟩,⟨(R u29 Z1255 29),(R Z5194 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z6260,Z1940,Z1940⟩,⟨(R u113 Z2719 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨Z1395,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1395,Z1395⟩,⟨Z2156,Z6540,Z2156,Z2156⟩,⟨(R Z2997 u126 126),Z7314,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4551 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5593,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R Z6757 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R Z7466 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7775,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z5064,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z6024,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3842,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1318,Z5229,Z1318,Z1318⟩,⟨Z1972,(R (R Z6312 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 Z2776 120),Z7093,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z548,(R Z4292 u84 84),Z548,Z548⟩,⟨Z1419,Z5422,Z1419,Z1419⟩,⟨Z2187,Z6600,Z2187,Z2187⟩,⟨(R u124 Z3083 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z750,(R (R Z4619 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1556 29),Z5638,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3460,(R (R Z7488 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7556,(R u65 Z23 65)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨(R u88 Z1650 88),Z5712,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2452,Z6810,Z2452,Z2452⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3715,Z7834,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1135 88),Z5110,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1837,Z6116,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6366,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z575,(R (R Z4368 u63 63) u127 127),Z575,Z575⟩,⟨(R u29 Z1469 29),Z5475,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2244,Z6680,Z2244,Z2244⟩,⟨(R u62 Z3280 62),(R (R Z7422 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R Z7613 u108 108),(R u1 Z42 1)⟩,⟨Z960,Z4974,Z960,Z960⟩,⟨Z1735,(R (R Z5782 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6844,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3759,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u88 Z1178 88),(R (R Z5156 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1868 u108 108),Z6204,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2652 u60 60),Z7015,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,⟨Z1380,(R Z5342 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z6445,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z7264,Z2946,Z2946⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4467 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R Z7451 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7741 u108 108),(R u1 Z90 1)⟩,⟨Z1003,(R (R Z5020 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z5976,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),(R Z6864 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3800,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1267 29),(R Z5203 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1947,Z6284,Z1947,Z1947⟩,⟨(R u62 Z2742 62),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z518,Z4227,Z518,Z518⟩,⟨Z1405,(R Z5377 u84 84),Z1405,Z1405⟩,⟨Z2160,Z6552,Z2160,Z2160⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7363 u108 108),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z714,Z4564,Z714,Z714⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5603,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2326 109),Z6763,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z7781 u108 108),(R u65 Z129 65)⟩,⟨Z1091,(R (R Z5072 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1821,(R (R Z6042 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6893,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3850,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z5240,Z1327,Z1327⟩,⟨Z1976,(R (R Z6320 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u39 Z2806 39),Z7104,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z555,(R (R (R Z4312 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨Z2198,Z6612,Z2198,Z2198⟩,⟨(R u124 Z3091 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4656,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5654,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z7495,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3530,Z7583,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R Z4942 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5724 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2459 u16 16),Z6815,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z194,Z3721,Z194,Z194⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6948,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,(R (R Z4117 u63 63) u127 127),Z472,Z472⟩,⟨Z1356,(R (R Z5284 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u8 Z2045 8),Z6392,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z585,(R (R Z4420 u63 63) u127 127),Z585,Z585⟩,⟨(R u29 Z1474 29),Z5489,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,Z6708,Z2251,Z2251⟩,⟨(R u120 Z3310 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z7622,(R u65 Z62 65)⟩,⟨Z981,(R (R Z4990 u63 63) u127 127),Z981,Z981⟩,⟨Z1750,(R (R Z5810 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1184 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6220,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2660 120),(R (R Z7038 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z501,Z4168,Z501,Z501⟩,⟨Z1384,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨Z2136,Z6504,Z2136,Z2136⟩,⟨(R u62 Z2965 62),(R (R Z7294 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4511 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5554,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6738,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7455 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R Z7749 u108 108),(R u1 Z101 1)⟩,⟨(R Z1010 u24 24),Z5042,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3814,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1292 93),Z5210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,(R (R Z6296 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u62 Z2752 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z536,(R Z4258 u84 84),Z536,Z536⟩,⟨Z1409,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1409,Z1409⟩,⟨Z2171,Z6568,Z2171,Z2171⟩,⟨(R u124 Z3029 124),Z7376,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4588 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z5611,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z7477 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3674,Z7795,(R u8 Z146 8)⟩,⟨Z1114,(R Z5078 u84 84),Z1114,Z1114⟩,⟨Z1825,Z6064,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6906,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3856,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1332,Z5249,Z1332,Z1332⟩,⟨(R u39 Z1984 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7138 u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z559,Z4322,Z559,Z559⟩,⟨Z1440,(R (R Z5442 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2211,Z6628,Z2211,Z2211⟩,⟨(R u124 Z3100 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4692 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5666,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6793,Z2382,Z2382⟩,⟨Z3493,Z7516,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3503,Z7538,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4906,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u24 24),(R (R Z5692 u63 63) u127 127),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2395 45),Z6800,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3682,Z7816,(R u8 Z159 8)⟩,⟨Z1120,Z5092,Z1120,Z1120⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3873,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨(R u39 Z2001 39),(R (R Z6341 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2872 120),(R Z7153 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R u124 Z1449 124),Z5459,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2235,(R Z6652 u108 108),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R Z7598 u108 108),(R u65 Z34 65)⟩,⟨Z936,(R (R (R Z4951 u63 63) u84 84) u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5742 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u108 108),Z6834,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z6994 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,(R Z4128 u84 84),Z486,Z486⟩,⟨Z1362,(R Z5317 u84 84),Z1362,Z1362⟩,⟨(R u120 Z2073 120),Z6420,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2916 u61 61),Z7218,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z593,Z4435,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z5516,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2265 u60 60),Z6718,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3321,(R (R Z7443 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7718,(R u65 Z67 65)⟩,⟨Z988,Z5002,Z988,Z988⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6854,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3773,Z290,Z290⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5182 u63 63) u127 127),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1930,Z6240,Z1930,Z1930⟩,⟨(R u49 Z2687 49),Z7066,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z506,Z4194,Z506,Z506⟩,⟨Z1391,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1391,Z1391⟩,⟨Z2150,Z6524,Z2150,Z2150⟩,⟨(R u124 Z2987 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6747,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3361,(R (R Z7462 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7769 u108 108),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z5060,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z6012,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z6880,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3830,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1310,Z5217,Z1310,Z1310⟩,⟨Z1968,(R (R Z6308 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2770,Z7086,Z2770,Z2770⟩⟩,⟨⟨Z545,(R Z4276 u84 84),Z545,Z545⟩,⟨Z1415,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1415,Z1415⟩,⟨(R Z2184 u108 108),Z6588,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3079 124),Z7386,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4602,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨(R u45 Z2336 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,(R (R Z7485 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3509,(R Z7551 u108 108),(R u65 Z20 65)⟩,⟨Z901,(R (R Z4920 u63 63) u127 127),Z901,Z901⟩,⟨(R (R Z1632 u16 16) u24 24),Z5708,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),Z6807,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z182,Z3710,(R Z7829 u108 108),Z182⟩,⟨(R u88 Z1132 88),Z5105,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1834,Z6108,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R (R Z5267 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u39 Z2032 39),(R (R Z6348 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7188 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z569,(R (R Z4365 u63 63) u127 127),Z569,Z569⟩,⟨(R u124 Z1458 124),Z5468,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2239 u108 108),Z6668,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7419 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7606,(R u1 Z39 1)⟩,⟨Z944,Z4961,Z944,Z944⟩,⟨Z1730,Z5768,Z1730,Z1730⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6841 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R Z1173 u24 24),(R (R Z5147 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1865 u108 108),Z6192,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7009 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z492,Z4142,Z492,Z492⟩,⟨Z1369,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z6436,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),Z7242,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4451,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),(R Z6724 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,(R (R Z7447 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7735,(R u65 Z71 65)⟩,⟨Z997,(R (R Z5011 u63 63) u127 127),Z997,Z997⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6858,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3795,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1260 29),(R Z5196 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1943,(R Z6268 u108 108),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,Z4206,Z510,Z510⟩,⟨Z1396,(R Z5373 u84 84),Z1396,Z1396⟩,⟨Z2157,(R Z6542 u108 108),Z2157,Z2157⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4552 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6758,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,(R (R Z7467 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7776 u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6887,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3843,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨Z1973,(R (R Z6314 u16 16) u80 80),Z1973,Z1973⟩,⟨(R Z2785 u126 126),Z7096,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z550,(R Z4296 u84 84),Z550,Z550⟩,⟨Z1421,Z5425,Z1421,Z1421⟩,⟨(R Z2188 u108 108),(R Z6601 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3085 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z767,(R (R Z4620 u63 63) u127 127),Z767,Z767⟩,⟨(R u29 Z1564 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7580,(R u65 Z24 65)⟩,⟨Z926,(R (R Z4936 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1655 u80 80),(R (R Z5716 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2456,(R Z6811 u108 108),Z2456,Z2456⟩⟩,⟨⟨(R Z191 u84 84),Z3716,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1137 88),(R (R Z5114 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1838,Z6120,Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,(R Z4058 u84 84),Z460,Z460⟩,⟨Z1353,(R (R Z5276 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6368,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z579,Z4384,Z579,Z579⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,Z6692,Z2246,Z2246⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R Z7617 u108 108),(R u1 Z43 1)⟩,⟨Z962,(R (R Z4978 u63 63) u127 127),Z962,Z962⟩,⟨Z1736,(R (R Z5801 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6845,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3760,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u88 Z1179 88),Z5158,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1869 u108 108),(R Z6208 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7017 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,⟨Z1381,(R Z5343 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z6448,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2952 62),(R Z7273 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4468 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6734,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z7452 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7742,(R u1 Z91 1)⟩,⟨Z1004,(R (R Z5028 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u39 Z1782 39),Z5977,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2521 113),(R Z6867 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3810,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,⟨(R u62 Z2743 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z519,(R (R Z4251 u63 63) u127 127),Z519,Z519⟩,⟨Z1406,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1406,Z1406⟩,⟨Z2161,Z6556,Z2161,Z2161⟩,⟨(R Z3023 u60 60),Z7364,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z715,Z4568,Z715,Z715⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5607 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2328 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7782,(R u65 Z130 65)⟩,⟨Z1095,(R Z5073 u84 84),Z1095,Z1095⟩,⟨Z1822,(R (R Z6044 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6894 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3852,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨(R u39 Z1978 39),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7120,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z556,Z4314,Z556,Z556⟩,⟨Z1430,Z5434,Z1430,Z1430⟩,⟨Z2199,Z6616,Z2199,Z2199⟩,⟨(R u124 Z3093 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4671 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5656,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z7584,(R u65 Z28 65)⟩,⟨(R Z931 u84 84),(R Z4943 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2460 u16 16),Z6817,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3726,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z5126 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1848,Z6140,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R Z6952 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,(R (R Z4119 u63 63) u127 127),Z475,Z475⟩,⟨Z1357,(R (R Z5297 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u8 Z2048 8),Z6396,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7201 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4422,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,Z6713,Z2253,Z2253⟩,⟨Z3317,(R (R Z7438 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R Z7698 u108 108),(R u65 Z63 65)⟩,⟨(R Z983 u84 84),Z4992,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1751,Z5838,Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R Z6849 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2662 124),Z7040,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4172,Z502,Z502⟩,⟨Z1385,(R Z5352 u84 84),Z1385,Z1385⟩,⟨Z2138,(R Z6508 u108 108),Z2138,Z2138⟩,⟨(R Z2970 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4512 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R Z6741 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7456 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R Z7750 u108 108),(R u1 Z102 1)⟩,⟨(R Z1011 u24 24),(R (R Z5046 u63 63) u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3816,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1293 93),Z5211,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R (R Z6297 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u62 Z2754 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z539,(R Z4262 u84 84),Z539,Z539⟩,⟨Z1410,(R Z5397 u84 84),Z1410,Z1410⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨(R u124 Z3033 124),(R Z7377 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4594,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6772 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,(R (R Z7478 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3675,(R Z7797 u108 108),(R u8 Z147 8)⟩,⟨(R Z1116 u24 24),(R Z5079 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z6068,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6908,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3857,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1333,Z5251,Z1333,Z1333⟩,⟨(R u39 Z1987 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2867 120),Z7143,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z560,Z4327,Z560,Z560⟩,⟨Z1442,Z5443,Z1442,Z1442⟩,⟨Z2212,(R Z6632 u108 108),Z2212,Z2212⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7410 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4705 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6795,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,Z7521,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37382 ok37382)
