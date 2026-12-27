import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651596) (lf 1130494775330652172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 8560027915313891016712) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 882796791798988838) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 1474612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 1130494776001740822) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269854576788) (lf 792710504929165324) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056519836713138) (lf 127550328799302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 9371864810638310735902) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1130511270421233712) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 8560081965106489327636) (lf 16980353229) (lf 16980353229)) (lf 141304359002353)) (node (node (lf 11611185285) (lf 138550679928886) (lf 11611185285) (lf 11611185285)) (node (lf 12953559225) (lf 118757658394704) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 7969741127546529169444) (lf 1892455) (lf 1892455)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1098963530625744908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 7969876220142187741192) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 1153029268558086192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 112163608428616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 140747891458070) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917878962176150) (lf 1044912086343876620) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975162455) (lf 140753326932038) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5972877321) (lf 100067101294636) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 1130538758212337712) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 9003056024455457079316) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 12282290311) (lf 131956428636256) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 1071975468972752984) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 1153018272636338212) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 105563719991326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 972862741193359374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1107960283043332104) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1153029269094957112) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 138553498501216) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 1062939682415673380) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 738668409583337486) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 8707908156658962727000) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606860) (lf 109962840309806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 140754334187576) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 7231916392896497319958) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 15637733513) (lf 1130493675550572552) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 140754334613612) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 9076680879959936892964) (lf 1925227) (lf 1925227)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 1409068) (lf 11208351879) (lf 11208351879)) (node (lf 12953460911) (lf 1130504671472320532) (lf 12953460911) (lf 12953460911)) (node (lf 16443400389) (lf 8559955859918876213260) (lf 16443400389) (lf 16443400389)) (node (lf 132507057856689) (lf 1044942872669372484) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3557007381) (lf 105563585773596) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 91269867634726) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 9076861011850404134926) (lf 2056395) (lf 2056395)) (lf 9445872513900345131196)) (node (node (lf 12953313437) (lf 9298077846437966217268) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 140754334285892) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1107967979624726550) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 1044936280432214152) (lf 1130531058946473992) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 6051198663690790535176) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 140748494864420) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 882790748511567884) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132727140421) (lf 8560036922513145774088) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298226494919463764140) (lf 140748629000230) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217674763) (lf 109963377180726) (lf 42334217674763) (lf 42334217674763)) (node (lf 64325255864341) (lf 1130511268676403222) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 7231952416195958210572) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 135247849717830) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782210711) (lf 9372026940224896368670) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 138000521101360) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1153022669609173012) (lf 6510338135) (lf 6510338135)) (lf 141304358904001)) (node (node (lf 99517413499013) (lf 9371864829330008408128) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559281) (lf 129752774836304) (lf 17248559281) (lf 17248559281)) (node (lf 7047274535) (lf 9076545771971115532324) (lf 7047274535) (lf 7047274535)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 140747891376140) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 74772159971336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 140749300088880) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046286980775231620) (lf 138551887888456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 792723704772952100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 8560262104693537964044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 1062968266563715152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5973155861) (lf 109962706092076) (lf 5973155861) (lf 5973155861)) (node (lf 8389107765) (lf 1130511270958104632) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 1062977065811017832) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282160193960349040712) (lf 7969822192339821985828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1062934733740933134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271053890756684) (lf 9002983960264349253640) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856716849) (lf 1107986671322316856) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1098968479434702884) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 9002749776382260445198) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 9076861061328427384936) (lf 2089211) (lf 2089211))) (node (node (lf 121506572181645) (lf 7896026217641687826484) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 138001863278660) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 828744799506333718) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 12416491657) (lf 1130500272620437512) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 140754334629998) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 1044925280483328036) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 1188989884648439812) (lf 105564793733166) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174686381) (lf 137998641971220) (lf 16174686381) (lf 16174686381)) (node (lf 14832836757) (lf 6125057699778824273932) (lf 14832836757) (lf 14832836757)) (node (lf 1085498367919587504) (lf 1044942872669454404) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 1044926383417786406) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 6125057704176870785044) (lf 8389402717) (lf 8389402717)) (lf 2089087)) (node (node (lf 12886196380) (lf 138550545711156) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 138003205521478) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 9076843001849941131286) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 11745468587) (lf 1130534357481406472) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 8559955857719852957704) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 8781695104366632828964) (lf 139104127639725) (lf 139104127639725)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 85221547048972) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 792708306576998408) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 9076861025044543668262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270128132100) (lf 139650191573046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 1130531059885998102) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 882782498147827724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1071975465952673862) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386419851410) (lf 95669054717996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 1130531061630828592) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1153029266679037972) (lf 6376054815) (lf 6376054815)) (lf 141304224555201)) (node (node (lf 1324087980348203014) (lf 9372081002112122585152) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1459208065542299652) (lf 134150821412944) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7986798663) (lf 792723699068698660) (lf 7986798663) (lf 7986798663)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 1130494775464869902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15973728458) (lf 1098953083654291464) (lf 15973728458) (lf 15973728458)) (node (lf 16040943791) (lf 1153040263674527792) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215988393071165446) (lf 1671244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339772698647) (lf 90170355925028) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 6051198666989325418510) (lf 6510288969) (lf 6510288969)) (node (lf 140204310192311) (lf 140751984590928) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 112161729380396) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 1130522266074546232) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 7969732112650693017622) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 12416508069) (lf 1130480481410842632) (lf 12416508069) (lf 12416508069)) (node (lf 1468220762355195910) (lf 1130537662458789992) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132506789404873) (lf 9002839860469435924516) (lf 132506789404873) (lf 132506789404873)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 95669054717996) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 140754333843470) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990867) (lf 9076842994153359736840) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 1062950674377605176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 9297870667660967264284) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 140754334023716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810587) (lf 1153018271159943182) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 9076897092324469669996) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 9371765743541136310324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 1130531062973005892) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 9076680872263355498518) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 15637881009) (lf 1130511267736879112) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 5460866824533992112136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1107975676206039076) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 1130531059751780372) (lf 3691421747) (lf 3691421747)) (node (lf 16443482309) (lf 738667309400621068) (lf 16443482309) (lf 16443482309)) (node (lf 1990771) (lf 1107993268392165444) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 95668115193886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 1071947981182058534) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 738671708118220820) (lf 8389369885) (lf 8389369885)) (lf 141304358953199)) (node (node (lf 15033958556) (lf 109963377180726) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 138004547862598) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1153052356557783062) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 15772016811) (lf 1130538755527983112) (lf 15772016811) (lf 15772016811)) (node (lf 127557845983368) (lf 675614715594063880) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057823917) (lf 9076861023945032040484) (lf 132507057823917) (lf 132507057823917)) (lf 3342697)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1062934733606715404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 8560117987306438590472) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567834670) (lf 8707691961886615994416) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 1130534358420930582) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415255) (lf 1044912086343794700) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 1099005860212703302) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675913) (lf 8855247897879028072492) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 1130534360165761072) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 140747421040660) (lf 17114603743) (lf 17114603743)) (lf 1157564759124213952)) (node (node (lf 10847144912193109417990) (lf 138551887888456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758963909) (lf 1044953871208480856) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 8707655926492527198244) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 94568603549726) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 1130511268139532302) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973728398) (lf 1044909887320621064) (lf 15973728398) (lf 15973728398)) (node (lf 17114718383) (lf 1153052358302613552) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 1753174) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161703) (lf 1044925280483049499) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509769) (lf 6493992582353198022670) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280234678) (lf 140753326932048) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1071957876786708536) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 1153011674626949142) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 11879637129) (lf 1130484879457419272) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 1099008061853302892) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 882795692287361060) (lf 16175145189) (lf 16175145189)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 109962706092076) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154988) (lf 747682760227078164) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16309182611) (lf 9003083039456151584776) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 9076861034940148318264) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161436819) (lf 95667980976156) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 882796796832153638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 78070694854670) (lf 1826971) (lf 1826971)) (lf 114852565098911132447113276)) (node (node (lf 12819095703) (lf 8855337974269622157364) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 1130534361507938372) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1107967979624644630) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 1044936280432230564) (lf 137997836746760) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 630578719991365640) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1062939679261327396) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))) (node (node (node (lf 11476770955) (lf 100067638165556) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 1130538756333289492) (lf 16308936883) (lf 16308936883)) (node (lf 990910679371776148) (lf 8781388846397831544844) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662515) (lf 1153049061109858372) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 105563719991326) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 140754334040102) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 7231916391796985692180) (lf 15101304989) (lf 15101304989)) (lf 9445881521099734106302)) (node (node (lf 1315106069726666756) (lf 117659958689846) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1441187619047669808) (lf 135250333057094) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 59926672416805) (lf 698140415009931276) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679563) (lf 1153003977105915912) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 1153018272770555942) (lf 139104127590605) (lf 139104127590605)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3277175) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 792718755963994124) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 8781388844198808289288) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 1153029267886997542) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 792718756635082774) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 792710505600253964) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 129749620490310) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 117658348077086) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 96767425691696) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 1153018271562596372) (lf 14832738461) (lf 14832738461)) (lf 141304359002337)) (node (node (lf 15369347237) (lf 109964048269376) (lf 15369347237) (lf 15369347237)) (node (lf 12953526449) (lf 138003205521488) (lf 12953526449) (lf 12953526449)) (node (lf 7449944167) (lf 8560036937906308562980) (lf 7449944167) (lf 7449944167)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 86871887822876) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1130537656284774412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 8560172030501967134728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 96762392526896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918820095354028164) (lf 117661166649416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 140754333909014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1062926485121794060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 140753863868486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155863) (lf 7527172396562072010796) (lf 5973155863) (lf 5973155863)) (node (lf 8389140541) (lf 140749300785200) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 1153049057888632852) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 15503646887) (lf 138554572243056) (lf 15503646887) (lf 15503646887)) (node (lf 15369609413) (lf 1130537661385048152) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365787996326) (lf 7231952429390097743908) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3178821))) (node (node (node (lf 1105927) (lf 109961766567966) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1130522263255973902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 140746615816200) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 101160439038008) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 1966192) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1130533259848810532) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 7969732108252646506510) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 9076843038133824847960) (lf 1024123) (lf 1024123))) (node (node (lf 10537312397) (lf 9371846805035894243374) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 107762541969476) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 9076590800270807924758) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 12416589989) (lf 747682759421771784) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 1130537662861443182) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 1153029267752779812) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 16174686383) (lf 882790749048438804) (lf 16174686383) (lf 16174686383)) (node (lf 14161584277) (lf 7231799293808627335180) (lf 14161584277) (lf 14161584277)) (node (lf 141303419347121) (lf 1098986069003124804) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339626131) (lf 7527172387765978988572) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 137999850012710) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 675621313334919188) (lf 1663131) (lf 1663131)) (lf 9445872513900345000124)) (node (node (lf 15100797085) (lf 8855401024664405458996) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 10402529350) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 140747555340310) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 3154485291) (lf 1062934733338279944) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 666607516339306504) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 8560262117887677497380) (lf 132507057873101) (lf 132507057873101)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 1130511268005314572) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1153012773199069192) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 972868784883367974) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143932933) (lf 131953610063926) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987297813) (lf 85222218055702) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 828739302619283468) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407238955302964) (lf 17180524614) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 972874286937866288) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 882786895523250196) (lf 8523620447) (lf 8523620447)) (lf 141304358772929)) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 138004547862608) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986864231) (lf 1153012775078117412) (lf 7986864231) (lf 7986864231)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 140754333827084) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 972852292208869384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 1062946276331094064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 1130500274499485732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8707836057283482812428) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 1071975465952673872) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155849) (lf 9298059827641410191404) (lf 5973155849) (lf 5973155849)) (node (lf 4094009373) (lf 138001057890360) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 6789140491931134230550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326211)) (node (node (lf 127005338427527) (lf 129752774959212) (lf 127005338427527) (lf 127005338427527)) (node (lf 56630687899719) (lf 1130533264412213352) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353597059760200) (lf 8560118002699601379364) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 1294366) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 1071941932995690510) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756680) (lf 9076770936559321677832) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 140749836959800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 1130537657895387172) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 9076536752677232869390) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1153055660595642472) (lf 2056435) (lf 2056435))) (node (node (lf 8117414155484147122316) (lf 8264961099116549947444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 972885282054144068) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 828744800177422358) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 15637880997) (lf 828747552714588168) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 1130538762775740532) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 1062939679261245476) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 13490004103) (lf 109962840309806) (lf 13490004103) (lf 13490004103)) (node (lf 132504104607917) (lf 85222083919892) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443449541) (lf 6493992581253686394892) (lf 16443449541) (lf 16443449541)) (node (lf 1153054011731837104) (lf 1062957271447371844) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312389) (lf 139648446742556) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 1130531060959739942) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 6493992585651732906004) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902398014)) (node (node (lf 15033680028) (lf 7527136373262611120182) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 127553751547974) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1153049058022850582) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 11611234443) (lf 1098963530357309448) (lf 11611234443) (lf 11611234443)) (node (lf 127557845983428) (lf 1153002877594271752) (lf 127557845983428) (lf 127557845983428)) (node (lf 130307900154029) (lf 9076843009546522525732) (lf 130307900154029) (lf 130307900154029)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 972862741059141644) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1153018270757289992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324271) (lf 7231952435987167510576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049483) (lf 109964048269376) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 1062934734277804054) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 7969876222341210996748) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 1098997064119550022) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 7379508371979579588652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 1062946279485440048) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 81369229738004) (lf 8523603999) (lf 8523603999)) (lf 141303419248833)) (node (node (lf 1324114369164197927) (lf 117661166649416) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11953940561512800755716) (lf 138005084799056) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7986798631) (lf 792723699739787300) (lf 7986798631) (lf 7986798631)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 97318524477583) (lf 792718756098211854) (lf 97318524477583) (lf 97318524477583)) (node (lf 14899822734) (lf 1107960283043250184) (lf 14899822734) (lf 14899822734)) (node (lf 17114718439) (lf 1153049059767681072) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215997189164187654) (lf 138552156323916) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424767508519) (lf 137999715713060) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977352) (lf 1153002877996924942) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 135805189939383) (lf 1099005860212703312) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 123156845821996) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 1130531062167699512) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 8560027923010472411158) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 11208532105) (lf 698136016694919176) (lf 11208532105) (lf 11208532105)) (node (lf 1468229558448218118) (lf 1130538761970434152) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16175145191) (lf 9076626836764408348708) (lf 16175145191) (lf 16175145191)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 98967589650476) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 1130485979774369812) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1153049057083326472) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1071957873766563896) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 792724804284579878) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9076626824669780443150) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 1153056760375722092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 8855301945472603127860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 1062957274601717828) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1153029266813255702) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 15637815433) (lf 85221278531592) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 140748494782500) (lf 68727060930667) (lf 68727060930667)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 1425454) (lf 1006739467) (lf 1006739467)) (node (lf 11289920813158069854226) (lf 1062934734143586324) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14832672917) (lf 738667310071709708) (lf 14832672917) (lf 14832672917)) (node (lf 7986913395) (lf 140750642348100) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 100066161770526) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1130534359494672422) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843421) (lf 8560027921910960783380) (lf 1843421) (lf 1843421)) (lf 141304358953183)) (node (node (lf 1351717) (lf 9298077847537477845046) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 130852286480454) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1153055655092715542) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 1053937981860438154) (lf 140747891343368) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044953874296242312) (lf 675614716265152520) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091597) (lf 1153051257985663012) (lf 139104396091597) (lf 139104396091597)) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1130533258238197772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1153022668803866632) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 9076626843361478115376) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093893) (lf 1572928) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 1130537656955863062) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1062926485121712140) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1108013059601662022) (lf 2023543) (lf 2023543))) (node (node (lf 3825393685) (lf 98967589650476) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 1098975076504469552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1044916484390387732) (lf 15101321375) (lf 15101321375)) (lf 1157564758318907584)) (node (node (lf 12282355879) (lf 139651399532616) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 1130531064315183192) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 8781442902787499622436) (lf 15638257831) (lf 15638257831)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 95668115193886) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 85221681184782) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 1062924286098538504) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 882806687403638840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480971) (lf 138552827412566) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 1044925283906158628) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 6789140487533087719438) (lf 15101272265) (lf 15101272265)) (node (lf 1112522164304265398) (lf 140753461166160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 7896026214343152943150) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1130534360702631992) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 6494001593950499291158) (lf 17248821469) (lf 17248821469)) (lf 3211529)) (node (node (lf 15637815463) (lf 698140414741495816) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453701) (lf 1130537662727225452) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 7969876235535350530084) (lf 15638241481) (lf 15638241481)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 112161729380396) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 1130494775867523092) (lf 11879702701) (lf 11879702701)) (node (lf 14564352197) (lf 1153056753664835592) (lf 14564352197) (lf 14564352197)) (node (lf 132507192074417) (lf 1153055657374416952) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 7527091322972686172188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1130511269750145062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 140747018387470) (lf 1728715) (lf 1728715)) (lf 141304224719085)) (node (node (lf 14966579351) (lf 109963242962996) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1098986071620747332) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 140747555258390) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 1044931881714614408) (lf 972862740790706184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 7969624018563054534664) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 1071946878650286116) (lf 62129722466349) (lf 62129722466349)) (lf 3490145))) (node (node (node (lf 13624254603) (lf 105565196386356) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 140747891441684) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854691476) (lf 9076536751577721241612) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880275) (lf 9076861041537218084932) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 9298023791147809767454) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 828759098861748272) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 792714902975676436) (lf 1810637) (lf 1810637)) (lf 9445881521099733975230)) (node (node (lf 1315106070263537668) (lf 9298122883533751631926) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1441187618913452080) (lf 138005219033158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 7231871364596804927524) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 59926672416781) (lf 738675560435449868) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 6493992579054663139336) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 828753596270444582) (lf 139104127590573) (lf 139104127590573)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1130500272888872972) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 747672309632122888) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 91264834388006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 24740957888523) (lf 139650057355316) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 1130500273559961622) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7969786150348663422988) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415221) (lf 130849266335814) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 9371909846634584522782) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 138000521019440) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 828743700665794580) (lf 16980353181) (lf 16980353181)) (lf 141304359002305)) (node (node (lf 12148056197) (lf 9371846814931498893376) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 127553751547984) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986815079) (lf 8707610890496253411364) (lf 7986815079) (lf 7986815079)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1107970729880502284) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9002893888271801679880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 972874282441424944) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891447050372) (lf 131954818023496) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 747687708499165220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 1098955282677628940) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13798700558169410289718) (lf 140753998102598) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825377289) (lf 8265042159511796252716) (lf 3825377289) (lf 3825377289)) (node (lf 4094074925) (lf 140754334122032) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 9076861015148939018260) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 15503515783) (lf 139654083887216) (lf 15503515783) (lf 15503515783)) (node (lf 13758931077) (lf 1130538760896692312) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 828752496087728164) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 112160789856286) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1044920335231418382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513262256791060552) (lf 8560262102494514708488) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856913489) (lf 972878680487936056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745353871) (lf 138554572243056) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 1071946881670430756) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 8560027918612425900046) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 1153049062452035672) (lf 1040507) (lf 1040507))) (node (node (lf 12684861581) (lf 138550143057966) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 138001863196740) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1153018271696814102) (lf 942181) (lf 942181)) (lf 3195149)) (node (node (lf 11879620745) (lf 1130494775062216712) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874311) (lf 1108016360619688046) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 90165322760228) (lf 16040960235) (lf 16040960235)) (lf 3211601))) (node (node (node (lf 747680011046158471) (lf 139649520484396) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 132504104607919) (lf 1130511268542185492) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832836805) (lf 675616914617319436) (lf 14832836805) (lf 14832836805)) (node (lf 141303419314353) (lf 140750642266180) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537312403) (lf 112160655638556) (lf 10537312403) (lf 10537312403)) (node (lf 3825655861) (lf 972868789379727398) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 8559964871516177481748) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513899808129212)) (node (node (lf 15101075615) (lf 9298239976024551850036) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 16844980294) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 9076770944255903072278) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 7181017131) (lf 1130533257969762312) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 666607517010395144) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 8707836070477622345764) (lf 132507057873069) (lf 132507057873069)) (lf 3260771)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 85221546967052) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7231916385199915925512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 140748629082150) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1490998) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 137998776188950) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65427317907527) (lf 8707691942095406694412) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980549875) (lf 1044953867785797702) (lf 16980549875) (lf 16980549875))) (node (node (lf 819742003734659206) (lf 139648580960286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 1130522265537675312) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 882786896194338836) (lf 6510338079) (lf 6510338079)) (lf 141304224686305)) (node (node (lf 1026919682631049348) (lf 138551351017536) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 130852286480464) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 6789194542823244169252) (lf 7449927751) (lf 7449927751)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 738675560569667598) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681615) (lf 1044909887320539144) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 140749300170800) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 123158993305676) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 882795697320525860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 1153040261258608652) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 1098997064119550032) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056277933637652) (lf 9371846803936382615596) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107757) (lf 101165472284728) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 738672806958759958) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 1035927981531652230) (lf 138004682096667) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47833655336967) (lf 1071984265065775208) (lf 47833655336967) (lf 47833655336967)) (node (lf 1621357445551800392) (lf 8707691955289546227748) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 138549069316126) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 1130534357884059662) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1153040260990173192) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 972878680488017976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 1130538757407031332) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1153011674090078222) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1153056760107286632) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1130522266879852612) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1153022669743390742) (lf 1990885) (lf 1990885)) (lf 3211535)) (node (node (lf 15637717129) (lf 1130504670667014152) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 140754334679156) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1071946878650204196) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 13490004101) (lf 112161863598126) (lf 13490004101) (lf 13490004101)) (node (lf 16174817457) (lf 1130522263658627092) (lf 16174817457) (lf 16174817457)) (node (lf 14564237461) (lf 6789140486433576091660) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731804336) (lf 1071964470836330564) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147990677) (lf 94568603549726) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 1062940781927301158) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 6789140490831622602772) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102)) (node (node (lf 123158188507292) (lf 105565330604086) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 138004279394374) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 9076861016248450646038) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 15772000427) (lf 1130537656016338952) (lf 15772000427) (lf 15772000427)) (node (lf 118760746287240) (lf 6051207670890045292552) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091621) (lf 1153049058962374692) (lf 139104396091621) (lf 139104396091621)) (lf 3260777)))) (node (node (node (node (lf 80273610948740) (lf 3539325) (lf 80273610948740) (lf 80273610948740)) (node (lf 130304812884133) (lf 1044920335097200652) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 828737102924939272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 828759093157494832) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093899) (lf 112163071557696) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 1130533258909286422) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 76971183226892) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 1108004263508508742) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870386419851398) (lf 7527082324569524437036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 1130533260654116912) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 972858889278636052) (lf 15101321431) (lf 15101321431)) (lf 1157564759124345056)) (node (node (lf 1324114368627269638) (lf 131954818023496) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1459221259681832964) (lf 138005219033168) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 6912794663) (lf 7969786163542802956324) (lf 6912794663) (lf 6912794663)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 1130500273023090702) (lf 131403519221927) (lf 131403519221927)) (node (lf 15973564558) (lf 140746615734280) (lf 15973564558) (lf 15973564558)) (node (lf 140203773452463) (lf 9076861030542101807152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861578) (lf 139651667968076) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 65424767508503) (lf 90170356006948) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 6051207674188580175886) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365782) (lf 140753058463824) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286299) (lf 131952938975276) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 1062950677531951160) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 8781388851895389683734) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3547567)) (node (node (lf 15637733541) (lf 1130481580922486792) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504451858438) (lf 140754334580840) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257865) (lf 1153022670682914852) (lf 15638257865) (lf 15638257865)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 100067101294636) (lf 4764917767) (lf 4764917767)) (node (lf 1369155862660497452) (lf 738675560972320788) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16309215443) (lf 9076861008551869251592) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 1107986671322398776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1130500274633703462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 882783597659455502) (lf 1827019) (lf 1827019)) (lf 14020088513050675216444)) (node (node (lf 10551960982613777399822) (lf 105565196386356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 1130533261996294212) (lf 4228243487) (lf 4228243487)) (node (lf 133056612319460) (lf 82468741365782) (lf 133056612319460) (lf 133056612319460)) (lf 3391773)) (node (node (lf 15637880969) (lf 137997836664840) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 6493884492663606050824) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 972867685371740196) (lf 68726792478765) (lf 68726792478765)) (lf 3375457))) (node (node (node (lf 5033271307) (lf 138550143057966) (lf 5033271307) (lf 5033271307)) (node (lf 12282405043) (lf 1130534358286712852) (lf 12282405043) (lf 12282405043)) (node (lf 16443285653) (lf 7969732107153134878732) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 8560262135479863541828) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 9297978755151535980574) (lf 2080563219) (lf 2080563219)) (node (lf 516157) (lf 1130537658029604902) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 8560036929110215540756) (lf 15101305037) (lf 15101305037)) (lf 141304358887647)) (node (node (lf 1315079681447600132) (lf 9371864823832450269238) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1441187619047702584) (lf 138004682096710) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1153056754604359702) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 1417261) (lf 140754333794312) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8559964864919107715080) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 6789194543922755797030) (lf 139104396091565) (lf 139104396091565)) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1071941932861472780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 882780298453483528) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735787) (lf 882802288686039088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 138551351017536) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 1107970730551590934) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 140746884169740) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260759) (lf 140753058463814) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972877333) (lf 9297969755648862617644) (lf 5972877333) (lf 5972877333)) (node (lf 4362575925) (lf 1130537658700693552) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 140747421122580) (lf 1827031) (lf 1827031)) (lf 1157563658807279808)) (node (node (lf 11745419399) (lf 9372081006510169096264) (lf 11745419399) (lf 11745419399)) (node (lf 15369576645) (lf 1062968269717995608) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 9002803831672416895012) (lf 16577847527) (lf 16577847527)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 137998239318030) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 1071931485487497224) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8707746009480191049784) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 131956428636256) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 1044925281758674980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687688) (lf 7231862345302922264590) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050110474928310) (lf 140753863868496) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286173) (lf 8855256906177794457646) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 1130537659237564472) (lf 16980091061) (lf 16980091061)) (node (lf 17248821465) (lf 747680006213517334) (lf 17248821465) (lf 17248821465)) (lf 3227913)) (node (node (lf 12416508041) (lf 1130485978969063432) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 1108015261108060268) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145161) (lf 8560172045895129923620) (lf 16175145161) (lf 16175145161)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 117659287601196) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 792718756500865044) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443449555) (lf 6051171644292049518604) (lf 16443449555) (lf 16443449555)) (node (lf 141303419363505) (lf 107757508804676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 7896026204447548293148) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 91269867552806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 140747018469390) (lf 2056403) (lf 2056403)) (lf 141304224653501)) (node (node (lf 12819095695) (lf 8855355988668131672116) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 1130537660042870852) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 972859988790345750) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1044936279761125512) (lf 1130522262853320712) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 8559919828922833928200) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 1098968476817162276) (lf 68726792429613) (lf 68726792429613)) (lf 3514795))) (node (node (node (lf 11476787339) (lf 112162266251316) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 140754333892628) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070428668052) (lf 1153011673955860492) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880243) (lf 1153051260133146692) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 112160789856286) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1130504673351368752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 792714903646765076) (lf 2072797) (lf 2072797)) (lf 9445881521099197104318)) (node (node (lf 10773348927599370608644) (lf 9371909859828724056118) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575609) (lf 17181139014) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 747687702794911780) (lf 16443547813) (lf 16443547813)) (lf 3391789)) (node (node (lf 59926403915789) (lf 1130493675819008012) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 738665111048454152) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9076626837863919976486) (lf 130307497500845) (lf 130307497500845)) (lf 3277173))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 95119232770189) (lf 828747552983023628) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 747672310303211528) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368015970476) (lf 972868784883286054) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42333143932939) (lf 105565330604086) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864357) (lf 1130504671606538262) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1153018271025725452) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417652) (lf 134148203872326) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 96767425773616) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 8560117993903508357140) (lf 1826911) (lf 1826911)) (lf 141304358904033)) (node (node (lf 15369412773) (lf 112163071557696) (lf 15369412773) (lf 15369412773)) (node (lf 17248559289) (lf 138004279394384) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 9002758795676143108132) (lf 7047274567) (lf 7047274567)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 95667980976156) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 1130538755796418572) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 1153029265873731592) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 1062946276331012144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828892453707914) (lf 1638472) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 1130494776941264932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101206) (lf 140746884251660) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310421719) (lf 1044953867785797712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972860937) (lf 8855337969871575646252) (lf 5972860937) (lf 5972860937)) (node (lf 4094074909) (lf 882806692436803640) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 6125057705276382412822) (lf 17114587295) (lf 17114587295)) (lf 3227907)) (node (node (lf 100617059360903) (lf 9372081028500401651824) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369543813) (lf 140754334449752) (lf 15369543813) (lf 15369543813)) (node (lf 1621357445551800420) (lf 828752496758816804) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 117658348077086) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1130531059349127182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513271052884082760) (lf 8707836055084459556872) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913457) (lf 1044936275599605816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 139654083887216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 1130534359360454692) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 8781388847497343172622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 9076861052532334362712) (lf 2072827) (lf 2072827))) (node (node (lf 14832345229) (lf 7084369478396991160372) (lf 14832345229) (lf 14832345229)) (node (lf 4362592311) (lf 107762542051396) (lf 4362592311) (lf 4362592311)) (node (lf 1594336947366314084) (lf 7231952421693516349462) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244301)) (node (node (lf 15637815461) (lf 792718755695558664) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 1130538762373087342) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 972867685371658276) (lf 15906726091) (lf 15906726091)) (lf 3244369))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 85222083837972) (lf 12953460909) (lf 12953460909)) (node (lf 16443482329) (lf 675616915288408076) (lf 16443482329) (lf 16443482329)) (node (lf 9445818464107210014896) (lf 972885277557784644) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147925139) (lf 8855401011470265925660) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 1130522264866586662) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1153003977911222292) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700)) (node (node (lf 15101075613) (lf 9372026952319524274228) (lf 15101075613) (lf 15101075613)) (node (lf 17114325175) (lf 118757658394694) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1153040261929697302) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 7181033515) (lf 1071941932593037320) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 7969660047360073564168) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 8707908128071660404772) (lf 139104127639757) (lf 139104127639757)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 137998105100300) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 792708305905909768) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856929839) (lf 1153049059096592422) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797112474035109892) (lf 138550679928886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973740197) (lf 137998776270870) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 9076626823570268815372) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 1062968266563715142) (lf 16443662517) (lf 16443662517))) (node (node (lf 963857191810515078) (lf 7379481350381815316524) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 1044931880975925296) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 8560172037099036901396) (lf 8523604055) (lf 8523604055)) (lf 141304224686273)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 1459221259950293061) (lf 138004682096720) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 7449927719) (lf 7231916400593078714404) (lf 7449927719) (lf 7449927719)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 747682759824424974) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845455) (lf 1062924286098456584) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 8707836077074692112432) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961448981879698046982) (lf 131955086458956) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 1130511269615927332) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 9076861010750892507148) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 1108004263508508752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269787) (lf 8855355984270085161004) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 138001057972280) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 738672807629848598) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3416479)) (node (node (lf 11879637157) (lf 698134917183275016) (lf 11879637157) (lf 11879637157)) (node (lf 1468229559387750471) (lf 1130534363923857512) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1621357445551784008) (lf 8781478931584518651940) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 139648580960286) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688749) (lf 1130538755930636302) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 9003056017858387312648) (lf 1761491) (lf 1761491)) (node (lf 62129722499121) (lf 1044936275599687736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 140748495478820) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 1153012773601722382) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 9076870070726705397868) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 9297978767246163886132) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 1044942876092203076) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 8707745990788493377558) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 12416589961) (lf 882790748243132424) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852101) (lf 140754334695542) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1098968476817080356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145))) (node (node (node (lf 109960357789828) (lf 117659421818926) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 1044920335634071572) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443449493) (lf 7231862344203410636812) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011597586608) (lf 1098986069003206724) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147925125) (lf 6715398556030482104350) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 1130533259983028262) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 738671707447132180) (lf 6241755165) (lf 6241755165)) (lf 115457101795695841518534718)) (node (node (lf 15033958558) (lf 9298023804341949300790) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 129752774836294) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9076870023447705403414) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 11745452171) (lf 1107970729612066824) (lf 11745452171) (lf 11745452171)) (node (lf 127556839309448) (lf 6124994647185017716744) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823949) (lf 8781713118765142343716) (lf 132507057823949) (lf 132507057823949)) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1130531059214909452) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 828737103596027912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584177088541573222) (lf 828759093828583472) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 112711552835723) (lf 117660629778496) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 1071941933532561430) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881943) (lf 972854491232124940) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 140751984590918) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551422750854) (lf 8264952087519248678956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 1071953478740197424) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 1044916484390305812) (lf 1843423) (lf 1843423)) (lf 1157564759124345024)) (node (node (lf 1324114369164140550) (lf 9372026963314640552008) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1459221259950268420) (lf 17181925456) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 1130504671069667342) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528078) (lf 972852292208951304) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1153051258790969392) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997190170861574) (lf 131955757547606) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 65424633258023) (lf 137999715794980) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 6125057700878335901710) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365750) (lf 1108015258624950352) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302683) (lf 9372026947921477763116) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 1130533261190987832) (lf 16980123837) (lf 16980123837)) (node (lf 15101321433) (lf 9076536757075279380502) (lf 15101321433) (lf 15101321433)) (lf 3383707)) (node (node (lf 12416589991) (lf 698139315229851656) (lf 12416589991) (lf 12416589991)) (node (lf 1468229559387742214) (lf 1130534364192292972) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132506789388489) (lf 882795691616272420) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 105564659515436) (lf 4765048839) (lf 4765048839)) (node (lf 1369155863667154990) (lf 1130493676355878932) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14430134419) (lf 1153051256106614792) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 140749837041720) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1130504672680280102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1153029266276384782) (lf 2056415) (lf 2056415)) (lf 14020088513050138345532)) (node (node (lf 10671546511) (lf 7527172400960118521908) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 1071964473856475204) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1044917583901933590) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 828759099600830600) (lf 85221278613512) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 7231754255613330292744) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 1044925280483409956) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 139649654702126) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1130537656821645332) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 8560027917512914272268) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662547) (lf 8707836088069808390212) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 7527136360068471586846) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 1130538757541249062) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 1153012774004375572) (lf 16980386013) (lf 16980386013)) (lf 9445881521099734106334)) (node (node (lf 1315106070263595045) (lf 8855401025763917086774) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1441187619047702576) (lf 138005084799046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 6494001601647080685604) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 26941055082509) (lf 698139315498287116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246156249423882) (lf 9076473698983914684424) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057627309) (lf 9076590809066900946982) (lf 132507057627309) (lf 132507057627309)) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1130534357749841932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 882780299124572168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 882802289357127728) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 1130538756467507222) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568621101266) (lf 972854491232206860) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975260727) (lf 1108015258624950342) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825393673) (lf 9371756731943835041836) (lf 3825393673) (lf 3825393673)) (node (lf 4362575917) (lf 1107982275759226928) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 8560262109091584475156) (lf 17114587351) (lf 17114587351)) (lf 3162371)) (node (node (lf 15503581351) (lf 139651667968076) (lf 15503581351) (lf 15503581351)) (node (lf 13490495621) (lf 1130533263338471512) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 9076590807967389319204) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 85221681266702) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 1098953083654373384) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 9076680890955053170744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 1835104) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 1130531060825522212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 738668408912248846) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 140753998102608) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606868) (lf 100067235512366) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1130538758749208632) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 6789194535126662774806) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293449)) (node (node (lf 15637880999) (lf 738675560167014408) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 1130538762238869612) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 8781532974780047196196) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 131952938975276) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849709) (lf 1130500273425743892) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352149) (lf 6051198665889813790732) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347177) (lf 972885277557702724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946329107) (lf 100066027552796) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 137999849930790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1153049057485979662) (lf 1728667) (lf 1728667)) (lf 9445872513900345131228)) (node (node (lf 8191210140077751713934) (lf 112162266251316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1130538759554515012) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 1044917583902015510) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 1044936280432230536) (lf 1044920334828765192) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 9002641686692668473352) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 1107975676206120996) (lf 68726792233005) (lf 68726792233005)) (lf 3539297))) (node (node (node (lf 13624270987) (lf 131953475846196) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 747682760361295894) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269451923604) (lf 6789194529629104635916) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16309182643) (lf 118753162035270) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 9298077834343338311710) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 882802294390292528) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 7969786154746709934100) (lf 1810589) (lf 1810589)) (lf 9408965512754617893054)) (node (node (lf 12148121765) (lf 131953610063926) (lf 12148121765) (lf 12148121765)) (node (lf 17248559295) (lf 17181925446) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 747687703466000420) (lf 15369543845) (lf 15369543845)) (lf 3457325)) (node (node (lf 90673421238059478307651620) (lf 747682759690207244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 7969732104954111623176) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 1153022670817132582) (lf 139104127393965) (lf 139104127393965)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p32012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c25e851f0de241d622784a8a0e714f425e5039a0721dea108c46d19e108161088205063541c683184bca0df049c678506d81f60ed2835cf1f0f5d40fe404903ea0d3047c69750678fa61de2832cff90f45418e29e8de0a0c316743788fe920bf154c31d505b8426416a82ec4970b5637642ae82131b72416e21080a4892f15642d54495892e12542725059a0a616aa82bc5ab20ab0ecc829cfab0fcd41460ac831aa09f018c6bf8dc50b2a017c66080030002089c8138195029a1dec3cb87b7076a120c2428111058a377a24ec01b19e2007c6dc9035002e2adc55a814308c611cc1cc80a300f6139424e9030a09b08a40ca504b8ace0e52824c741208f1e5c3db83b2a08b04ac6ea44a78de23782252c4a509a6129a821c6750af61552820c809003e40fe3d28394a07b00d40a18fe0a0770aec15650398f2e1fc42d35037870605a281ac01d003231ca819c591091e0ed2818c15b20050b763e9873e85b70b6c18482dca05f00b47f6502d809a01cc003502b8226003403750298566065c7de85aca04f089c0ca80af204b1dd4811c8010e9d408600680090219407e004810e855b1624029819685530ab418082a8a03b04cc362850b06b21bac76e8152a037147424f50198a4618a437b4f2386d63c8a08ac323063a0c7c48e4111822a0044088460b87f210ca303c0cf01e1152e305854b0c0d1dfe3fd877ea02f10e4218807f018d40562c385aaa0271eb47ea50118afe0632807c46309c9403603b80a0a01719d434c50098cea401e2bd8698a00b0d8c16a5003819e043a800c5490a9618ea7ffc5770842182a7fec7970fe13fee2bb8f129ff3201c3d683b29fef161c2c48e049feb008c0fe81789fe719d47f44ff181da0a9a7f7c077018d3fb603b80a49fd701dc00a46bd8d921b1c38c46b98d72154435e4f838b4206b240ec35d1f051e5617e87a10f29201615f878f903a20143c74fe98b3a1bc435b4fe788b213fc072847a9fcb086c11181eb01453f8e35b86b505a612827f0c07701453f7e09d813501453f76228868085230a440784fdb83d600527ecc6f10c753ede0258fb69faf0acc0cb4fd58b2a0eca7e9c05707693f463b58fcf8fea1ff27e6c27506353f2e2cf85549f931f8439c4fc78a2e10ca7e2c0591f311d9e03487671f87202439d478790021e1a7e0c5a91f7f06547dec7e10fcd3eee40387829f733eac3e14fb787663ed603487ad100e1ce27d9c3df078a27527d8c1e904813ebe2aa86cb0cf61392406c3e30b7d1cbe406872f0fae14ba369c3230da53eb627486d09f57201c3d64fa989a2138c21246d38d861b4a7d3c05b00dd1b4636186d09f431b2c7d04fa58aba0f441c946f58dea3e8e23084e49f4319dc2724f9f850a157c7cec02702f53e6e2ae83d50b553e660f4807d018d3e5e34a86e28157149c1b686fc814f029c00580aa9f133e242974f9589f60e642124f938d92147c35886fa9f2304cc1a880f702a53d9e1a48f669f1f1a4434685549f1b0cb42ef86d69f1714c47c4c3771f0f1f6c3ee879c9f0b17147bc4f818a323e027c1c1e904ba091a7c0c6c90e163dfe1b086fc9efb144409980f902a21cc624887310ec11b9628086e49ef70ffc36685230c5e1bf418585ce9ef31b1c37186e50cea15d42aa4725800e1c943914f778a621bb47bac8170fa91d4640287509ee70dac37f4f718c8e160c2d64f6f8abe05e2238c46108e2139211cc07d0472031a7b6c16f09f205a27a4c0011e913dae13e831a9ed309d416b4f6582ae3d940634f6786460dda7b2c013021d3d8e40387e69e8704d47a14f61819e044a37fc6c90dfd3d7e01f80149ebb113c2724f5b89f613927accf570b55292e5268a4b09c93d5e7a787e89eab15fc01f83a88f531f4c3d44f5382ae043400980c69ea305841374f4f90121d9a7a6c6750d753d2e14182f28edf034418d472d8e5a1dba040c13b01013d262ae85ab1e8f3c541ca4f458fea1f3a7a1c4e5060e052a7a0c4f507f21092796c18100291d76796875c8e6f1d7439b87d50a613cfe2bc86049e7b1b240d6859f0b421bfa79dc6391e653ce606a810c9e6f033c0864f3583d2096c1234f3387f210da798c6391e5f03141234f2d90321f52795c0eb01ca0052794c0c503d2091a793c4fb08f13c963e685309e471b2429186390df91d1e40087469e431b1c3724f1f90121e923e4c8190f913c763aa87d68efb203c3be47cd9dc61f5a3e5c7dd0f991cc639887ca9e3709841c54f198f521f4c3b64f1786663c0237cc6c90df13c563d288090fd13c4e2e286029e2307a41214f0f8b3216fa786c1e90bfa060c10d4f0b8a921ada784c53510253c1e2ce86b69e0b03bc1d284809e07205c4054f0183d2087a77fc3fd09c93bf636383410bfe1b9a776c6c31dd93bee77783749df31e6c3aac80f0ea93bde0bf833904311e2e407878a9deb09d4779c1e906720c6a778c13109e204fa777cee30f353bb627886d49dd71d943f0c8070ee11e7e39983788e6b1cd43cf47218e421f842a347818ff61e02774c0cf00293b9e227847a9dcb06140ee4ee3901e2032770c7991dbf20643ae4edd903e1d8e3ee8762902f206440b4edb8106087a76cc33904351d661bb8733902e20643cc45358e661d621bdc861011a22c21bcc37b05ea0de2299c535097e14ca76bc2e7068e0de276ac3ff0861) (ReplayFast.packedGroup 6 0x5403880b283df07bc120510b8ae236e42ab910980520e5a854c411215144161088bfd093a0ee48778dd705a215bc6ee85710aae439c8278d7f1b4e015c24e83b919e20a248828ddf220f3f5c33987ff8ef61a243cb87fea20b126425e84f308fe114c881c157021d0b46827821117fa35fc6c9859500ae12741dc82d11982089c0ca877510021d3c059807321510b461088bfd093a0ee487782d0a187015c86142d1a09e08445fe90e71afe369c02b849d0772375c55b909505a2377c7eb877b0f2e1edc037800d02ae165402b9101821e19ee24183b685a3166424c85bf097a13cc16886750cf611fa168c6bb0d6a0b4438385190dfa18ac7b250e784222ff46d3849d0772439c69750fd9bbe42e624783b6a153438c6395095806601ba108c49d078236e41088da6a09f42548278dd4a12b12746eb83cb03822ff2827cdd71b4e413c24e479190321e4417e504f83822ff41e08db904230494108442b89f610aa822cda7023e2ff224ec49d1bae41140ea8dd7093a371485c8d7f0b2a2ff482290fd2152017c660804321161dc4403873900d242548278dd4a1ff376c2e18dd8a1fb2ff469781211baa425485c8dc51afe010c03485950e821cfc3cb87d30f6e1de487dc3b501f6427a87cc5170a7d43ce33a86b4a17306fc8225069a1f21eba822d0451b4e016c69790b907d2229a822cda71b8a2ff48349044a12f121c87950699b4e010c83480631afe42540928cf12026201c3d19096a1f320243d29096a1ef15b42e286530c09425e84d9096a1eb15041d950f38b2a43b4878c2b1213d433602b80cf219a044a873d0e700dd43be017806ea1cf00bc240c11b19e111f623e84cb0901436e02b90daa103015c8408fd6a173048c6ea449d893a2ff46eb81d521711ca60fd8dd88333165402b8073044e40b439587290e461e5c3e988090f6e1de43a683b5033203f405750b99b8a369c0e081d31afe364c02b8595114e0fa40368dd5024604a46978cf1019e00548778c7321ce33040ab8fd51e6e42e43da50ef80e2364c6bf814300ee01e46608227204e21cc0a6824106ba05a2876d0670769430e84f8fd7055e430c6ef50eb8166408c3d850e989b6135424f50e78b2a015c1138073032a409c3b9877b029a20243cb87230f6e0ed42419003021e33c40648021000d42de3d2880900ae42da872c19504ae3eee7dd8770a1c700b4037508da11a376a870c54121bf0ac40cb50c98072432284dc46d08de426c6dc50dd85e205a286dd07720ce3f5a86cc1430145435e33e86b6a1ab120c35c50d3828605a2868c45309c9433e0258fd4a0670aec819909f20cf419c3da50cd855e420484f50cb8b220eca864c4210751107e20f841b09c9431e0ab8110a18b147427250c38932044a85cc7d3055e42e2840d0810ef5430629b84bca0d341a46d350bf8b1a0eca85ec143006a028a30cc19b0d7112766eb849d0c31411e823877aa137159c6ee508980960eca83fc04b20ed0b3e33c831a85930b24167831a893b15046e2849d0b3616646bf909b211112766e2849d217e422483f8d7ea0fb15047db449d9b8a42f485f8dd520fa36e40258557218201a40908017206a34bc210849d075143062a09048a0fb012c00f856700d241f46ee50bf8a82426a85ecdd90ac636e42b08ddd1b8a42f42cd85991afe11ac84450bd809637642b18db90ac237742358dd5215e1d043cb87b720ee377c83ec67520f942be034812b0242049c00b90351b4e34bc6788143053e181a83ec5410e821cfc3cb87d30f6e1de41da907d0906121c8578d7ea17720243f18546a16f1ebc7ea507b80923f5e2c98fd68c3318646eb907b216e35fa85cc779213d42de6e2856d2162005c00f9035212a36e46ea908908420ea4090849d1a5d42d62419083855e044a83dcdd720f641146eb859b0c323714025856d212a01a439d88090f4a420a859c1f50c0942c62ca8fb6a10742c44069082a163197c6f050af8d760b4c69750ad8b1e4132855c01f072942a60e88d92a14f1d543af50a583e20c6a7e1cfc30f49412e00f904aa147164c15d8196a0f706fc6d346199bb2375c6e2907b0c32375a850c63b0aa60ec424186b4a13f16540cb4619a12a18646ef909d8b223eda84bc46d21070e546dc4619a10635fc025909500d21d043cb87f90f6e425c69786190586047c6d3509ba12a3eda30cc59b035a06ec1128d931bc218642c68ddb0de21ae484cc483076118661da84830d721ba43788ddb0b86190c30c50978b360b4c24c81ad0d7206ec11286e91b2637843788ddb0b86190c2c68618a107012c84a908300d1425600f801b19e2424e2368db8a123006c7db508f82ae3302846c6591bc1422e1138194a0fb16540cb83b5055e120c35d507b9bb241ec6e28dd520fe35fc83e90899b8a16546ea804b1bbe41dc3da87ad0fa6201c3bc8739032e01a415782bb024e007c6978cf11b72033c79b811302b6118c24f507d8096166445385bd03a2230c6c986431bb6378484382c520f9421e37885951fd21ae42a984830c760ed411290858f6a419c0ca50838e8242063cb87b71fa941fe0df907aa0fb0484697507b9baa41e60958da6a0ef164424283b49fef35fc7fb9077039e364c113864d2072065283bcff71afe34bc2d28da703b20ac4156877b0f2e1fc42d3863d0c7e376c6f0853d0712)) (q (ReplayFast.packedGroup 6 0x44661698112a22f161c82b4fbf9ee208a47df5115870e05ba889c3f9084d4446019910f80b201ba885c59d221d423e11486471f8141e62e28ed4a0df161c82342918ee21eb40cb8195076a0abc113848305214176014905d1f3540d67eb90139f7a16aa5fed0550b511fb682985a88f9f136c254473f87f210c222fcbfd00e202bc1e68dc48523423c08840af97fa404c6bf804900e2404c6bf858920f20a44241845f1baa02bc6c98bfd222233c48858db920de1fb43f787f50fa61f3c39f8383206a050c0b885290965442e038855d003e3d1c7cd5013a02641e287ec55d072941be03890fd0b550a4683780710522377c2c2845f1baa2ff46e2804b20ee1ed43e987ef21873e6c1c090c1a18236e2837cbfd08be41bc6ea4291a18641e40578d9317fa2adc55a82c5222233c40678f610222003c004804302b23714885903502860a4410280a0a223117c6ea812717f9430e8618d2ea19f3be41b850c388be37540908bfca0f3117c6ea907917f93ffe1098ffea01f0e240b8447388e6403a82ec7e90aba40fa822c55d215540c62c490de8e9f156c3a7445f9b8a117c6bf90450f6a1f4c3f79030a08b433c5fe5031a06201c222fcdc508be404e05781b71b251fc685f822f2109117e5fe804b2216369c22f8d7f208a34bc5fe804b00e2161c0578d93024a33c43f8800f0012404c81a8f6320b91fc6067807121861dec3cb87f121364052857c587209141165fe804b00e2161c82390f088bf2ff402580710b0e117c24183b50f6a1f4c3f79031870240543a7cddd0aba11ac6dc445f9b4e2ff402580af1b262adc55a90451a5e018c85787970e82049467880cf200640c40898365058e40d401a820502860284234845f0e9d443e37886b4a06b40d4034510d80c60b4c7c1510b8e821e5c857c7b700e23dde2c383b2815f2ff40578f77090642bc6e245438a8616a2857c07107c2161c02583b50f6a1eb43e988070fde1ce41c090af1bb943fe0a180f0a1fb156c860c4751bb9423605e8014a0e310843004f7780e22ff4057824b0b4a3ddc0ed906f024234bc03182c11ec141a624383b49eef2ff483c80ae9baf1624845474f80f613923a5c55d0b06191c2d440af815e37521c0c55b202908ee2c39054828b171c27240af849601c42d281e10e9e34bc0ed8bfd1b8a3ddc1f784b71eee012c03883cd0582018c55b8ab502260444009800d019e03540a68cf11bae1d0439c815902ae1e5c4038cc10f6e1d2c85f8ddb0b3e06b4112823b015e0c6c039838118e60bcc0a28ef3073202a27fec20b06353dde0388f73879a229a6ebc04b00e20f343fcc01b00d11f8e3f787d30e7e01a23c1c01f1e8d1d3e5fe811919e2011c03885a50e9e11b41f7474fa0e21e0c0388dc50b0e0f343a74783803e424a3a7c48320d20ed2394cf15202919c63a08ffd0b51129e7fe8740892b18e47b944818c9a16a221cc45f09c908462858f7680e3375c1088bfd03aa3714038821117fa01746bf859500b634bc0218dd71b4e43c43bd87970f6e12046ea84390b3243f2240c07100b6048c697443980e208445fe805b1a5e369c24a8d93087236e42368480893b0dbc0b4449584222ff40e98dd6887301c41088bfd00ba35fc02d8d2f1b4e37142ca804321e21dec3cb87b721fa01c40218dc504222ff402d8d2f00ba35fc878877b0f2e1fe43db80591982089c2ca8dd7087215b46ec84951bb6129c2a6867b0d6912562e186430c3510e6038821117fa010c6e2805b1a5e01746bf90f10ef61e5c3fc877310121f8c02c8cc1044e165424e83b91bae16fc21c86710cea37742b385471bc2196432f90fe887318f42aa85c10c364232108c071008600246e2849d0772375c55b8ab507960f046ea8db90ae211b41d48cf109f6116c10885810b36165c6bf8ddb024a369c8608d93045204640ca8d2f0eea017c4008cc10e9e02cc0398c7308361252108cdc5093a0f046dc83cb1baa01c40048dd70ae20ee422d83a909f611b46788043156e2ad42df863d042243040df8d931afe165408c8d2f00be3304113908b0ee2201c3c18255092a106c20c872918e5084624e8dc5079608446ea443587f21392168c43509aa10e2038cdc5093a375c03882d11baa0f2c0ea8bfca20b1fd43d983b685a343041685101900e1d2a860c1d11bad1fce40087f285a3375c0ea8bfd1bae12741e08db908da33c4168859b1afe364c08c8d2f0b02012c2cb8ddb045206543ba88010e9e15c41dc90c1007231cc880814d02ae330403980aea20312741dc8d9317fa0f046dc8dd70ae20b442cd8d7f0b2e376c2368cf1023234bc860800d0b02012c11481950ef61e5c3db910085a3364c5fe82d11bae12741dc83c11b7215c40df8d7f0b2a16fc31e804b2182003401c8c73220a3304113807321ca409c1b7814d02de12d40875105801a35fc2ca81572042043c157848321cf42a484f50c1956e2ad41d484fb08b60fe424a4fbb9f76095224ac49521821392168c49d078236e42368cf1023234ba038cdc500e20b42854c77b0f2e1edc1db504f877201ba168c49d077237541de8db9079642545fe40719b8a375c03882d103a62ff2168c2111b8901c68278d7f0b2a015c24e83b91bae364c1088bfd21ce0b442b8856d1b7237648828cc1044e06543b98775101220043d2874f2152442c67880cf005e) (ReplayFast.packedGroup 6 0x419481547a78e8a1e9a882c3a90af611ea87dc7e70b5f16bc2a085aca1eb15dc88950f18a4e057a870cda5078636a2698cd31078634b2864c3fd0101430e5588ab309c9428669983c51a5934de15882b31a6d426e20683929b7743d41c9474da13607040e98fa700b6003408982af021e36ec017802d006601c43a6903321422284860c5250c1536ee7d3803300e236ec83980711ba60eec6e150bf997e0eec65e50a198d210346bd509b80e23e9c019909aa13f3c548424fbd9f7a421284dc8a7205340a46e483d11b6d425e81180b0a1274214635c55d00523d1a395cd770e5640cc7cb82af1ec11cae1488cb91aee31ac6bf903300e600843db82af0e560324089508f880210da6ebc04f1bad421e2c48194a10b15742d4507f9b560f146d25067998a0f1465f5063a0ba3d943288ff507761ff46de505d9b220f146cb5025809e089c0ca9025016d40d632886491bd140ce6bf902da0ce3762815c40d1f4940a61e283bb1b79409e0288f8ca03342146bf4ff78aee0ea27fac6510c9e379a7f1c12919e53f766e3812919dd3f5626984db08651d366c88cbf1afa33bc6388227009e008403980b30e9a408c3ba8191055e044c06487249f2f0a446758cb11f1a33a27c9c0b3204a0652786cf0d1b8e0f146f14f8d9afe16547bfc227210936ee7bf8dc7077636ea7bfc3cf078636da782c4c91e093d966c886511b913d8e28b860a9ea733cc1e28cee9e1b0f6c1e18dc89e0b13342194efd8b3a421a776c59d214137862d08fe29bbb013c813481980be40aa407c58920511eb601a87ac901b162484744818ab21202404c58920691fc62c687f0900f015c84b480380be3d4a400c05f1ec91fee031906287030f241c047f58092422a3f2c05321c11f7602b90328fb7015c87847d38d863e323e8c6c71f2d1f1e2b8880c8f7f13ec782413f826204fa0a7c133029d055609981548db31b0c36c4141826205020a9c13302a5054609981508ddf1b1437746eb8d8a1baa3dec25b1e191b5636186d48daf1b0c36b46ed8d8a1bb23d0c3d5156d1d6e3d0875a8f2f1f743ed472b8f2e1caa3a0c7970e811ed63e987b48e931f4c3a447b98ff61efa263c80f098d1e4e40787bc8f1b20643c642738fea09ca3c4c7f510051d1640087c68e4f20243a243f7900e0fda38fc8070e3d151e3f28546898f1f4426343f78f720fda17ec79305f909ce3c48272800f1c9c003471f8e3e001a395c72b000d376e02890be9bb3015c84f4dd5879641fa6e2c6cb1fb936e62b28ff49b271b2480c4d7f80ae3f52372c6c70dc933063648f7e8473018411c40db8272036a340c6cb0d011bde36486f68df71b2437d46fd8d921bf20a5c1350295173e36685ce8dc71b1c37146e18d8e1b8236fc6c70dbd057e09b815e8dcf1b1c3734ab5865e3bb224ac52309291d3e1b38f9281571b24055445f8a023bf2148c05100ae32da111c31106160b5a038c74f0772371403885870446120c1d787b50fa61fbc28e829100ae35fc0288cc1156a117c0dc8d93202616b424b8f710aae156c2ae863d1bb2376c6ee8db91bc21b6c2cf842d0b8a18042aa841d1f41088e6e2829100ae35fc0288cc108be088c02d81571eca066c088474f9ec614742418dc508be088c02d80711fee37543a79013077e42546dc50138b0e41641d74ff78906117c1118dc50522014466080571afe06e46c980710b0e12ac1e483af0f6a1f4c3f78f711bb608fc8868fbf889e127a7b1c2231b8a0a4402b8d7f08be016c815819b08be088c6e2829100a2330402d8f649bbf19cc3444da7858a3d32697c5892026065a111cd2f052201546e2421d843a0c0c1114cf1899a10da639c62d0cd12ade01490fc8f5b050c078801301411e962e286008e4705340b7429188be1c8c6ea829118e633c409481cf1b4d1bd62c3911f1ec64052148c0711b8a1c8c6ea83c90f4a161c55b8ab51b263efc6ed8c7319e241740948db91b4e0a4440387e70b5616b424b83811bc2155c31e8dd91bba1b6c1c385c50c021c5c20e84190de90a463918dd50f4a01c46c987ad1a5e37141e48587052131ce22f87a500e21eb4697805b1b8a161c3918dd50792033c88f88070fce430a3d6c0711b8a1c8c6ea83c90f4a04743d68cf10ab61574860472388be377c0e78d9321261c8c67847fd8aee4322391c7fd0772117c0388dc5077e36e40198fa71a5e032c3d2807108be37143fe83bf1b7200cc1dc874f031e161c03780591982089c7fb81951bb21dcc2bb90c9101231cc39180212059424e0388dc50ffa0efc84947ad8b0e40543b8c7e7100e1dc43d690fa9deb0d8c77a4ddf9b8a117c0388da70ffa0ee41df8db9006611b4678811b1f4e34ba3fec0710e9e445a3d2c7a50772117c6bf80711b8a0efc6dc81bd1b4e161c1e48dd508da33c408d8d2f08d63774144874f1bc214f425e84830932377c3398689220a1ff23d2c45f1afe1e940de8cf11b8a369c84d8dd5024634bc067911b0f6a1f4c3f7911d00e1426e678909b00e2445e88b8dc4a0c7033c88c47a588be35fc0de8da7025237543a790630f491d3e3a780708f4b01c46e2858708be40543f487e71012201c3d287ad076a120c25e83e51b7200a41ca477b8f2e1dea890c6f10d71447e3b887ad216b065c85a83b4a23b161c861511b88be017403883c90b0e0ed483b84831bbe))) (q (q (ReplayFast.packedGroup 6 0x1ac1dc82050fdb32dc65c8cbf0e5719442a1c41b0b5d081689482051aee35f432880510b0e44aa102c04f0b12035c6c88d7f0fe21cac7d58d9b0fce16bc2d584970c7a155c2ad855d1b3236846ce8d8f0b8a1b6c83840d79bae19443f090fa81931d341dc81cf0192035c6c18dab224e372206bc0c9039e1d341dc80d7196e32ec029858920620ac43bc87b51a5e0ee42ad855d199232f42358cc320d232fa06bc0c90e9a035c10285871af90a461d986450fd908160e78d79040a35ec2ae804d077216ac3f38fab076635f2102c3e50246360206bc0d7040a073c6d1855d0b120ee42d587e71f5635fc6d24205809a0ee481882b10ef21ed46bf88891b6d035e02681cf07720f9406b8da51b521f746bf87f1206636cc7d58daf055e16743f383811e9a36c206bc04d20621de43da8d7f226503260e7874d00d601b41dc8071019228b465a8cb7198a32ec2c48cbf0522150c62e80d7197a15744049033055e044c088801301aa411c82a81950b5e08941024543997e0ee406b8cbd216e40aa06bc1cf197632fc1dc83e51986224c06b841b8fce05667d58d7e81af436c66585af0c7a19146638efd199903260e7874d077201c40648d331a4e34ac2c48543077234b46bf8fab0fce40cc69b82af009e34cc2d7863d1dfa34e2064c1cf0e9a01ac03683b90192056455b8abf157637246c18dab00a235fc3f8911d20661edc6f482af05661dec08981111bd6065400980d501ae167420d4ab7956e35f46bd805118bf161c1d9855d20b12ade038911d156e36946d18d7f0aba40cc3d78fab055e3c7c3f38113210a004c067864b19da36b4014821318d12ade0278ab702260abc0cb87790fc21ed43f38d7f1b6e15742d54ab7809e004c09c80d5019e2adc0cb81951fae0abc112822f18be0442634c393080a029262fcc5f1afe3eac3f38205210a37046df91211b850816038863d0c9631bc35c86c906da08146344c6f9be2084c634cf510141317e6e88dcd2242374a55bc7730ef23c7c3da8d7f1b6e2adc67741598192073c3a6806b00da0ee41f28159157e2aec6e48d831b56378c02890db1afe1fc488e90331bd61edc6f482af0b3a1dec0898111032a004c06a80d70837089478285250c16139405285cb04d208141b6863a82b3073c035806d077201c40ac8da51af2161c6bf90331f560abc3f381130026416c20d8dac82b30f941dc81591afa3604028858707663eac3f383810b5e125c6c3863d1b0a3ffc36d8d8a82b344740ac441b8ab2192c2d4415980d60ee420d82af02b2044a20dc04f1a5e065c62f855b0ef21f843da87e71afe16bc6e7863d1ffe1b6c6e94159809e01b41dc80130272035406b905b18be0abc159811102b235fc3f88fab0fce16bc24b863d1be237bc77e8df282b32acc0ac815b040a028405281470836430a62fc04f1a5e065c2ac87791b961ed46bf40c9839e1d3403583b900e2420c8708c5f18d203246be90651af531a66388c6918de01442c38d7f0fe215748198fab18f2202415787e718f6421431e8efd18f90326039804f223a34c46db80250191317e1dc908300d60f9485f812919d231c463490cd18bd33a603990ed1afa33a402885870766400c3d8814d212d43b60278d311fba033c08982af1a5e156c23a8dcea1c336946bc8d3118d942fe6e38d811a6231d2841cdc91b0631dc698c04f00e635fc81987b1055e408c088814d016122262ae8d2e819340ac3d187e10e3e065c06490828fe70fe47ca474d80e21d3469888890fe632d402e8cbf00aa07040de81b9198a32ec65c85870ca216bc3f487e71e3e3eac1da84871986438c62e902b197a046c2368cb08fe722240e087f2a1433c7c1cb4f159f72111a3f9c0710e9a34c444487f31e2941fe07380daa0cf156c2d5502b804a40aa7a9c67522153c566968051037244ba444c8890e9a34c47a9438f9e2a0e3a831d0ed032d3d4e3f98cb4911334c43a688890fe644a26dac4470b52101489848899a621d344448d310e9a1fca69ac16904ce0282449c2af206522260e78d2d1a4e34ac81982e711260e2469c47f3914603ec07c88891086186e292836502bd150e6998d271a6a013c1178645032a1dd43f087f30fce150c30d4d318e9a36d465a80711a62419c85f846d1962075408d8cba9b6b36d40e08db51a621d3403890a1037a3d4a059c2ff05bd001e00380b2a0bb00cc814c57107513e4e31682d09b6b34c48398d8b1f26075469890731b6a3e4c0e98d3120e61d3469c804d1ba616543ed87790f6a0edc6d080f920493e4e03890e10e9a428483f81cf009a4174113911d032a1dd43a28787205200cc037800f226e01cc7c9906321ca09541b781f5014a1014812814d02de14a422451379e1a44762c485951b9143866be83c51b0541fe0388d310e9a42847a9d02908da41fc08d8f529f2731dc1e28c709e1b089c7c94d3180e23c346988cc3078632fa786c1c11e1934c60388d3103aa3c32698c0710e9a3c340e9911d1a6201348709133078636042ca87db204a1de43da913581f20eda899c1231b8d44c62ab83a8a25f34cc694912d8b0e1944895c3b320a616ba894cd27009e34b47c68d28a24f0ac4819512580f6028a891c27701b5447e32c85bea23b36541e18d90a237166487951198a820e4a003d023000d445e23c84db084941962c38051004a) (ReplayFast.packedGroup 6 0x38d40de8e111d6e2226328841b0b511cae74f8ec7039a3b2439581b31c211cae1e487fb1c6a1cac75b485d837e396207ace9f1ada03d4670804d1d8e121c42e8e1103823b240d98587079237c41da855f1579217602687fb1c6a16547bf8ccb1d6d03d66b68ec710ba37c407a83b9111238440e08ec90abe3a7c02a84870b0e0ed455ed053202922261dc8e9f10ba37c42ca8abd02b207543f38ec90abe16a44448eb681eb03d4657805921c5332e24383c3076922f62cb911e90bb072455e40f59ada3b1c07a8ce110ba22f2662c03100dd22f602c88bc997715ac0bc88a39e320e5242ecec7077235b43fd8e3510ba38440918e59039207546f88ec9004607dc2af85891ede3d3c3f485a9108f194475b40f59ada3b1c03980f5029a211c708885d837a2af2423c7fb1c6a37740ccc5951d3d03d642e83b90ff638d46b68ec71d3e12942438123108e396407a88a3033206f470848a3804607246f8485d815a020c763885d094a35b445184af1171228e45180f91085217676384a5114e1fec71a885d1a55225e0ea8e5890bb0bfc185836906be087c257885d112e093443748bd80de00bc08e8d248ff71fec45e4ab98b123d623fdccbb157234940e981cf038a3b2472c8df10b123e7c7ab87fa998705ec6f84cbb99763ada65ed0952062016c6b64cbb83a63b2463bc3c51d3d2ae674f8ab919c2014463b8ec70372384465d90ef039e016c0e981c51cb235b47648df10abe32f41df8cbf88da39ea65ec2b11a5d32ee63b8ec707ca39ec1f48ec91572338402883b918bd31de0178ab919c231dc6b6805b019e3a7c028806f0772074c0dc81c51d9238446f8855f0de932d67a7817a98ef073c55ec1231cb12ae60e98ec9157a39ec55c8c6987a23ada55ccabd157239ea55ec1d31d922af40dc8e1122220ee474f841b0ff52af62c488bc9573074c0dc8ec91c222ae42c48caf0ff61fa478f902b1d6d2ae60168eb7111206e40e28e111be20164827855f0b1216a43f381591d3d28b6015855f0b521fa478f8f4f072605e420281f5205d22f60dc8e109113194471a81b91c223a7c1e28d7f0f6a1fbc2c487fb838a37c42af85aa8f8700ac1ca474d8b1228b2394c59500ae08a480c46198aba1ca4815448b8b0e0f141d987b11f561d143f38db488d308fc21cc59f0359102600a80ff018d101e84f902a83df11a421c40c980aa41a205ac0b501921d340388cbf03de32d402a83b9038206e4662912d197107be05a8cbf01921d341dc8071038206f40dc8cc5197219442d787e71f5607bc66183e5197a161c7a483b283df32fc0f78ce9199507be65d87fb03dd02d606481c1019206f405a805100e21d341dc8d7911120f946778dbd0c32123463b802d0f86102420584070916379a105c20b0b9233b2245c2d11e0a3f546998ded157a2ae4255853d0caa22f423f848b1ea637aa3e1c071077201442468c770f8600a46998cf28c332224038874d0772032405a8d7907ca33bc6cb8ded206a3fd42e2863d1b7a014403686190f5e1ec478f872720461d146348c771b7a3c147ea8d3319e611fc01485750db60e446bec4050c011f161ad838a891b009420687c28917195445b848d0916131e29784c70fad1f0e22387c50f863c7c7d58dba9a67360c6be8537086518666f690350c7a0ecc2c88deb0de218647764cef80a2161c1d98fab0fce33bc698c6510b5d33be62f8d8e98d701446ed822b21d5222644480b50192378c6d581231a6636ac6f18c6b19d237aa635cde30ff63f8a444c0b50e9a35e46358071016a01443a683b90b0e0ecc7d587e71af216bc1c0888919d3121445c4c6b80a201c41dc8d308fdb09d415147eb82860aa205ac74d016a12ac67487ed01920ee403881b91eca16bc3f487eb1e3e1d14815844b18e214a40168c6b1b0633ba635cc6b0b5d02d606481bd016902de13e8dc4816b35e43a683b900e237241f58da51b223d9401985af0fce1fac88087870e8a111c2258dc700e214a46e980b50456373405b86551b96103c6388fdd1b07050c6be816b0a4a10ca6c0c1f10aa91c8e26984db086d02d612b80b506de1c8a6bec3f9080243626bdc4ad117102de25688b6816b02dc00280b49af306e40644d399e2a0eca69bc4d909c610ca698cd95225a378a696c54f0c0134ae292815e9a4f1734676c07903e533a66e483e91b8d3336815840d0f4d3326328841b2109331e1c38cb78a5205ba658c1691eda052a63ec40b1f491e9e3d384468fdb1fb46e34c7b89f631e61fc842298df0d9c18d4c6980e6009420680b1011e11140a6813d18bb14a40b5489389ee1b7a102cf0521f1035e029903081931d341dc806d00d603241f481d307ce075406b8d7d1b0222e424282d11e0a3f546c58d891ea611da06bc0d71976330c65f8205024632d2102c8931986044c06781ef825232c206bc0d7044e409c4398da51b8e3f740918d2d019e400c089801506ca07ba06bcd911b2a363489390331a520abc08980cf02523e5a064c74d0192035c1024ab789e611e2102c3b9198a360c6cb90271b91035e064874d00e2035c10247ed87ca36da06bc3b90fda013406b8d77225a35f206bc04d01ae36443ee87f120662adc6cd82af22423682102c0c90e9a08140384ab7809e37447c68d9e945b375c3288fbc911319143288d9b1b3e36747a98da0840b)) (q (ReplayFast.packedGroup 6 0x1fec73d801f00d21ce43f0873b1e3e066430c8e110c0e35b43f28394997f1fec73d80f51b5e31523fdc1990ff611b476347fb83323adc65f8d830ff632bc0cc803d01ea3154670804500d20484095801d1ada396469c8df09b071ce47d581990c32384475b8cbf1afe3a7a3fdc0f518aa00640cc86191c2211b47638e9f0b2a0f2c7db419981ea315469281990ff505d6142817483330664692485d9e9605ea0ccc1991d9203d462a86191c22373c2c490911d3d066607a8c55003618647088ce1008a3a7c2ca81d11c6a422c3bc82dd033201a230cc6191d92217407a8c551b8237c400e8ce1008a360c39d8f4f1b4a3b4409581251b0a3b1a3e1c56b0f85370630c81b51d91211e33c82808c33373c07a8c5519c2011430c8df31cf5186607a8c5519c2186471a80451b9e03d462a8dc100d20b743f788470b5d37066e780f518aa006c6928eb70ca211b47638de901ea3154034801d025637046f84ecf8abe33ba6f9c01f1bdf15746f5c069207e1cea6f4c2dd0fde16ba6f3c587079a00742af86709b9b07cc18d45cd8b9a07ca30cc61903763b2230ccce101ea315430c8dcd01ea315402281af1be2007403446198c3206bc6f8461981ea315400e873b1e9e06dc72c8da51da23e7c692846f0c31378e2af85830c8e33b46774ddd8032011403447fb824a39621f2c3e501ea31543fd8dd180963a7a3fdcdd101ea31543fd8caf0b5b006403443e59ba23b3c1f28ec90b060b743f78eb70c8a16b26edc0190b061914338c67100d137461f28ec91b9f03d46e68c548ff70f9476480f518aa1fec6e6c3df1d6d372620283929b8703d40348c548e5700d40a1860705061cac1ca4dc1836239623fdc7fb1d3d36fe103831a9a73050c0678bfd853603c23fdc0f518aa012c76783e51d92160c69c8017007200dc01a8e7b1be234942ae8bfd1d9e0f9476480f518aa012c2c187fb07ca3b247678ed30c8e38d431e855d0ef21db46c78f6f1cb207d41c2826f036e08948438e109a7334e4168438188ea3b1c1c08ed09a7301dc07a8c5500963b3c1f28ec90b0636fc00d8d2521b2101475b86451a7136fe07a8c551d9e0f9476485831f6d0a462c182909b7b37c42b583949b773fe43b243e581ea315474f81991d9e3a7c1f28e351b761ca47084dbb9d9e3a7c2c680f518aa06d46f88db7803a3eda6dac1f704a936ce2b48cee997f03d462a83dd07a632fc7634db1828640326d7c3d31d6d36961438da49b5715bc2df4d8381ea31546c1806887cb074472c83e51b073a7c07a8c5507960f046c14da98ad60e4a6d2c56902f536761e083b287cb03d462a83e5195e36747674da38ad6426a6cece9f1b37163400c8fb69b330fec2e74d3584ea0b621f2cecf01ea31540e881bb1cb238440248d3519c23a7c1f287f09b0f056439c4d3580ee03d462a811f024a35b46928157006a050c69a4d83824a39ec6c18ec698ef163c024822f103301a47e4819487233c7c1c847fb8f6a0eca30cc12b1d8d0f9607a8c5503330f1c75b40f59d3e066472c80f50b0e0f9207ac1991cb203d41f2c1d51d9103d63fd8e351b0e03d402e80591c2233846eb87e10fce366207acc77005a01bc6c380f50ff638d41dc83e51d6e39ec6c5861910321f9a6ccceb71b1719441e285a898ef32bc0cc8e590ff638d40e481d5037a37c47648e110abe16246778f4f0fd23adc3288c770b5132f60278eeb211531a620283b320d60e4a516c04f197920660ac8e108c330f443fd86191c6906665168e11033231a440c4cef804607dc0bc4c6981ea31a46f885690ad633ba634cc69039a3b2240ccc691d9228b470888191ada36243b98f4f1b1607346f84d8b81ea362c73d846b08da3b4469282891f39362e6cc80f4903331a476487fb1c6a28b470880f51d3e015c40c8ce121161dcc7a78d8b1cf607346f88d999b1e00ac692817b050e11bc7684d8f80520a140bd4d8b98d23b2407a846b08da3b4469281cd05123e746f8481998d23b2407a8e9f07d228b4708805700b61fec71a806f002e00c40168df1195e07dc0bc87650fc23eac6ec82af0cf620626c4c05321bd31a66348e9e9b0f03d42ae855b19df39ec2358ed098d331a41e28eb6997b01cc7864c6981ea31a473d846b1da2156c1f28a2d1c22015c2c485ab0fce1f8465e4c69945a384402b85890aba0efc82b4a2d81ea1fec71a81c11d9231a41dc83e51d3e3adc73d85870c33194430c8caf18be01446708a2d19dd31a607a81b31be231a414382851da236162378d249b0711b46924c6983823b24634805d00dd31a601980311cf631a46f84cef836637c2634c55d0ff638d4015817b1e9e211c3f48c690b5d32d665a87e899db3d3c3f485a899d3113c8624abd89f6444a44bc02b0ad60e54142872b8f561cb40bd40f59d8e1fec71a8e9f0e5637c407a8017006600b473d8caf077a07dc65d40f581ea016c8278ec701ea3a7c3958abd1d9237c402d88970ad633a244bcabd1d9237c46768cef1cf6033c0158d25072a1eac396817b050a225a6bcc0570b2a4132699c1590ec933be02d8cef0ee61ebc0e08e1100ae165485a4cef80b63c7c3e18ce999d239ea676c05b19d30f9c0374abd9be2161c1e4855f157a39642d587e90fce3c7c7a78fab1f3e34943e18e7b19d20a1c23a8ed099d305ec00083b2957b157c1e485870ff6) (q (ReplayFast.packedGroup 6 0x3d3c0bc8569177211ac0938b9c91ab00cc338c02f08f109660398090800b0c1418b821f2106001433881fb09c6134412c842721c2275a3d3c65913e5096633884e309a200cc214803303f609623b4c13511aa00bc01883050626075415190de8ce3138c26889af006600c4214907104b342d44984005800a420c00b81390276284432782591ebe282485a856307a612763d3839284b30014508864f2106005c09a813720e227ec2b286710ed21e1c24e82588ce341c40bc89fa81bf012c3268559079a161c3384005800a44748884087873e248a002c4e309a2109c00281fb00ce420c1828317043e021c06f83c712460e7c1f740df8096019c09c813b170a19346f383cd00e2248c7af83ee810f012c20790b5170a00fc3268de700e100160fd9083002e0c1418b821f09c604d42688313159e05cc2b28cef0eca2c9c21380050096330c1e083c7168e2e4401e82ab14d60a2c4698915010e037c38f400589c61344213856519de1da43a3876503f6005c1828317043e001400b813510b6209420790b5010e00f438f80df14d500160028091223b103c5b14b27964e44460fd8305062e087c27184d1084e216a593d0b5007a103c2358a6b024e2e02567d0ed03f6420c1828317043e138c09c84d102762b3c7af803b039610a44988411164e04945315101826a038446a50fb89a2137c23f4acf83f60c1418b821f21f6138c268842700e2193c4978659159d1e167a787848fef1ed43fb50358a1a40d287dc40f00e143b627184d9086143ae02490aca1c3103c42d50df81c2245286cc7a9072d41c686c9071143143660fb81fb15814336866822b044e2bc2866c4e309b2134426f8a2f0452292a862c13b026e031a85fcfc900d142de1a58374a16b42d4207840b141142d65088411168d427e1e08fb6a1370f6484bc5871f6d33b66768f6ea12304ac5095083827204ec00a507183f227ea834c0f902a11f4627e833d0fa117be04681408bc7178c2f78554a0cb15dc2ba8476a0c703147c9505f8d9a416e2e584e4a0b313ac6c150578202041c00a504f889e12dc23c42a1854236da2f6c5ed0bc21552826c3430a0a1b1c2f983f90dce3e8e7d18422a093026c0a5504789b61354251503582aa40c63ae852ea03b205c76f83591eb2055430680ad08751f3e28e87cf08753ffe227851d096e406c250869b01e640727fcc35f06da1c6a7f1ce6918720f047404fdd87a60f446294fbd9ce6309c1ef8e789f3b0d0c3714eed8a0a3bb27c6c31f049a3e326dbc57d0319092628e843a848b092418582448fa7139c6db87d29f1b078c100462b8c563e327cdc95b05c625c27cbc22304853e361b586fc9eff1ccc3754f5189ee3d4206dc45701b53db619b8f209ecb18447acc3590a261bb27abc4010101370e06e8dc29ea31c447904f4b8aa2417a7a4c4ed0dad3c5616080631e6d3c3633e80d09dfb078c12782009ddb0d0c7904ee989da1f4a769c5f10bca1552768c34d0dd51f2e3e584909d9305fc13b82a29d8f05fc1514eb78c221bb274fc275054d39ee0d082d49cb33bbc36b4e3589b6109a3c7c2bf0f1e1baa708c8170dd937ce13d8df188a6036a6f4c32f09e2174436b4dd182fe0a926e7c44f0941370e34182a69b83018400a4dbd8bae1b421f2c54d07c936de40987970a5536be1ac86eb1b0b3b740aa4d8381c204fa69ec56d0c02153c2df4d25855632fe188821a995f0c2c10d4c5586ba091a22ec45d09c9301635186ea8f971f2c40f4413871a104a5f7c219177f07b43004bbd807a3fda217c5750d320f962a986008703066c120414982920e0402b805517dd0e060a48c0500a62fc20a4c0470092012c69e40f58ad633ba069c05f1dd1023e04783e501ea31545df8bbd085e10b4069801f003639ec2398d2481a7034c74f80f518aa3adc1e38cbf00d1034e1f2808f1d3e03d462a8eb7078e10b42178cbf07022efc5de873b0e723c7c7a78fab1afe0ecc708854100c206ec0da81bf1c6a37c472c8cef003a36940bc817b195e3b440fa828500ee349401a84751cf60e4c20280a90292139406980149adb017c69cc0cf1ebd33862ca819499871d9c6774cbf81ea374462a438181ea31546e883811d3d0346068828087033b242c380f518aa0f3465f801f1cf6006c69283b31d921ed43f7846d070132fe07a8c551d920f342c390491b851fee03084688fcb157c00e873b0e723d3c3f08f6f02f6421c19281e304611e062c38db685fb00743b38ece846316240249087032e09c41a782310f020bf230cc5890abe19442d4438382ae045a0ccc483055e418a047c08f197e03d462a8ce1008a1fec73d801f00d21ce43f086191c221f9484581971c6a0abc69c8ec90aba06641c182f28333023c65f80f518aa338402287fb1cf6007c034873b1e9e0664141829b198534e630c8e1101ea31546708045197e1fec73d801f00d21ce43f087e5211638d40e8808e8fcb32fc07a8c5519c201143fd8e7b003e01a439d8f1f0a820e52393c5891f35023e72c87e5197e03d462a8ce1008a1fec73d801f00d21cec3938199027a050c6578073011e103475b47e5997e03d462a8ce1008a1fec73d801f00d21cec78f81990fca00ec6de47e5997e03d462a8ce1008a1fec73d801f00d21cec78f81990fca1f0c6f883950542159c76847e5997e03d462a8ce1008a) (ReplayFast.packedGroup 6 0x640258fb5009604ec09c8f5f0032010402388e300d21cec78f81b51afe0ecc88c8ad894df1924223439194de1cec02081f703ea0064002804711c615b41c88d9b22622b16562865321ee3ea4899c597027204ec00a839b0b7d44c60fa84e302721364268813b1ebe1094897d0f708610e460fb813902762ac47af8391168529be02081f7008e238c2d6804b00922b740da8ab092af2b140e58b3891c704e409d8a1513be2e145b58019078e012c89788e303ee2aec7af90e1169d238e50a89df170a2dac89783c709c604e409a84d1027644c455d8f5f084a0fbc4718923002a00ec0c48a6f01c2255a898c04b078e0064896512f80960f1c00c8139027610345a78f5f157644b683e8cc2a2430f4c890512b8432152a848d091140d36be2898daea253197c4f94fc980d23f248564db5968e2ab43248db4a24303d478c8da2a23f07dc428511d827204d401d8bfc98d73d7c0ed4a2f93fe2bc456e8c6b145d444600c801f141143ee87d910110ae093c44c5101849a094442f50fb90a221c4129886896cf3bac0ca4b4b96ce0f2c1e08b4a96cf2d0c1eb8b66a1b3007400c89faa16700ec150509f80963ed46ea4def836a270a6f3c3b91bce0f046668b6a9bcf0ee45a78ccd8b2e16fa023c047199a275c1e289d2999b33340234de39a5e0f641ef8b469a5f275c1e889ce999b0f7c1e68b62912f3d3c3f485a68e3f02344284469880a42ca023c041112e011c50886511999011e0208897027204ec00c80471ebe1c7c3288b63168e012c6f740478082225c69785a509c6136426884df21860bf46f18049008a011c5b98add14762a2c23482c103c1299e5a18a8315591c7e00c85a509c604e4268813b1ebe10941f7871f0fc7425c5a1471f80321c7c5b1858700961f8a38fc139026a04ec206840711c6161c00a81850076255c0708a66810b021438f4ccd827204ec5068ccd0b0e012c7af8a09003e1f8e3f190849a5f006484b4ccd93f62834541c04b1bcd225e54189e70082191c44b89cf135e33344eb480d80ae2032635c07318d52a0e00289f30caa225c4e789af0082138c26889d7084a194420688ae912f26bc0208005062e04e4182813b1ebe08644df81f71bc6279c2e288970caa27ca44bc577027204ec30289d70ca2249c1cd80148f4300f430347218ca2275a08ec5c51f95010684f811d15f61c840208b0f213e047457d90d9210600cc018802f15fe2aa444b8a5c823b427c0208b0f027204dc08e810d055e0b041628ad3163e420c54190df1a5e439c02487e9138e3c7c3d0411d823a420a86cc3db160d047608e909e95070f841ea89c700662bfa08eca8321b200bc08e8a5ca1b3436454150e78b0a16aa86cc121138d1e86019802f15fe1e8452e509f80822c3c841909f21b2271c1ef8b06a1b300cc57f83d1160d427e0208b0f2106437c00b8a0309c604d4268909f006600c40178aff155229745838425205610343d5872d02f6038403688e2a13f0104587908321be005c58589c721b2427c03450df8aba157c57f803f1551427e39d8f4f1e3e005c1ca8aff007e427c55450d980962c0a84fc17b08da11ac52e828b1635426e29e838702d9010609c813b00820052838c6db08ed1c8609589c68b8317043904f1589c613642cb84308ce3153c304404180822c2c8388aff140619c44e38b0721360f5c00b813700762aa46d187ab0e8201a4095812100922bec5418f1515a5426e0938a5c8ce3010483884d109be19c2020d07115fe005c50180410b022c0c84f89c7006200bc5838fa9081a426a020d07115fe00145018317060a0104017803b138e086486c90df162d2e461dc8b90a1b315b427184d10ca617142128604808341c457f8017000a280c02090d907720fa45818b07138e012c20690e180d20e4439d4041a0e22bfc5018b17008200c44e390df960e0f4c5c8cd9b1605010683880050ada01041f485bf1722001284dcaa914ba0c1418981d515f60a8c142887ca0e300142b68033007a41c41f1909b172216fa86cc56d0ca616fa84dca5d138e04dc2c0859b15a62c0c02481191506426c2419021055e439a84dc139026e043a5c8c65f16450016841800517222bfc84d9070a16b18fc2d3509b807e00f45018b13155207f452e8305062e087c27184d10626109c583840f08d62c6c155828b122941c601e8a5d0066426c4e34b91800a280c58990830ac610445c881fd20e22aa284dc127161541c601889c7002e2ee41c987a30fc200ec52e8031138e04dc08c812515062bec81081b1055e2b4c6ec8b0297730f4c5834b9189a2138c1c68429000a280c589841121060c1418b821f172200c401d89c714ba2ee40928afa97732ee452e829d220224525dcc38d21f52e460028a031626420c00b8aa90822158c1cb87ab0e5a36e2593c17d21b21db2567c40d10b51da60568d36800b00148418b2713c600c45609071159e2d4c00b8cbb0ed22ea41e88b888ed300148418b2713c600c41828317043e2b3c5a98a1920e200bc5398b8909a2138c214840d0ed12c9e0029083159e2d4c50c8017164e2ea484d8b6e964f2d4c5938b5317222b045dc87391f562dbc6bf81b515d92ee6034804b16dd2e4607a876d0f522c9c6d18b88964f0f4c5c44acf802e00fc019803d20e22b044f18a73159e005c5b7804b00d20f1c5c44acf8e76))))) (q (q (q (ReplayFast.packedGroup 6 0x1a417e87e484671da45248083027604dc03080050466031a535c7691492020c5358aed037601840124a6b94d62d5e4d98a099412278a535c9b313c6012400c8a6b00d12cb6024806893671da452484e30106136402c89b3000a2b3e11b8430880f0f442034a6b8e723eac6bf8b6e94130f1c5b749fb8a2605524d9c13b026e016406349af8ab216a24acca9702422e8249ec4f1065e1b5a497cee106e9238e1ef855f1bb522de1bd88328f4f04d409b81688e430f1c6cd448d9526047c59a4087804a271c3b489b300c21c841828317010e087c02189e3135e07ec24687a7135e278c0fd84e309a2275c213864f081e24ba246c9c3138e279c3218888810f271c246808713ce19244eb40878b8a1c842cb848d0c7a15b401287691366017c4dd80611386274c18b830509a2021c0e582190c0616fc1dc87dd13de22dc7bc408780be26ec03089c313a6272c1588087206522de37880c30c75123639080250ed226cc4e980611386017c4dd89af138e1364186831309be22dc0fb89bf0396272c16a82b111c6194c24689db0942121c4bb48e39386271c18b830d13ce090c1149129127922de39080250ed226cc02f89bb00c2270c4e989c70086136426f888913ce194c24689db0942121c45b448d8e420e441dc848c911308a47dd90ac891b275c39080250ed226cc02f89bb00c2270c4e989af138e010c3ee872913de279c2cc86530f8e12344e74721804a1da44d989d300c2270c2ca805f137626bc4e389df0e4208a44f389d70ca20f143ee840713de273c2ce88e30b8a410c4f5855b1111238e01287691366274c4ef89d7078a271c3288061135e138c18b8305026a134409b821f13c6109c0fd840f124624bc0ef83f1213619ba390c9b300c2271c4ef81df136601844e1804313a616540ca87750f0e238c4f187731e9e3b3c4df8579001204d409b872103ea43740c64721936601844e1804313a616540ca87750f0e1c8412a48e383f6193412a4785826a04dc0b546198796201a023c139026a006c86c8bfd13ed0106015856b12b203d2012c025008e1864020831702720c1409d81bd03660864471801500e22cb41828313005e29ac151828510a5186627184d1004a011c6f7842500820c5c09c8305026a0c4c09d8785038206f40d98219002a00bc03682a31e2a27ec1e8861914c62094070885293f72d3c55d81f7159d256678c83928f0b00940238def14121e140208005060a04d41868313026e07040de81b3142a281c4fd865107a2420c017806d13ee0a8c142895902d219541c54785804a011c6f78041199206cc5ab878513f6285450e8a09171b00ac2af83d11e8e1d2a3c2c041004a011c6f78cc903662d5c18283170432138c2688425036637bc2718139026a136409d8137002a01b478a8437018e08943c28acf07a2379a5abca11168e2e345c2807101ea160c323855d112d1e165a78aad16ae36d43c28ece9bcf07dc55d4cc9804a070402348e3942207dc03846199bce2822023c317061a04ec09b8d37008e090c06340479a6e1864182831711c608640238041027604dc0638fb50c5a217c664865116d53ed627184d909a2137c50681f721851866182831711c6086402380250082001427184d10c3243b46648def084a3ed41e283bb169d3ed609a908300da3c56450882d011a21626f7c139027637ba664c005060a0c5c4718219004a15b478a90f70ca63ea41f385be8c33138c26c89ff13f633247d48619142a0f9c1c884308c330f1420d8618999304e409d8cc9141237be0198014999316541dd8729143a43dc6648a149bcf07dc55648e3804a04e409d80310029011e5b18ae1004a04e409d8137008e031c11288e31ebe2d1c2ca8057032a1de40e687b5170a0efc6bf48e38b2a015c5088025008204e409d8071032a00543b980331e9e03d45a3404795c228440128041062e04e4182830d0276090451f8227002a00c410c911f00e1009601289d716c6012c6f780411422011c47184e309b210c46f390b115c206d489680709bcf010402388e3000a021e1dc8390804b0014020804711c615b4271831702720c1426c813b004a10140438def0862194c87b82191ebe379c0da8fb5081a2d0c83ed0b115b13ed650690b113fd37be09c813b21b23d7c8884087804a1014020804711c60014271831702720c1426c813b135e10344e78f5f043244ba012c0050082011c471856d09c604e4268813b010e26bc4e98fb5137e3d7c21289cf004a0eec87685c50ca618044f986db13d6159c1c987a31f5635fc6f74fb589c613642188305062e05cc10c8041000a011c471856d09c6194c2cb90f71f2a16fa1c8c56d1999021e0028041008e238c2b6808707720f1c1c88b73199b194c666439189c613643068430810f010402388e3010e2834025813902760e444fd8f5f22222824562c0690e763c7c83e83928723012c002856d00820c5c1828173003a0864034873b0e7a3c7c3a28da9141229bc50e8653226643da043c041008e238c00284e3062e0c142688019158a05cc8908219010e10945a190f71b362d5a043c391158a0c1418b817304323ed404390829f6b04e409d83a500292b16020804711c600142718317060a136426884df1f6a0864861856d1b362b127dac0190082011c471813902763d7c7da8b43036a2b7402490e09f6b) (ReplayFast.packedGroup 6 0x2c1a3f8d083031f00240128039031e2bfc5dc818f160600240128035031e297400280470096049457d81bf15a61fc42cb89f9044a26ca3f8cad3162e27fc3f88a32831f43b4023818f0b360024012800509c613644fc823f0865063e0c78009004a00dc01c8017026a2b645528add00960f0403489ab0e7607d478f89e2831f00240128039031e2d2c00280470ada019c50a83ed1999063e0248009004a005c0028047140e28542cb89f9044a063c4d98b790b2620624d9c5952031063e0028047031e281c0338a150ca6165c2b685c5001200943c38037060a13447bc89b303ad285600b804900d21ce43f08fab215a35fc5b94a078012009401c8a06942727fc21d4a07940e0f041e98b62940f2d0c1e38b4693ff0c5c1868243218927e62b6830509a2171432985550c7633243c3c601013a180a057c56b1b1d011e0338005008e02bc1dc87fd1bc61e1a3f1ceeb1edd1e1e0578047000a0ee43fe8b4f07a62e12150c037002902be057804705422d3c00f8005026a04ec5b5804b0f0e2aec10b803701521014562478785422d3c2b5804b003e37aa17ec56b003e04d409d806913561cec0fa8f1f1b9202a2150c00504af00e412ac4211fbd02be0238067000a43b417e80af0002005c00f801d003602142c382550ca2095c2108a6714c6085c1508b5b088f41548334257826a04ec0548217155a29543fe846d07e1095612b8004815f019c002813502761e1c3f180a3014209540fa82170f56111c0574255880a2e7412a47e38f0e1f8c39d806912b3010c4ac47e3800a138c09a84d909a2137c09d8f1f1e9e27e43f18fa5080a02a40fa821713fd27e6033800509c604d426c84d109be04ec21087fd01520fc423581f5042e3dbc8618ac90096161c2ad8069094e362a3c3c005001200e401b8a070f0e10144fc8f1f173a2d0c12a8aad142319445414a07806e002427184d909a2137c0fa89f91e9e27fe7b79097218527e64ac873b00d1256609d8137009601240228add147608fc0634787826a029a17ec2fd1605032609a813b01910bf60258005026a04ec0648005026a04ec17e80a3014210142108b0703ea085c57f8fa515521eac223c72d1edd0bf62c38135006e2aa417e803915fe437c2c38c6885fb029c0fa8dbb1edd095e7ef825588422d1a042c4e3026a136426884df0276430c0428b428193005c00f801d15fe2aa4042c421042e02a2023c0251a6e01840238b57010a27fc56e8d9b15e102160128d3700c2011c5ab80850192444400c801b1406283450e89f7101a156c23a8a2081931624012804300d21ce43f09087019208a47db8b0281930094021858900d21ce43f08197055e3eac186805f09b22dcc54b89590fba0ed408f8bc509062ce435c89b30df902160128043161e28545748bad00323f22023c0251a6e01845ab804716d6285457480192161011e69b8b57004a017c02180470ef20b743da80692222006400d8a0d13f227dc23685870192284a023cd37008e2d5c04280050b8a009402f806100860c1426882550b0e3edc1d9911100321ec42bb8a031422281c3a286510b3a2e247bc8d7d088d095669b804716ae0214002802500be018456e8a8b20762de42ce8b8916f90216012805f00c2010c112808516d62b745b18257210d02160128043010a285457480190b2a2062042c0250086019c09a8a2504ae421c56989ff14fe0bf43288019154a20c403481df0e721cf488e878714b20954065808484af00940218135026e1dd43bc878705ba01a400c8a0302d219441b78256944b28445708019217e421a503ca1513f227fc51283cd0fb9011e0128d3700be00245b7801913f2047c0238a0696df009469b8061000a19545be8ba916de42c45744cc997fa2e247bc4bfd89b20c3418984df0d021b6c37d4ba98b0e0f347db4b9d8aba0e4a3fac5950fe92e262e286f10caa18ea5abcb57079a2dbe1e38b8496af2dac1ef8b6296a73c9436b4a2f945e2b4a59ac6db16270e1438b4aed891225e2567c6db13e52b0609a813b04260282549c059086529ce1dc8068800b00145c44a6b9dd605e2524c02b143336a43d5872d02f1282618b8305026a04ec05180a7006e086a4f1cda9080a029a002c4e309b2001421949b3826a04dc84d49ab8ad600ac3b3c76702f100160028b13025e01845768b6f000a2c4c097805913c60f1c02f8a93026a04dc8939037166904be27184d9027604dc56780c6800b04bc0028a19062e0c1412587e584361236271813509a204ec05380a1046700e4211412f800a2864271813909a204ec01b8233000a286401b8135027604bc54989ab091904be27184d9025e10ca246cb13041a0282097c05913c604bc2468aed16de1f946c3804300d2006c0908a7308da2e724d5cb6f0fca1234576805f204e2922097c005143200dc26884e3025d1f965048b6f078a07345d44769806e420a246c4e309b212340308432891b001450c813b006e1344271813904673d7c097c4231fbd00160418769149204bc5ab823315da01840d78004846704bc4d989e30ed229240418233175212340e38004891b017c0e5848c846726cc4f18019009201a439c8fab0fc21cec78f812f0ed2292409c813b0b1240ac0cb8b531ebe017c5b7906d152504be4d989e300321da44d5812f158229ac5d483df0abe08cc57680491bb6)) (q (ReplayFast.packedGroup 6 0x2b1609a904c85230f141484ac18b0e362a3a6c3d10e992aee1df8c5e95630d5c75b49d387f2274a4e5c25f13952ab62ad90e6847f15a411f4aa980963672552c51120d12a5e1938d8295170ce46e84175804e05d253fc05f220529be0118da294cf00ac65d4a63809e422a31ac25b0c69296619585ee93f3144c4fc49eb86a627aa52ac5171385228e19788a2949313d48894a3b805636a2519c59d171128be02b8ce0944b0f5c82549e78a4a279a20ec5790839288619b8f50943b14147ce4a1987ce417250ac03f2021284e1ac8edf102e144c4fc81530d3603cc251463586d618d40cf8f10941b139c22085308bdf13bc2f74a0789de433c2f74a039eaa1ff410c49ff81d6052a4fcc3590dd527de19784f10eaa3b8c09f8dc3156927be0cd900493d7143c60249e786d203140af49e38a1614ba4e9d0f50849273e13b89589397067c3138f10938f1424275852e8c37042430d49c389ea14fa398c73102a526fe28880f902a526ee2978f750dd50e061b18380936f149c1b686fa936718a405549ab86220c040bf821a92b3090c12380771b81255e19c8cbf0549228e2788140903305043ad88150dad1fc625a853e8f8701847c1477b8bfe1b9239bc73702a91cf60bf826903c117061b690f0883b00dc10b818c8833106420e84e489b315d408e44698aba1e0c80a43b18092421a1c8c4fb07f233a212bc05b1ec1095607c80fb11e508fe145817a831f015c148408783860a9a042c02b207d011e0218005006a2b02021cd37008e063c04389d3010a276c02f89bb00c2270c2ca8043138e00144eb83c30e52332c3ee89e70f6e27bc3bd859d19c208945c489f2810f0214023818f13b6021c09b8fef044a275c11f89c313a60f0c064423f847e43b2054c56b1491021612a80470152021400280870ffa34bc4e7855d13a6161c4e384e309b2275c6c587e71f5610c42198d7f047e270a042c085008e277c12ac0a909c6136454990e3004902a6054818f831e00240168024831f138c26c8a932105032602b89b2815302140238005010e095c1f74085800a138c26c80850ca610c2042c04701520fa41f189cf13a6271c1dc80050ada03244e180850b8a063c0e589bf005605643b287a305fa11a46d4418f800a171402383e907c6273c04383b9026a04ec12a818f042e00dc0504255810e15b40eb8217159e180a064c04701520fa41f189cf13a60ee427184d9036a06fc064818f086219d44f984b72215063e4e589bf005615ac4f588a31b4903260df83e9008e27bc2c883e9008e0f8c4e78005036a26fc015856b0b360ee42b689cb01921f0c3d5872d015e11bc4db40c9939627bc4df831309be27ac34086731b4a1d942e08554815300142b680a913f200141c8804709c613640c782550192011c00280870ffa021217ec02b0ad605e212ac047000a063c01287fd210600b4042418f89c613644e38a1309c61364064c059087502a6002865321d902164e989d713ce273c4e183bb0e51011e0028047010a0ee4501408589c6136421883b1000a011c0648085036a2ac42cd818f0ada171432980a9168610842aa88190c0102a64ac82fc810b0ec4064818f000a04d409d8add009209540b98217010a02a400f840521c109561d88add009203240c7800515620bf412a8b42819303241d8802516c61cf40218005008e15b4506801900d21ce43f08d3700c22b748568b730b8a194c2cb86010fe2155239ec405004a010c1d880c9008e0014506801900d21ce439e87e10e8a255c2cb8d3700c2017c56e8a8b16fa27fc8518b7892af29bc5b943b1808e0ec400c801b12ae444486c89f708da072c8484957800a063c1d8801d003e255c12a8aac92af00140c781350276085c05043b1a1da0ec400280470ada13642e2865312ae18043018405084207d410b89e30c1608fc02589ab20f908fe09d8137047e018406349e380962b145564957831e0ec400281350276028c2ff80a09033165c32985c50fe2420a1d8c005008e15b401288190b8a194c2cb855507621fc63f885c5060a13445fe86f11ef10ec60128005008e281c40c8d3700be01842b685c50ca6012c03487391f56180402590b107623ea453f848707c62b9240cc04b00d21ce43f080250192011c40c89e300c63edc2a0858d143a2a5c661811f12ad281e023800514070e4487649f98b3616fa4f1ca2f219a338240cc02500c242c47db858d15e11fc627184d913f218ea064c047000a2c0c40c80c913c62c5c3f88025140e28823f8c0050fe203240c78b0310321ff457f8005026a04ec05180a1080a07d410b8aa90ad628624f1c00501922c0c40c858d1f6d032600c80c914051fc65818819008e278c1f18aff003e1fc42cc8a208fe3285402389e307c62bfc00f8b031032138c26c8a250fe210c4002856d060a13442e2865313fe15547bc86750c02180c58d840503ea085c2b38a1915512896581881913c6011c1f18aff003e288684e8b1e942b011c4f183e315fe007c583800516062064025856d09c60c5c18284d1140610940348b91081a1cec39c8b171e3e1f842e2859721ee0e4c2aa82190ace072c0da8b1b15f62b4c33a8fd7163d278e0028b031032011c0338b0b07da278c0128a030032366c84f8b17163e281e2cb8b2313ff138c26c8b8913f3030c21949e3800a063c12a4819878e) (ReplayFast.packedGroup 6 0x984177823d0ec6207c4fc8f590d3618347cb423d85de09841ac851313f6054c05680f307020c444f7407d847a01f26dbc0311b6d20161a986a3100a27aa8c3c7091e4546162b9821c868f0d1c1ba5183805e03c2585c35116151b662b786988d170d7412e838a8d0f13c419786d91145151634585450d0d021e04382aa9e630da47984fc9a2fe3f2405251818b8e10ea8bfc00f001202928bec7051e4545ee289835902a545e619e869522ef13f437349fb86b227ea8bac5b107dd10a627d842909b611fa8b9d0211f4d45c65be85549e77149c0628f3aa2df15cc2b782a89e8f14747a3516b818a45aa8b6c60d015a09128b5c62d048945a62a9854f0d75459e25b844f1e4f0e6479351658aea180a8b1c8210dd945861ff8ce898ff38646c681fd18fd36167ac83590a2636128afc5790c0545760cf8244a223444437650a58d9a42928adc6310c6e15528acc10501fe00525bec6cb16f9330e01a80370551173601a8cc280fb01f42e651578a0a3bb486c85c50155362e281833b1b154556293873e9b1f0db40848d8ea2a7113c23f847b096e1ff28a8c45709c9453e19d80e91985453618f8376a2971a5467047618ec21d440965149854615f415351478d3612a28a2c52505a210c40ae910aa2870ffc3044df1999209dc6f84e7b86ca39ea587c275161d450676f8aa495d303b467082a904f22ba289fc1d903c201740d6513d87160d7c0b5513b8a0217cc37351398e1e1f42100c77f040144de1a68376a267017c086513184da1d6a897c039201944b6290815ea2533bbc1bb51219fde0024806511f8a4a3cca88ec3611ba144662d086b6a22314d440f475b86c21c241c546d98eb61b6287ac36121e9442e270807f07fe3732881c57b084543de26e84cf08f143d63848dd0a117165c84547319df20dd2288c5110e6143c60f4825b043543b67f780091fc1438608280ff1fb5437e02c805d048143761888297043543664db80ab0b3a3de2867c2170295426e657838a9ffb1b1c19c8505143a3bb414f82931ffa052a147c339051e426a866c33903123e72861c3390312404285fc7050fa1428e2cf863a8dc3148c37e86fb0c5e1aba349c3390d2617ec370509f8126020284ec60d1eb13bc61978ef097fb3b4c5fe85549b930d642898dc91eb140fe1df8c289dbb0d6476e4d4584ea0b52681c083207d304e6098d030232351240cc32f09e2206236cc8150db1426e104831a969f332469546f38d761bcc5a7509781ce3322678c4c919e1424632c82d0a0db0ce4836508d8b661552845c5990dfd421e7cc8fef043d420e28e84309ec3016c7b0507d862208626f1c51d1bc541b60c5856f054941a62cc86b6a0bb002c06340fd8a220d644f580fd1b9141563c68752a09b0fd420a504b83da2ff281fc535114540de19c818901d20a8a813c05b022540662ce8f4b0d6d404601682188ddf1a6c377500580be3e6276ec1e904823c44056860d1dba27ea7f8c59b04853f2600681129f771a3c2aa4fb780ba3e0a21cc05d08713ed6062881c8e5700ac3954edd9dba3d6273dc1051cf52bfe2818afe9bcf097c0f48de69f530da47794ad38be22b4a6f3c3691bcd3e7604c82189f1b03dc15f4b3989fe2ce27b0c0591a553d4628e83670d6237aa7a4c4ed081e1b5a7a3cfd509413cd61a382e706e93cbe7e886889e4b149c1b68cba9e3309dc06782a29e2b0c441554eb786461b526f7c6b10dfd37ae31486fe840f081c18d4de78c5a3cba6e0cf8d063e1df46e041f183e22ff26f1c4d1094106962918633034a1bfc2cc81dc998706141514cbb998632ec5a14ddb8db60aa26e8c6291b391b962f986e496cf014c5b34b1f807211e2410cb1f1041273e1848311139d372676e81529b7714943168dba9b87132c26d84289b831e6c1bb4dbb818a3cca6dac4111c75317e31c8c5e9b530c241514da38d9a07b418d4b35813e2cd26cec5230df933260608cc89b3705fc2e8868312ad3666061908c9b0f04e413b8ef2817f13c41978d87027d02e605f80b89b1f1ac416c4d8b81d241226c3cf091569360e7c6877f8efe1d5a6bec1891fc12b867f780091fd9081e19c820715c134be07180e900292d6e27d8b5a88570e642154ce186763fc2666c5c50435332e19c8311052a0862664c0bb0029330e8868f3d00c2170265dc7fb1e7a018c0af4c6986220c0c15240b98172005262fc36b018a3cd2602c33901da13fc0a5821705512ff61ff85ce978b09dc00a4bb99de609e42aa4bad89f60e645818476966b140c0a546af8d5e2cd25d4c4fb0845134626d8430891b1344271848d084d2e4601c83f2971309dc0718df096fb09e418d4b798a9a152435d4ae595ca0aaa5b9c4ff02952d2e19c8b4a96df018c79e4b6b9dc20dc25b1c01302252d6e1cc842296af01f40f94b4f896e373a5a5c21b051e0c6a5a1c52706da1bfa59cc0ed02952cd63548554964707b46cc4b1f8e6a0dd258dc5bd04c619a258bc09f15792c3e1b2831a935709a40bf89ab05452c2e07e851102a52c1e19c817f04d23492581c4db08452bfe19c80ed013e052a57dc5d71e912bc60c381e095d3061c2aa4ae586220882570c14305452b7630f86250aa92b660bf81e095a70ce412f818b03d2086a567c6210c4e1552108c6c5042111a61df8468831f0f140c74ac98cc62cd24d7c589135d))) (q (q (ReplayFast.packedGroup 6 0x14a42fa80e90e3205ac1bf826b067204d42f685f321ba081a570c4d709c210c22f9c0ed160d0a4e8ff85ed18b907c60c4911501d214a40f88ae102d60a4c33485ed16721a542f991fe967317b405e80c3052619a42e880430e320dfc59c8ff107f248141cc83ee9fe347747f64b398bda13fc076833b22ea1ff423c84d308a600546c5903095c314a407481f1031205ac149866901da13fc2f68ae108420fe421883ef09a6147425e847883e303a40c491150cbe45e40f883f909f6444c5d48077074a0e648068b39018647bc5e24b398a521c641bf80ad08623fbc28e912923ca2ce427488bb909a22ec44780fd11992ce68a0884a83e314a4074865f22f21c641bf83310526062488a8b3903e205ac07685ed22de47fc7f6868f0b9a15541888ff0967314a40c48ae102d617b619d8b38831314a407481890527198c1c485ec8313062488a8185830a07820c4c65f03120fe45d483a50525062629480e90cbe45e438c81610662199405d9115212e451410e8189052545160518189197e173284bc52901d2197c8bc87190662199406080c5222a16cc8a281ad03ae06160c28293a12e0a4a8a2c0c5026e09d48a251158a52154c88a5205a10612f28f9c4b1114d09de2298276822f114c08b51e187b2399a8bac3f323c20e7c36685c919752c3e09b8b0e8aa714a41c3855322ea05c22fac5f522f145d607689ff052517b68bc87188aa70e1c074852902e205741c380c50aa6481419d8b3909fe03b41c3871922f21a548a991f30bda41cc01c9174a40b1c6419d8b3901da45e434a91f3007211f2901c21b006e028a89bc323226d480645a843d115547fe6618feca3fb27240908a849947174402144d189a212a258fc1f903ee328a41ccb1f107147ee2d981aca3f315bc2b982a49ddf3bbc44a507fa0fe229a4c5c6a3131547de4fb884ca3eb219443b824d113d437619c90dc990b132464249bb8a1626ea8f9c5050bea17cc7f6814a978b0cec5e28d2f054d47c62818422a283143481a852f06b20d443ea914112f921164228838a3df1a3c32f85b30b7207c42aa51ed9eaa0aa2422c82314b221128f5c5d10cd141fe21e88b0a06310c476a84db099a182434b847e84ef09dc83f46718a9219c20a8c50d20620542437c867161621ba8f4c6970549479e27484e71165479625684b1132547861f98399073a18228edc57108ed119e0058009018d1176233845c9b6b36d472851d98eaa2962692ce7f1d4e0f3461b47f786723492155c30905fe0aaa354c3670d52466a30bc3b70fee185a3aec75d02a54676286903102a531be364827518dd45561888303055544a602f80611a8903a60748709221714a40b84eef90da093442d4eb789d23ada772cedf1f2137c619d813519772f1418d4b179dde0de22fbc5f7162d3216266843097130c8c8948eb696c732140fe8d948aa70cec09a855316ae2df258fcee9109903a60748709196d03a631480e901da0a4c168449b8d1e11fa149c1571be103a64ff91e101d20a4c24d86290a46479224dc0bb199245645c4429384ea0bb48a740e98c524554291862906760a4c2e08b630a4617043148b430676003400480e90226126c24c843b099a2c7c0a5429386760a4c7f68b388527148c1b68cbb0c522d0c36482931dca1ab435391da9dcb0cec09a852322d22d5c5be86bb23b2422c772429386da1b24885836d01d218a45a1833b026a1b248b48b5716fa0c6c35d8293167214a4817803922ea46728f2c5c1211e45628f1c4ad1315478606291df8c520b428eec03703c1476e19d8135167213fc6618ce90d2e0ffc2aa510b81d20cec09a8b3909fe113c01c8ce908fe0a4c88551d9867640bc59c4b6396c608b40528b3896c7423c82b422d801e2d8a099c355026608b28ebca591df245327bdc4fd0a463dec36f8f211f1e0bfc31986fc8bdf02342ed85eea39b04dc8e6815e9e0713f47c786e2857b2ac47818afa845b3b7c3c68791029e08b415e4efd9e061b5a19ac3351df947560d181dea3a714147bc4a67877e299a2bec57d0d3136761b38d9ca3a30bbc1788280a0bb016482e806ea39f15e40c651cd81aa0c6a8e2d1c52265472e2b681d89f3b06047ce51578686455a06ac2cb01a947260168fe0a38f147c37e51c58026004406351c385020c6a06ac0d5238319f41404b35867e2cd24ffc4ff067e02644ff51bf80c63ce26fcc22f1bf1284e28e8a12a37b0dbc0b751bb8212279a109c21304dd46e619186d6a36f13fc674517fa2fe438a8dac0311f4d3e3613882e51f1944fe2a48579227d130e26186d69e273c4c2e2918a8ef70d043bd51a1830246825b5c2e316d546ce1a0831aa363060c0ec508d8b7242328d7c2190b8a15e430051ad86ce148c8d1862f0dfd46ae2f485fb0d5d436686c8f20a35318e48cb51a785ca0afa86cc5e921b1469609b83908cf319e434c51a38a46155435786330dfd03c601a80f0a343027410c519f8cfe115c140519d897a11f28cdc27d05ad466612d819b06c63b728cbc25b03360d8c7885163869a458a13fc6cb04fe0c6a8cac013001a028a8c9c3330bea1c3c27e8f20a3230ca457d518f85d21cc454b518d805a028a8c5c5490c75201607d88049b6f07646db81dea31319d435b4def86ce37ba7cbc35b1dfb0bbc1c5477f8e0226ca2f7cefd0efe17ba11ec3630336) (ReplayFast.packedGroup 6 0xf445a2513596ca0efc5a450fd879242061e28b829497292c1df83c91699292e5b483d5168928de1dc8fa69467156c5c948ef8c8e2f22028c02900a20ee48da4051839a06cc57581c916662a44158830f06320714018802907722db418a82d50fb6443c1208b11148e089c26b815f11de1de43da859500ae44d2014c1cd00a22db402881cd005206cc0ac8aea80ab1f6c5b6405180523eac3f081c900a201545198d7f151928ce2c48d891afe2caa02ac1b300a200a47d58a8121722b7c02a83b280a306cc85c81b3038a00a484087e100a228cc6eb8195032e089451b8fab0fc242b40cb82af032a08946eb84e10d96135c26786c909ba43f435f859d1006292a87ec483076a200c51e4a37855e072487e8803146d43f601487e11fae200c5274a3380a206cc0148fab07662b7a028d223000206cc0e281c90052420451987e91e3e1f840288057245a43f4915822916ea16745e58b45173a489c2028c7d20562dc45078217205d48ae0c982af100543f618c830f048616745e590fd168901460d99223039a07140148fab06320c3c028824300b600c4037859d17961b2c36483eb1463126435a405195be0144518922b1001488e0d981c5039200a48408fab0fc2488c9168adf00a228c2916cdd700ae28f2911d22924460894916805703260acc5bd522d862a0c3c16b8adf02ae0444915c483075d488e18a830f244548a6595805715ad489e571805716c9488e16b8802a1032b541cacfab1afe2c12014c1c9038a06cc0e687a30fce42045888ad515fa16248338b1d24462c849138b0d08d62c042ae839508de00a452f52278b12419c58e86cd0e4e2c042d790430b3a489658c86451611488e2c49067163a16ac2ae8b0108d62c3486d8b04a1031f9c0e481b3039a28cc5998aeb16da42040e681b303921f9c5198aeb16da03240e68bb316da06cc57586cb0d9208a45d79033055e3c1a5e5c6cd0d9615fc2aa44818902419c5dd4a33a4462f2c85c8a33044a489456f8adb0aba2b04571522581922d14842865116c928ce85c8a3316562ca42ae8ac1165d42e62c3858915bd28ce36686c9090242e42ce863b0c7a42145aa8a3316c142e685c922516be2dec2ae8ac1172948961598fd30aba40cc5a250b995be42e456d4bcb8d9a1b2c2bf85550b0216745e585af0ca22b8a5e5cbcb244a16bc3288b9521b62d92912c5af0ca22cba5e5d22500ae2f2c5988b3f08d62ab459e4bcba0ce2f2c5c18ba50ca2203a5e5c46b1796203c3288b92a44b2da4833846b16ed488e7b88d31171d48865b68b510782278290fc55d0ab62d7290ec59514c63bac17e5209866e482290dc05706e148660fc817898eb013c113837096a707e463a48b38882175c5a948af916623142ef88ae9167176c2ec88b2a17315741df9014852b165c2cf81da81a30a540684fd38b1216aa7e0c05521713d6e1dd840b0ac60ecc000839286e316247e0413386960c74138837102661e621a3cf87068d0846308821099df0cb42ec8b52964f0fe47ad47498ad62c9a3a3c02f1f4d096601181f704b21d1c3a485410eda33ba3a3ca6304b21d1c3ba417d80460a1c0be4fd18b2a3f4a7bfc02b050e3f446d24ed1869a143c7bf9136904320847684f758a1a14c47ba89f8a42f136c2668476a42b14546e7521389a614fa908c8a5087a22ba0f8c33103e20e2a450c4431141483e0388ebd050e395a84dc33321354836185838a9fa33f442a2520b81ee0d448ce52098e221b8a903c4f902953b9e27984b51dcd2b9619c817f15c948168328601028b1b340a250a7952e429c4df480584e220128ffc2532299273e13c915b139d47be19182530bb239648a651ed89d620ca8f2c5290f0a0e42372c3370e1e1b928eec6330a4610c22fcc5f90d221b9a8bac7050e9d37161ab89ba851f04d414784cf1b8908fe013823ea0b30c9c82c5171862e010c2e88305043d451600e80708deb015c37a501d8a264072204c05f0811281e1958a0696a713a45a9473186421cc213fc13904fd255e28589570a5d450661083d118892bc61958140920b331c21847318e620502268c59909a117ce285850d0a1224120c2c5290be605bc1c485f30a5205bc8a081850c3e18943168659070e2bc413a9144a2df135c2195145867603b4670914903be1a3c7e54af1867604d41bf81df035a2bc4007855516fa2b640f951418be63172894c50b0a1a213a88acf091dd143761a589bea007018c8014edb93ee228c1888eda90df21bc41d50978a3a1282818c00f001202827f8c75d0a613eee01c83a89c2303b43fb4bfd8aaa07b45fe4dc586720a6c8674d7da3da11fa0c2c18505a117ce0c280e90a5217ca663c4db099a11ea2f9cb3906be0e1c1c482d10c3e189431686591a562bc42f9868f15b917ce0ef8555221a17ca59cc71922f2195416849579c221f522a9c50b1da10c26200843283e30c2417f82a48313142c1a68f8a8027004c00680a4830b14a40c486550c4a187c32e81850aa607c466389570316155413c8ce102d517ce13c8dc48aa7062432e81850cb2154c56c42938672086c6be821e840f14143734185a22a062432e861f0c4a196432a80e922f201f421685290e320cc41bf818503e20a4c2468ba9074645c20f8c6971f75062629481f10bea03a438c826b222a062432f8ad8831307c40c4911515c2)) (q (ReplayFast.packedGroup 6 0x83e4ea89c5056640cc4ea83bb13b1021e0648149005216940ef8087041e27144e889d50aba16240148057077e20244f882890e4e421483389dd14c227b44fa84991ea627a2144c3bf00ae08ea107c087005216940ef828900962aec1e685870836083c2d7441b879a012c11d4289810e0a245a2420f892e18f41078b54851300a42d281df0aba0f641068f1f0fd216bc7e9863d041e2bbc3258ae2841b15741ec90aa810f032430c80870512106c0a48543019e1a1410686710ab604ac5d14671879a3f4c3f7812b05ba1bd46ee805f1485106e23a8542841b00a42d281df08362f2c36385590ab6288c5dd820d084219c220dc0c90c32021c1448685079a106c7e9480f95ce049c52d45438256049453642898c32021c1e6804b0512150c2358af48a872f2c2c084468513021c30c80c908d62f2c2c0846d079a0a240928a768513106c83340878c3200a42d281df019205244e2854308d6015c5e58029060e0c544f6855b08da26e40438289142a09a4133880f220e27c2407c24b0d8e1b2434d859d093227a4530896512a6259c76889628a8700a45e589dd0792436c4f8859d13d229842a146198052275401485a503be18645b8820f0cc62dfa3b8c2b311191a160958ae68c33156406480290b4a077c30c8bcb0b02052456f80490d0a2dec3b887e70fc2065c157880f02562da2407c6c909321ae23b8cbcb0b0215643428b7b0b3a24ec5ba4685a07241ea30ccbcb0c7a083c56f8b710092156431f8b750b3a2dec40483e1076b2da4236812514d1032659580c916522f2c01489cd076a2ccc0e385b30b32165c57e8b3f11ba1de43da8dd516621a945a043b581922ca45e58029139a2b5c02485a5079a077c1da823b135e2cdc107866316810ed62c0863d041e2cdc11d849681932cac0648b33005211a44e640c98052273459583c115ae071c57e80c90b2e0ed2064cafd15ae03241dac7291675032606486591681032636686c90c760894064414980520c3c18a82d50c32071c0a489cd15ae2ccc54385890d0a2cfc407897716520ed43b88b2a876b1b2c36490850c7a083c78383b5166d1dc62c480490ee125de5e5859d16762cac01489cd038e2ccc5328977167929962ad818f165d25de090846b16611a1630c81c702922ccc01489cd0d0a203e1e68b2a8d0b1a6c34243b58c7e2cea0a4c619038e05244bb89490c3205244bb880f076a2994107858512ee41ec3f087e712762a12532c9770c7a299454485ae94cb1f9c3f0907b0769203e0a4861912ee2a044078af30cba2be2407ca650092203c544c3df023e2a3a540ca65041e2a042ac8a85823e2a52540c5850b4e1f9c3f08a8520f62a02542c3b500922022532ca6507692a061e68ade94cb18f4107858500923f5c3f087e7023e2a5424b83cd1519083e36686c7041d25de0e3802913c227144de89d50fba25dc1e489dc94c31b34363863d0c7e2794107c20f22bd252608f8a9082930c5418782d5005205244a44a53879a0f645a249498d961b244a486b713e1252608f86cb0d921adc54f4149805205244e283b5823e2a020a4c029029216744f8811f153d052601481490c32071c18a830f05aa1b242d18949056226f454886b9151a0f342c084d709ba120c25083b50f5e1ed478f87ef20ce2a6c2359045151125262c081c70052135c26e81970ef21ed44a484830942294c546811f13a9294e01483b512ee0f345489221023628de2368a7092ef00a44f089bd077e046c4e8846d1371252636486b89277156485a4619862a0c3c16a802909ae13740ef8051129216042d98597095224ec4f88b3f15ee2a7c5bd8619174a1a945e7493b82920c3c18a82d5127625dc4bec319061e090c5828adf16ea1e26159878892ef0c6418782430d9228dc5408af3056a123c49f897d0c2225da51bcfd705661de43da8fc1153224fc1148a8492770c641878243062a0b5457e8ad7150e2cac59d82bb091e24ea4bdcb61078227d24a4c02903be23be2b987ff8d9a1b2c2aa46a58d8e1b2429e87148d0b2b5c5438b2b0fba2cfa153c2a713ba2da41e08b4c854f0a9c4e883cb16890a9e1de83d713a9014636586c920d100a60d981c5039200a40288a37054e1a1418a830f05aa135c36484dd09421ae2342c685179611b43ff8b2b0d4a2a323ffc68508da11ac1e28a330b3a0c5418782d50d921ae477387ff15fa297c08d8a848fff42e436386c90ffe1f843f385a70c7a1c5447747ff91ba1ffc540811b14b5237656b8b3b245242b23ffc0570fb62a148568a988d0b0c5418782d50d0a0efc5448adb16520ac45808adb06321b2c18786c91e0e090c5ac8789845224fa3bbc46f14c91a1685c8315061e0b545958b0515be2a345a280d70aba1f843f385a70d96191c5bf8fe916e90a9e51b805100520ee40e481b315da44d426b84dd095200c418383150afe0ea4235846d054e063459a8685167e2a7c08d8a788d0b0c1c18a82a7061e0b543428ad7150e2cac53082bb091e252407088dc8d0b42e43428a8115be296c57a82b5091e0a244a4468585661a1454d8a53151a156c14486730ffe3762342c0d70eee1e24342848f0d4b046c534468585661b1c08d897b12921a943428a7695db135c26e84a9062a0c3c16a90fd16d22cac56f8a8d16f60ac4576493b845224ea51bc031146e00a289ad135078a) (q (ReplayFast.packedGroup 6 0x10620680408897441423c44478b8a462c300441d89ee482220dc4871545101e1978efb12790ed629e844a87071624328841c854f138426b8a92853b0e2438b429b8d961b242d082c30d6d0a4600680090582044a11ac6cd0d9208d485140c994a627541df89d0807f3ecc14889d880532db45a883bb170d006e5b490811735006601f801b003206d401489d516da0f7c5b2403f807e006c5b2408792922cca01fc019010e006c01f81b1165604ac0928b6908de29a2043c0870ba2032401f801b003206c40d781b516562db458284810fd23c7c095812516d229a42368b45003e31f2043c03f003600640d88087165604ac1da4087853a032401f8019035e0a6c2bc8b55162a021c240429b853a032401f801b003206bc36686c7160a2ddc5a2865120ce007c20387e9141e3c7c7d2840505362dc214ec01b003206d45b640c9807e006c00c81af036a1b3436585811796032414e838317550a7600c81b5035e06c400d803f0b022f2c064829d168a1b343658585054e0e0e2bc8554854f2cdc0478bbb0b5e1fa478f8a25023e2e7c11d8a94853b006c00c81af053a00640d781b50d962c445d586490af204745d740c98192193c3258b1081932d142a0801f0816127201fc01b0052275200dc029003603244e889d9003206d4014801b13c2157401f8587035e27243288ac1080e1fa43f389b11e3e3eac7ad82a70af22792153c5870d9a1b1c7bb8f5b000227945ce82170705032600c86cd09c21b2c26b857f1f9610c201fc019036a00a400d89e11f66276200dc019036a03241538019036a03240d88b33009600fc22387b70e82106c00d8a71041f11b41074447807e2f2c2c09088807f00640da80c900962d4400f803f083700640da81b10a862cca01fc04b0e723eac01f90cb176500fe0259099007d0e0e2028608819300640d786cd0d960f34064857f1f96106c2d782ad16123dc45c742ad8ca2191458c40c9803206c40648469165103260258abb019108ee24c803e819303245ae812b024a1ddc5a6420d8d961b242d082d30d7d03261e685870096111a01fc6cb0d92168435a40198052006406489c5007e2b6c2348ade83871fa42d740878fd23c7c106403f81922b7c01f80290192271404381c315aa00640e5804b04760fc45718651091508ee571823b15ea156c1e6804b15821fbc16e8069003611b452d40c9803200a406480870b12070c4e484a70fce1f846eb89b50b463eac15689f1207626f44ea80570cf60e0a2d1cdd913a90ab62d182af058a0ab44de45a38d961b2478389d51af227a2253c0c90052021c0e189c90032162425385a70ab608ec4f6457d93b20f6c4ee44a78ca22762064c0190192129c1e6804920dd129e06487e10fce00642c4808703861b2c3638727094e156c5198b1d07be34c2253cb6507be16a414ec65116090a6e10b86088193006406483df05230f345b240c9810e1b2c3638727010e070c00c80c905220a6c14e80c90fce05645a2429d810e070c00c80c905220a6c3f48f1f243e42aa14dd21f009242b42c48197055e16a43288b93155a0a6c00f8b2d20821cea14dc6cb0d922d7c7838b5885231624580855d0b5615743c1423b8d961b1c39340c98032021c0e180c904762f2c0248b0505220a6c58e42918ab62ab4590859d16320a44584429b88ea11ac52f8127161908ee02487e71f563ddc58240c9809200642c48087039642b40648b8f0ca208ec14e829b178629d42ad801b083b16a42538b2c847701248568dd7149a16240cb82af0d9215f45e38b750b4616b450f841d176e26bc3f38fab1fa203ec54c805f0475168e39c8fab21aa3f422becbcb0d36168a11dc049083a01dc5db8f5f135e033c3f78a7505ba1fe2064c0191bae2f2c2c48049032e021c36586c70b3a1a1485785ad019208ec3388aad0ee21e2420e857d14451e2636586c70afa2eea3b8c57f0d9a1b1c14e817f1776288c210860884770064043804904761a12064c0490b5a0abc5278b95144e1944034801b14f20a6c20e808f135e1f9c7d58fd1090603ec0648a9e8d0b2f2c2ce8dd70d961b1c51e8b7b20762a3434282dd0fde2ab45bb8727853a15f2342c05f009216b40348a0f003601dc69c8a688ce319344d7444b870e1af21c1c2af218d00661c18087039600a44f08aeb0092070c58886cb0d922e1c30c844b175e2db481990b1055e007c00c801b1e0e2d4450b8a71176601dc15d8d6d1521112e36386c90b1e08a4856864921ca1dd41b78745089614a438c8bb48c3313848b74383810e072c014814993c20a9c5b640c980be033c1c140878292021c30c8bcb15d600a45b692210332032230cc0c90b3a2b822a1cb6d005201a491083cb024a28dc5cd42a7878e2e1a107c12b17350326043814915d60324187831505ae1dc45d941c7824a29c20a4c20f0192052418384d7061e0c5426e81c711de16cc2cc85b50b2e0b5c1538543093e1a941c5897105ce260a2a1c5430d9225c44cd89930d462f3a2a1c6c70d921c5438b849782ca0442153c315061e0b5c153897d16f50a9e1e583c7172e1a945c14289a05a3f42107c0870192052401489e1038e0a245e5820f13a10a264e289c906320c3c18a85990b2e0b5c4f882430f1227a2107c38d13aa271436586c9041e27c40cc8a31054d06662ca80570d961b2435a81990d6d) (ReplayFast.packedGroup 6 0x16a220dc64d0ac600ac0fc8cec851300645c58ac3175619442b583d1051216142c4808f05362bba144d085041b02143f4419983f627f207ac0d70d8e1b245708659070e1c5a06bc19901ea2ed45bf80d703aa27d41e38b96833303d45da80d7033206fc57c419981ae2dfc07a8bb50d9a1b2c0cc8bc90b2e0744592855500322b442b8856d16c21dc45e0419981ea2ed45bf80d703a21ca459240f596fe0064568855f01ea2e9c1e48199179e1214809419996fe03d45d383c901ae1b2414d8af90332152410686b9055e0b1420d8288841b2dfc1068bc901ea2e9c1e4801915a2157c4068b250b0e035c2418fd1039e18fc00e89f4841b2dfc07a8ba70d96135c36484dd041a2be46f08b7f01ea2e9c1e484d709ba2f3c24f8992841b0f2400c8ad10abe015c1068bcf21ce414c83b420d87922ca207acb7f12821bd44fa80d701ea0a6c57c801915a2157c5bf81990b3a2f24406820c8deb035c07a829b15f22dfc00c8ad10abe0f340cc859d1792063c5cb463f80322b4436686c70f5e1ed47a787ef1ede12040fa863d0c7e180c5e040f596fe03d44fa83cd00321e0456840f5979e035c3ee86f5037a03d237ac1cf01ad03d65bf8af900b600645688b2516561bd45b090e3145634cc07a46f580b60064568855f08d62f3455686f50fd2033c7a787db14f91f765e78b7f1546244c57c89410fb9244e0de80d68fb7006456880270d961b1c0bd823f0506401c5e6420d839e2c9206bc7db176a083406b89f5168200645688b7f0abe00741e6901512e20b9465a47db9682035c4fa87db02562e9a3edc20d0fb601445e747db9682294410680d700321b343658307062a28bc152895b129a0acc57c859b0aaa2dfc2b8897a841b2dfc10680d71682006456886cd06321b2c18383150fb62ed42cd85550ade15c42b691f903762f344bd8bc1164a086c14381f912251f6e00c8ad10abe035c4fa83cd1682007480a812b024a1fa45d38a7d1e9e36942378bcc841b0abc5a0801915a2035c4fa801d061e1b2418a8af905ae0b545bf8dd90ee63d3c6d2812b179a2e9c3ed849902f6446c2af8bb481af2d0410680d714a2260c0e08a318d960c3c364831505ae0b542cc8a30945f006436583070d8e0c545174a5180322b4436586c705060a1c36c8bcc9307035c1068019060e1b2c3638315130628be53086d8930701445e78b4100320c1c18a82a503822be4159894c8fb700645688287050a1f6c5e64941878a2e5a3edc46f14f9035e00c80d703b22ed4183830f01ae0e2c59286cb16fe2e5c3ed8651078a25044ca8983049a19bc33689290be204723edcbb500322d045928307061e0e2c3658315172e19441e28995130619bc336819b1f361364152420d8fb62be436584d70d9213741068de1093d08365d38b7f145e29441068bcf132712144c94a51974e2d040918aa2945f1b3436583c9077a2ed45b0859b0ae215523edcba716821f6c5518b7f145e201a3edc0d7164a2e9c3ed87790f6a2dfc6bf8a2f87862e5a3edcb7f0b2a37645178a63055e08944018a5081af1f6c0e98bb503722be455c8b4100322b448778a7d1f3e1d943f080d715462cae7d3803316c20efc5bf47db83a62ed40dc8af915722d0400c8ad100b62dfc55183bf07921f6c5b08ba70ee63d3c7cf846d14f92ae65958ab903a62ed255cc01915a2157c5a08b2d14fa2ae47cf4b318fd23f4a597c5490d692cb65a0802f1f4e2a8c8938b7e965706e457c4b298b3a0662582c2e914492bf622784b508ed2bde10f821b00ee3cb257ac31106060a8a576c54b0aee1092573c57902391da63b4802495af003480f4ac195822b5c64f840b19252b5e20784111ccd2b067548cab081a39da15fc78d0e6a0afc17b8374957714840b74a27869a142c2748a2692c70c744b14a9b86421682543c35b150d2a661758f68952b142c558421186ae0842547ccd11bf238e2546c35d04ba3c42544c70519812a1e1758d34950b0d644df4a8187120e1c0f046f986c21be253cc1fd03ee38aa53bc35d1e3529d600c81e094db1cbc36b4a69803201c40fc8b0894870c645214a65878a0f7c60e4a6188de0a8a52dce731d160f0462147c586621f12529cefd1eb1293e1a591fe8ee305643b287709487006410d4a3d9fba3ef2064c0c9244117be19585ee946f006418c830704ba086a3c4c25d0f1128ce1918afa944f0c8c7c449b989d626e2512d0dd1dc242da511c3490a1212b47c448a1a42211044504a15879a307a4f8c4ad01f246724f6cf8706e927760748dd0939b47643eb49bd86de442a4dcc52d136b3c7482c497d86aa429a4bbcda90715259e50e86630dcd258e174837492a70d0c0a547c585d61f124a4cef9027d24ee1918f3491df0d344dd48dd84ba3c5a404c51509411fe67138d9103fa32023c4c35d1f611dde2b292188ee307e417e476783ee32aa086c16102191d2601587488e7714341a88ff0868f0b9c19183470a651ce61ec903e8e4f13ec21246bf867205fc78a8ef68aff15fc7784685a22a296233dc2511ecd19c6198827505d627da2d7c271234d168e29e8e728b430d341ba4581865e1d547718f49114515fe784893c8a871a0c06e80be8a831b241c844a7810620620c9c02d172101a615982290325011602283df00d11276025801d0ecd12062af85a888d30cb42ec84e90dad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404280f5033201040c782330b123d3c02290ba829301041178178808b035c000808501ea066402080df031e05e411982b70572052417080190d821b1c3648045133a076c1c2898506460dcc3cc879b1dc60794496825b04d2250c4cb81e70c1e26b43c841e583ca17542618790808b162400c86c10b561f9c3f787e105ba0ec430981e7171e2b1c4d6801d02f63dbc0228325046108ce5718af3046a012c56f422f8d921a7c4cd4179831e037c02080d701ea0004042819900321b1c364817916322b1c57983850b1201240cb87e10e2e1f9c31e848082f3063c06f80410002035c00c86c70d92160c0bc8049032e08bc3f08aab00e21f9c1c28645135e1c5c3318ac282f3037c2c1818f0082021400080d700321b3427084cf0d8e2a9c5718ad50abe007432284810fd23d3c0bd8f6f050607d41198a011b7205e45774233810a035c119818e846b0064553801d0b06191424087e91e9e3dbc0fa855f02f60a0c4718a0104670ed43d6880e845f160c0cb87e10fce1b1c36484810c7a19145898b08831f052406f80d701ea00040428199003227644e289e91382157c0c789d482f3198c57686028293037c02080d701ea000404281990292073c00c8ad516122aac58c8a35055a157c117804f06e105260e7805900322b545848aab0b120ab4240806f0fd200cc0168f1f160240ac50240df800203d4588814901ea035c0208001010a2bac0cc8baf076a2e6c00c8abf003a31dc52380df00be05e206fc0f500022c4406b83850d8e1b2438b80f500022c445c380d7010a06645d78019157e2bac020801d18ee291c1c284e1099e198c5d586bd04d2098c06f8a17084e0896207820d83fa216a06fc4e1099e3fbc0b1900d0466029a020c0d701ea00040208b11076a037a020c0d701ea0004042820d039e0102106c19900322b545848aab0b120ab41ed83d10abe169c5868b010fd211ac7a78b1d047e11b452f419983322c44584820d07b60892106c199041908961da8b0c841b2c4456a80191556157c2c485ab072a1f9a0ccc6c70d920e1432e871682f3048454841598032157c2ad8aca81bf037c5c38b9b07ba05260e789e081bf073c2be83df07c22e0a042c00101ea035c57080850cba08d2042cb11076a1b2c3668fcb0aae2c3404287fb037a0b048fe408596122c3451a83db00322aac0de89c9003a011416e87ef21ce0a6c5904029a26a00a2020c03f0291000600084e109ae2a4c02090950003010407a80d700320564042800100e23fd455f8ac313822acc02580df002e122a000c179007e06643f487e71e9e3eac7b78001003a3ddc4ea41999a622e2c5b2864d0b0e12020bccb87175627845b68565078e1272042c24b010a1b3436385770c06195457041598496021400c86cd0d8e05642bb87fd0c0618f432a817900e2270455989fd0e422b1a0bcc1f7142e26c45418a0e82b3092c00c815902f206645618bab14222dc20ccc179015200e400c81f90c9e2afc559804b091505e600c89c103f227920acca69171502a600c80a903322b0a054c1f903ee286a042c01906320c1c10c87fd1485010607a801900822afc5c38b510ad602140fa80a913c20f4c24e8b6c815300640fa8abf0ad600ac0de8aeb02f21d945b683bb02b1021607a804116a22e1c06b841b01ea01045a88019157e15ac015828901ae1b3436584cf0d8e13741da80850c12101451d87ab0e5a05ec141869908ed021626784dd20c90106144824b01ae00640208071169215ac0428b8f226a0832042cb49003201c436686c70d92195404289d907b202a40fa854b1e2645942028225172628ec3d18f1f0fc21fa41d882a681530f6432a801900e200ac36686c70d9202a47b784050eca3d3c22386010fc21fa4112857507622e4c153caad0c7d02160e180190632138418384cf0d8e0a9a020c2890496035c00c831909c20c1c26786c707060214020865503860a9e212912a83870a9c871404187a2070c020802d037a01bc57980590e9a29320e1cb8d0b060f4432884cf09ba070c1da84768387006436586c70aea1a6414f909314ad010600c8ac70082287a042c0d705120e0c1e8855d0ca200641c789c1010a070a1c7c0d705120e0c1e8855d0ca200641c784230caa2b1c3c1874a88470f44452438f81ae0f4432888a50ca22a0c1e8855d0caa2dd4106c20d0e950e0e3288019155e157c1c781f71416108c56d856313a20f7c00e83828ac72b6c00c8aaf0abe00b489a8c75221e28e2211c423037a2742211c019155e19445418b44871f00645578651071e27441ef801d1ede3d3c0e1438f80320e3c557855f0ca2108c5ac81bd15b6063c5a244238632092c1838019043219542b181bd0845158e01684d70d8e1b24223910f0c15108e56d8019155e157c1128b45226a486a1c7c651084627441c7824b06320c3c4938655037a2d6456d82430452243a211c019155e0f7c00e89271ede19547a78b590fd2160c2404289849603d406b801906320c1c10d8289155e2d540fc892916a20e3e1da8a4a851303d414484cf09c2108c00c831904960c1c10d8563071e16142c491350c7e102c49181f9159a0a6c553463f972a0a6c571456381ae006418c824b060e086c07a8abf170e07e4205892308370f3c1da8b9a871f0e3c1df83d116c90e3e32685630032106c038840b071e) (ReplayFast.packedGroup 6 0x15477a81e90662361c1c586010a9e17144ac8099218600e456c8dab0736059429d870b209e20cc34388ba87372304343882e85270e54041835d03d20cc45be80551b0e0e2c387871315a62b3c40e8959013202746618293118220bc34185d10d0d0e560f48ef6871f07a402a833106ba0e3c665917106350e3e0f4838f02fe3b621c7c03500aa0d746c381e912b20cc42e885c500862df41ca84210aee40f41c74395872a15b41cd835d15b207a42fe903d0482067401a83eb00dd0e6e0f4835d06620e542fe856d0bf601542e88043006a361c4ac838b0caa050c29e8ad9231a05ac03d87150a4e07ba1cac35d00aa17440218ef3006a273a02ac331062a0064151835d0632015410c85cd054a290c2ba80010d9a1b2c237847501ce25642aa859707d50156198831500320a8c06e82a50d061b3418c86cb0d8e0d741c5839b02ce1c4c8b283b101de039c1ca805511ae02fc431439b86620c5400c82a3054a1b3418c84e10d96133c1ae839b02860564053824704823f2c26c910287370cc436386c906ba0e2c38a8331062a006415180ef06620c5400c82a301ce0d74198838b06320ec42f6816b073602e412343b186620c5400c91e88737006436686cb1f9619640ec439582b225641c7cfcb04810e16007800901450e0e28e860a86ef24bc0a943738d2a30148bc43718bbe0a9a192cf4705a203cc3068dc8861f18e440e42dd895a14ba15cc09f0fe50ade0c786fa856b1ab43538554855b12b44e342a7864639641bb40eb868614140759048853b0d344b1429b83d209047808ae704310a260f48093017a3d5a142c5190e160d8437d423b8ba2413211ac32112922a6a119c47b0f4211da118c51f0ded08be1a6831d09e2463a10ac76102a5083e381833d0dc5082628c84f70df6063c37e41978c6618bc2aa401d803a0124535819683cf082410a831a83cb0ad41588df683bb350c1598d3a825f04bc69b41c79faa406a0e1c077006a034a0ccc69522a645e20c7c59d1f0a3c820bcc39b01361092086c5151f7d035e286875d0a5901a629183ff0c5e10da022c58b00d100fe35d8c6f0d6900a61988976803716142ad85a6800300a400d80450b4a000406b8019060e135c18784cf021a07740ec853d071205bc0af805b0e8e00fa086c001008a00a42d28019021a07720bac4e90a1629b20acc0351b61043600080450052169400c81d900b2006c06b8307099e43bc01fc15921c6052a014c03f008a1694000801903c22b8402e90e300320c6401f830701ae1b2436681792146195410d860d0052006c25584cf0d8e444c02a890f124624ac49684ed06ae255c29e8924807f035c0ba801a8053011401481b9007d00a6022802900020434022417981ae0004022801b0b4a00640ba81e101ae011400d8175005201748718319060e006410c805d0d9a1b2c26784dd21de01bc0cf80330aaa11fc2ba8055125100a602e85a5212a00a20bac53d07121af20acc53d201d006e00d88a68293033c87f410d8b4a29d200dc04500360f241ed8b648037169400d40f5902614d482c40dfa01211e2028c05101be24542eb891881bf177c2ec895c80a3258448e85db12c90116022805101ae199436386c90539014602280d70d9a1b2c02880df211a1a9206fc6c70d96000407a86d9099e13748ed80190d9a1b2c06f40f580321b343658307062a47e406fc5550193166c0eb40a98d9a1b1c042c56d0c01015600c80a9155628140fe8b1480a3011406b800100a2021418c83070032070c10c86cd09c21b2c26786c7062a137457088bd23f20152043c6590861021602d81c30032138418384cf0d8e1b2418a84dd0a7a1a9451787190cbe0a942138a1908fe00bc0e080cf0c0e28c4086405181ae000426b830f062a1374042907303820b5402884a8810b186402c806f005e00cc87b40558db211dc2b88a190aaa16cc3018426808b000406b8019060e0c54599804514ea076402e8055010a0a8c8718a7100322afc588831909c20c1c26b84cf0d8e1b2426e8a1704323d0c0fb8175123a247c469876b0252046c2788fcf17362a4429e823b122e2ecc285852f0fae3b8c55a85691bbd021653a801903b20174877405594ea00640ec805d157e2ccc14290ef14e10116000804513c2021c59989e100aa2ccc10781c7166501564f08b6d0096006455f8b51019215ac0928a7100aa1cac50b405580322afc5c38a6f1f8616b2022c001008a06e400c8abf16662bac7d3800d005e00cc5388b51015e1d943f08fab00aa409c0428bb31fae015c5b64085890612645b68b9b077a3f4202acaeb055e37645b6404580322afc0008b33060e0c54548804505060a94151847516a206e42b5802b15d605ec3b287e100a901165488019157e00045998045050e0a145d88a7108ea2d440dc8aeb16da11bc5cd83bd100d011600080d703722a441258b33061e1b1c364831505aa2bac1588951129e048c5cd83890a7a251c513894a808301bc017814a8003035c00c86c90002037c020855f0ab205645558ac9158501060c780d70002021407a81990082037c0bc8233055e006402281490fd21f9c7a78fab070e079c0f28acc83cf006436486b909063f4455981e5803a21720a4c5890d8e1b242d4863d0e2e0e14912404581be035c000808501ea0664020818f04662cc40a480df01ae)) (q (ReplayFast.packedGroup 6 0x17cc315c7090c5527a627485310f9a3ba24f2c7551db5274613491b0938b097431689c50cd9273e2b086898d123f3c2a349cd8d963daa110c6cb0f0d034609a833f013e2cd418d80d10441272622d8b26938b1a2c0df8a8c8eb709ac3ad49c18e0e3742391c72308a63662052c193014a3fb484749af86ca26bc69549b185ce458a4d7d15921c226b6200909e864f0d24193499da2b22d3a4cdc68315c9265e1cc84bd198d00fe5be803e93270ca4459498584ce426a014c17f1dee050c0144979920603dc4bc42a19da60a824c1c08303c925ee48990c08f7f1a543df8cc92181062e1998c6f05d61abc0c58c688eb30d34128875915610da61b48f288c8b13f432249778c7e1a5c13a82eb03160a924b3c70b1e4525967ed8f5692c3059c38a495d85c2366a4adc9cd141925661908f3492ab0d9c358891892a7063c24f46df8a3e113c27e86c70dbe3c8434882ff060a183c82d86fc849312ac1244951866e3c0a2dbc5b70cdd201627e8f8f0dbd1d5e04688050ead18762278a12876b18741da494f889e149c254494b87460e944a4c19712263cca48cc52312311bae40b86ea928f055c16849438a1e458a3fdc52120ae057a0e1c44f07060fe479381c31f29092682382488dd71bb4375860d0d361fea4a0c09501360052497c56f0ada081a3b0c5d90ec1247627f844f123924b6227892892571b940b74929896e406a493c1e50a0a454c10349258d6212a20ccc0ed03320792491c51f089e415c254491f8a0a113c34a80ed123b12dc23d48e38a0a238a48cc6fb0dfe18a438e491788ae040407191229227244c59349158a4a2b12489c4531991175627e85d4921f148c15b48e38a461752469c42d21a23322460c7031e4522ee388877a915f422c2df485d8e1a1f42166c5150599216e09a84c2905f145c062860a901f0004272480d875205221b5c4ef064d08261b58208900f0e7c82740bf873202fc3418bad242e17442538f948743425c6f18f4708aa115c32c83eb15ba0e8466448058f72105a192c325015a05546d787630d36207c84e87fba1d2420a3f8c5d712791fbe1b382088fcf14846e747dd86623f323edc5231bd51e0613481830b72078203cc5ed01da09d419d82ed229e0a8c00c8b0f00f21e048ac82768f9f09dc5a7478184ea0bb48a78e7b00290a860f4830104f6086c15087808f5f13fc795847e8f5b0fe41a185f901d604d427e86c709ca1e1c8ad84531b323cca2d7ca9720aa16ba05fc4fb017e2ad406e88131a06445a172c2e505ce25523a6cb1f0e991eae2cc82c50dea369c8c482f30a0313f4303438184b60e0215bc361066e140415b42278a2e1cfa0c8c5c52301013e113804f032105ee1458f2f02f51e8e2ba85c70aa90b3e16786e28f4303a44d9473b89ce1cea2bec31d0af91e7e0468d8314b10f667de8a3d1d6a0f64621478f89e612ec29f44a381e6451a153c4e9054d0b3622784b509450b1e0c190f080e706740618244809b0b34163831a800f0134039800681b709ec06d478788a22c9a3c1c4cb20c63c1440184a08f03097c78042078686081a3b8c56f0ada1b7a089c00d0012044a3b0c32d04a62c5c36b42ad855a41623aed15913cd1d3653c8c828e97053439cc52923791b0612686c083cf00640f341798a0605e20ccc4fd03311cb618e8b048e5704dc7d4472987a21ce2390c2e5100905f62b4817c89af13cc26b448189e612021dac7010769043625a810c8d170ccc34546f786b62a620a4c4f315f900d601a81488bf314042fc46f58ade402a379c30714851b862f58b228d6f1bcc35b46d9845a3f22360c3491b811ad656e8bfc8d4b0d9c8d1469f8ada44fa343c1351ff90cd61ad83348c9b0d447c646458682436231fc3670dc1183e28f82b50df5181e28f85d5866e0d8415b45cf889e173625b9096856f1c1415b8a888b5b03cc3e745ab93da14ba104c703041116a636391b28b270dac18d458b89da46e22c2c593204915f61a58b6b1615158e128879f1ec9157e1a1850512cd0a7e14f82f28abb0cf458745598c223722156c7550fae0ab2149c2ed052514b638389b289b327ec8b68f5889af14543f844cd8676481a264c4e91711130e000839083cb14144a941dd898607940ee8d3e83cb0aec0f28df48987386c0f28d4284571834547822b0452333a245c45b083d120625d90f888f336b470c81f7191911d61718378864f0c9c8c74425893e128434d80f30f1d108e7d382da88371ac424a43b58bc20ed437e84c909aa3c8418185ce876b0bfc1858f21099a173a1cdc6ad04610a6e1b181e9048e04d419f831b04f609f414d83958126026400a438f8302075a149c19b1ed102e6457885b10be175c431405580aa0cc4189838f1d8d015602a835d03d23bcc1ca80b90735085e10b8bf31a9604946714217842e2f9408f8d04842f046c08c8c1681730d74198838b071e0e5410b82a903d22df42ba8055052614a41d880b91b0e256404c80c518b902e610b82a90aea1b6c6c385c50caa1e1c30080b9013e05aa1d8c247023a0902149c395071e0d74198838b05260ec410b8dda876345e4149c39506ba015477981e905260e6e76c818b006e273a149c39506ba07a41988055071e361c10b82a90aea0a4c04b809d0bd632ec4ac8bb921be0a52149c38f072a085c15485750d061744149808306ba) (ReplayFast.packedGroup 6 0xccc1ae81e900020c6c144851d089e46dc4ff83ff0836030c6cc842d1e5609fc54684a114de036a250cf39223212a220dc289103a1e2431b8f8f124e067479542178a3a29d426e80d509410346008825d00aa106c24a83330d920d740f485290f0a0c6c786830f01863cc479c816b147a1ab435380d100de085a06fc44f01be406a588c6c709fa33a2586c9f5043d293669581010ff610045264b0b8ada4612584c51f1bdd249669b892515952c160ab85ce960715347854b018302404257ec07f003246da491c80309ba248a579c05900de0604016821d0be21ad2575c06f15d62bbe0c0802d043208741888d8f05aa1c540d185fb14c12bae5a784570b992b9602c806f030200b410e869f15ca3edc83a4ae5955e3c3c83a4acd896e2b162de83f0809b14743c087850002013435ad0750d561acc35a44c38f0a113c0ab85cd09850b2622781570b9a055c290878506fe099c1998001157e0b245728acd15892b9600086b115ca1c52164c15702c20dfc13383331502077c0c0818303463f8453089cd043e0b244fa8ac5929e1c5255fcaeb20e9248e8e084a889a31474562806100be2ac455f84d112452b1656290170b3e2afa026c05f02ae3e64843804d0cbe077a575c7c303be16644914a698d621c5233cc44f11aa2bac03745e58e1e186c227837f04ce0ccc576816b09fe27fc03781a11a8a0b544e882db06220ea453486790bca11fc0a1821e95db186c571874716e605aa575c05b1b9d2b9e016800903023cf410e91cb150501965718ac903420192572c4fd0d561acc4fa89230dce0b240f68f8e95c7042c5644ae1896e2ae256fc2670012060454091fb03ad2b6e008837f1522099c2948acb0f0a113c56c871509fa14741688abf20be428a064c2670012060456280c915012b6628f8b6f03be422c4914ad580160e3c8104ad384ce00240c08ad294c30c440f68a6105b12b4e54081d70b6a06b21c7c38f0ff52b4616d82d9036a32fa566c2db05b2166c0da831104fa27d410d438f9e4a0e3a492c51d1e0a0b447ea84a9124a1acc53c4acb8a3a0b447ea906109512b2630d816b158f0e540a1810301b52b160d6892295731474168843321d20ffc55c4ac38d3e171430087050c75248e0ef892303ad2afe0ef81d70ae622f255dc1db052a06b255cc59d1fb1037e06f847a9567060c0ed44a5894a11547f448d391ba234c10d4a0f941e3532558c06100b2077a557c18103b12ab613f8554955715246964aa783be14742278dcf221a406a54cc15702d52a461c38010951f00048f2476f82721dba544c16b06fe1fea541cbef043929f60bf8c691ded100e1c290e2810307b400a8403010106462bc821f0322180253cd05f0c75085e45082168af3087c2bc821894eb406c26ec4dd233e0c6a538c4e12105020600a8395010129be0818fdb009927462dc89d094d70f841ea8c1e949702ac4db86a7032d1ade35b8d98948f132c58149d38bae20c24d6c599231126ae19c89aa81cf039c79349238ae616fa469c0371fc122ae1cf83ea914b14741d0905701760c22435c0331fed1f3e37380b713e91f1e43588ab04222292399c3c11d6a1f1c73946b7827245422c9c3f90862274c0cb40118022442a04bca47012e0052072c1ed043d026636481e90b250046294816f026a0264364851f089e13fc272840107fe234c7a8862913fe0cfc1b689b30e662d0c82b87cf0022039435386ad056a0bcc0a586b721c61e02469c529013205bc09a86c90a3e113c27f84e508020ffc4ff836d12461fec39986ad11a60394055871d1f1e249a4a6c05f1e6d24fe4508eb08e6f143439b49258a3e2492399c9ad169d0b9639982e512d91cce172873290fb042c08180148e670ba44a64347927e24ec4a240d18bd6034204cc8cb0a5205bc04c819913fe113c44d834d0a0a1b1c52581350a4213942009057148612a4273869b0e66258c43e4271a416212a04cc09914d614a45258a7123e6479c537889f119a22d44558891087a0d1a04cc52902de12dc2278a6b0a42186c04c889b1196142c1a6888d11020b941388424813317b404c87e694e3186c0b74a6f8a1614bc3ef8735113629b6464893b111924768279009123929ae53784ab015a14a452591e7089e29ac5388a6d0d362aec2544a71919623bc44d4a6b93fe13fc19f8529029603945354a6f8a5205bc0ab87e694db03cc04c8151109529ae664816e8bd717f42f58554948f291c00a4a698d662986355855494af07a412d82188e671ccc2a94a519a3a358c08d8e56942b3f8c3948a151cb9293608390571fb6020204cc0930131292e04f813507221fcc0004a479fb64322521c44f0a421f9c25484ab0d3626ea04cc09920ad28f60f4825b146128ee01781e4947311543404a358132060410e4a31867e3e72517cf57002906261918188945707a412f8218944f22c450fc4411185286e10c821d0ada2efa4d6ccc9020e415c7ed89ac942f099c178913c9427067c4a84a118b2e077a507c1191a11259607289651e55282e567866a940b44bc63c4a0187f21b1c22f85ff1f4527f60538ca6929314944bd47878a4e0d0c09a86c701d617e43c3894892f704d4363897a8f5b14943d649f58bf617a42aa49ed826e0bb40bf827518de2bd473d903703d6038c00a494b8ba2370a2f9c6c90a4e1e1c4a545078a0e))) (q (q (ReplayFast.packedGroup 6 0x3d5408e821c81cb228400882f104ce01840b0837d23da0ccc7cb80e50f8e06840d18f5500721ff47f241a39142296a0d0c01104ce01840b085290666087c5268181043207b408e8951052a0b4208eca1b150615dc1ec40e58a42057c37d8a4b0fc61eac24c8571242e10ca064c8491076084442740618a52018406480e509860ae40b540e5951e0182064c38300c10206037805b20e901860088267066614a4064837f06b60bbc04081a101ca068c0308239210e3fbc58a87690af2273408e89f516121c52072c0e500b2031c58a876915fa05aa072c4d108ce075c0ef8019030616d422385550e2a0ffc07290ed1fbe46da0d0c0c90102004413383330002068403080c7162a1da403f8529236e05aa0d0c0810022099c199837f05de0d6c0648529034201647e284231fde15e435986b101ca1c520d0c00101920204233801104ce0dfc177835b0a52075c0ef81831e1e0b5c16d831308122a6403f91b681030044133833306fe0bbc1ad852901020684036806b0f0a2b2411181a30366086410e8311063229bc53082d90bf629a2111c26706660bbc1ad806b159201b426884390306115435982d7044609ec51744558a3a1344072855503da064221cc1d9043a286c2da89f48847088c16d8b011f4d0686040801104ce0ccc1bf82ef06b614a421181a3034206cc21c845521c6167c5414455a1c608742fd871488730204211837f0d620684008826706660bbc1ad843905b20c44580806e88730044199852915d9108e294808100220dfc177843900620b4422a86b308451346355919a88ab0dfc00882ef0a5210e40c184470a3a18ec2e58432888f14746f786a9032d10e628e826706660bbc0ec8439088e1acc7878dab09a1111e11182db15c6086221cc35b2116111a040c01106fe14a421c84550101167e10c821d0622298436d89f505a628e222ac1a304ce167c2dd81b508aa34dc3b744558a3a0ccc3828def032e286c22a867c8b3f099c17784b7154d0206294837f0872068c0088333010206d46d584470b7e13462b690010e2a33c4373444784ce0ccc177835b0e0a1ac42df8a1b0ada2b8c5684081800214a41bf84390342068c008826706660bbc1ad80c91502060c0c0876914de2984353831b0aaa09ec040816a88730044133837f05de075c0ef81830302111c21c40e589a21aac2aa89f501c913468cd82231619111e177826703be16d40eb81830a3a3c141688fd51a6e29e437886a9235910e6008835b0a523c3c16b822305b609ec571810b145d0dfe21c801104ce0dfc064805906662c54063807f1522421c3b4851d09a2405c8ee8446887310e40648b1906fd13461338333210e2b0c80b443981920dfc548801104ce13421bfc73b06fe10e4168437f8e76167c54880c9002214a4133833306fe1e140b5861900d63c1455c892507d23cdc79c85a903b1249e7aa8a03043521b649785be8b3f1cec064859e8edf14741688f051faa29e239dcae115b516a66df814a8b3f45cc56542c990da20ec39d88668193004413383330a520d7c064859f05de042416485a900b22baa164c59f0212004417780c906be099c199852915de0b222cfc0c90022148454881570b3e1dbc2d447bd918e110445a476f80b2173c03745a98a5200440648a910591167e133859f00da2b922cfc26715a62afa1c7c1810e2a3c9457381d681930044294838f02c2186c1c380c9151204dc2cf8401162103261338333160203222cfc35f0a42057c0b083870c36099c19987150b3e29341848ae115b1167e5808ad4871f00441af852102be041c080838704ce0ccc29481ed1fb60e3c382859e81932b4c064459f8302099c2d481d7005a167c10e45a9a1460b422cfcaaf0b8a0b421c7c52102be04040838fdb03d6186c38a8ae7071d06764e581e90362067451590f1072a09fc7694097a342025c062816b166a027c52b80190ede366204bc33304ba07a48d087bd06ba20743c480970b3e06c413f89270aa90a3e28e868b06ba09740f48333155a0a3c86682191b32051c22b84b72409106e0f4835d018a1b1c282841b0b512c5e3638eed0a0a2c5a014c2f1241a00a258cd1c50b9d160e7168ebb1ac6329c75a8e0d00e23b3c2c1822916cd2c5e16789f48b8b17142cb86530c752c567cc8fef0431299e7398eb514ce3a2a589cd1d1ac604646214ab39e961474783880320e92ab6379833316960e2a307c3610c1d249e0f68ccc888f2c4422343098a3a0c248c647e394963c94559421f8666087c10e830b03021f8a469c333039201b410c830b0fc729340b5467d8d5619f2353c35b139919f657184a889bb050c0fa8e2d00e233747068eb51a3a375c01387e28943009c7758776854307a43de91a1033e2ab46cc41a7834e0a843b4831a853709743c481a705350b2e12e81e90666234a04bc789033a025a144c05f1e71085e2e88a0881b709741c380550f0a0d740f4833302d60a2406d84a10e2a16a422784b70b9e406c1658216894314741ae825d03d20ccc3169083103a2a3453884db01860c6c1508f39094219f4254441b8a3a0d740f4833309ba139435380c3085a366420d8a8c8d4f147440e87890c6e46fc86b84a881b70a2412e838700aa14741ae81e90666000418d80db0e2a18b440e8a8d01860a8426e89ff1b32106e13f84a0854309f40d482a081b7) (ReplayFast.packedGroup 6 0x35e29480970b821c640b880610a3a035616890750caa3fcc10340979006041c0308529012e03a40c2871900de1d1c01681e502e1025e294802900c2477c38c810702021af428e8011012e00d432c865f086e10041ff80bd83e605c409b8343040e211c8284097835a189416840618a5205bc294871d0e3600a428e8ff91e4a025c89680c100c1025e2948029020e1c6c7928ff90e3a1474030c17100c2066401ac2f300690186845886c80a724ec42a403583b233140ef40298a3a0044294826f0cba00a401a80e9030a1c64817805908621004026c1711a5e079201ac51d002209bc32e843109c6136c0148ed516ae321417982e514e2198c31e852902e205bc401815d0182378c2548f83006a157c1a1846f0636052c0098922806b120c29487190dd200d42e7907e806b39446fd8e531a96390c2e1858f00a6185a014c01104de197416840118a520044026825d06660d74030838b00520d7412e81e90666025a014c04d00c200a4008852904ba0ccc1ae838b0c5a379c546819d02d500a6008804d00c200a4199825d1f2d00a6008804d00c214a43c2825d06660d741c581e90052031405e80c302d600d434390cd1be20a3c0004035802201340308529018a05ac0568f230f0a0974199835d03d228f420d8d9923ce232c13f884b1dba0d6488c9035095629d2014c061002214a40148061009a004419981e904ba0d741c585290f0a1e2440e8637036243c452b803502d62c5c0a38143085e454a01ac01106660134030825d06ba0e2c3c4881d0c6e06c452b90f10c6205844f3803512a24654008804d0a521e14199835d03d210bc30091530a9a133c8e140d183d2069a030c01100c2013438485291bce036a032c1090d62253a030c011009a097403082f100a90186008804d0a520184032870501b50266021821722e10196026852900221c5424a8333070e1e14068809901aa173a030c44f06ba09740f48333026e05840628c5f13ce0da41c386370c621c545888f8f09fa100437382330ff617ec25b8181160216fc0f0404d81ae01340088061223a232c03281ed23e5019603080112326013406b806504d60ccc7cb81b281af004402680d70a5200a206bc04d002201842908161089e447406b84b70b9e406c08488030f060b4411986252311035e0088061009a09ac1998f9700220184026911d02c247b4135833306be0e2c09b9193119647cc000850b01ae14bc1c889570fae1f6483f87930ea221cc458812d1006290a096c60d05c21484227815f045603cc08381bf035a04b4678843b0cce15442a480dd07ea174434c841308fd039677180e4809b018400881a10e12232c0f6804c80cb47b42fb91e6809b018400881a1045214a40b5838704d60ccc032905d009901964ff84ff00021e141c883870a3a0ccc2f2878100ca1ad40a5810b12c908a60d0801100c21c248c988c909d206cc111d1f3043f232c0f6cfff109506ce138888c8347213c9058890834314a4008833300c209ac0d083870212173c30d81090a422bcc02641a183420044030870902c2232c06b91ed12ae26ec34d860d0a4241d440182d0834300440308a91095647cc452806d15bd035e1a980d68323255c7ac83571075060e46188c913262202034c0c900d20d641aa8876823b222c905884881cb37a44f240d786ae219a034c7370191018628e806900220ccc13380611f2e14a406b91ed227a039422788030b9e04743bd84fd20fe3c8437187c70ba217a47c78043162212a46e7807f085a1f0c2cc846b142a07248c68582823b0394294801100c201a419982671f2e00044618785072241fc7168ab31d76190c3238eb91a7a3ad2072c5290022099c030833301ae44f428e80691f2e07d436483610df61bf4317816b0f0a200c15a842d0306173c1c887e719d222840f7846500e2299c0ea8b1281af01a4008833304ce01847cb8161238a173c22781350a3a21cc0008391236e12a4450842d0f86383471682291d7501a6294801100c201a401480d704ce0ccc89e80e50a3a3e5c22784b7093e406416840e58706147419982671f2e1b241b086fb0dfa18bc307816b0b7647343f181eb231a234a06bc5290022018401480690a3a0ccc13380d707160c2c22784b709fe127c072844f0a3a12dc24f84ff070624740a1819081af018403480110a5200a428e8333089e12dc27f849f01ae03960c782d081af113c034851d096e127c4ff84ff0022099c09a8383240a24740a18965043a01ac0e583f081031b348b04069951e01a2014c267066600a450b40698a521e1403480610022099c199851d01ae0e2c89e830b06c228c40408f051faa047206bc52900d22284030801106fa06f40e481d501ae03940b5411d85a2167453c40e58022099c7168cdd1c1a3ad426e8589145a329a06bc8a1039201c40ea801100c207d40b08309149a00cc53340698a520044199826700c21e14034838b06c214741688f051faa40047a58a7920be3f2c50840698a5203940b580610022099c199851d089e13fc0348eed143a17a47c782d112a60a5423790ce80d301848f9852900220df4072816b00d2228419982671f2e479c62187c7019204740a18d1d0232035c1aa82c8823b0044133811c80d3147445081f50df601a435682b50aae060c7458c43127e01c424e83cd0e65047600883330346)) (q (ReplayFast.packedGroup 6 0x45d40d640698202025c03480e8812f212c08087d5031a143404b87bc831b139c11488ca8203077c425852902de31743ea8edf0a1a3e4408088cb0e1e14147b685e1005209943ea8edf102e13643878a12820300a43eb8ee30022063411e810083bf44a427382230a5d036e31380da81d3139c07481df0a16110448441df8a62142c48640d1803203420e1cee9130106ce4b48ee9123501a62868069141a2692074ca0d120d03263ea8edf1f2225fa034c50d09ce14c47ff8068817b147c315408d85d60152040ca59011a080201ac5050c0d00a6458802909ce00d40648441036207d405e88c510e206b4342880b102620c476f87970102058442440bd836200d4273802901d221d43428ee921ea209c7718877017a058441d40e9836207d401a84e7005203a487a88cd02021a144058813106e3b7c3cb808102c2213a074c1b1006a0d5c464850b065a3ba42ef880b01d205d2040c50d06aa05540a9852f015a03cc04040c9805200d400881b1119227a4286884b02c203220d8c01110c106b64628ee910bd069e4a28ee91221063e29987d70eaa063a0d1c8550fa6223a0c8c0110191063e52c87d3106906364648ee910a904064668ee910c9032643088c90d0a20ca040c4ab1e8d00d604091f3005202040d384e7006a10f4008920110b2142c29787d50fae1d5452c882d02c2087c4214035805200d438781a709ce14cc3eb8793020205847768a1d0ba217844a880c9031a1acc0d140c9806a00a438781011dda139c0648a1d0ba214cc3eb87931b8a1a6c0c6c6c7031a0fd4874841508de260a080c029006a1c3c0d38011014e04040d88ca6820314a401480350e1e0cdc27e86e30d1a3c842f091390192004436384e71b8a1a6c28e907502d604dc1af8101021233a414084011b99032629987d5034e032443b802902c2087c41d40c98a661f5c3c98029006a1c3c19b84e7002206cc0538a2909fa2c4411d8f20806b02048f9803480d310f42208994806b06b404088a10a661f5c3aa87d50022069c014803503da139c0b0821f019100d604088a10a661f5c3aa8011034e139c0148211006a139c0b08068810300a419b82170e1e0204255826d09fa113c790901b0bc2063c7bc80db8b6219b2040c0810a3a069c27391290a5e1f5440b80db0322087c306883b05a2420c80b8dc509b6017c8a340db89ce069c040884f01b621da040c217034e00a40b08011014e020400881610e1e147427381c30a1614bc3eb8755006a0d5c6e289570d3618340ef41c3802206c40e14217944e085c27381ad0a1614c43ea821f034e0322040c4ab0101087e40b8edf0a3a40748bd821f13f108a628585310faa3b7c28e901d1eea45ec10fc4db094501a628585310faa205c06481911eea183434d850b0a621f5476f8069019202b42d6917a842f004401484b7010107b64188a5910bd077e168908309b6055c25441c3896e32b20d6c1a711950206227901b0b9e13f419b86c7026e0d7c08081091622020420081f320ae0c6c1cf81ad23820a6423b40db86aa036c8ce4035806a209a0d9c71f104d06c641b808d10c906b627e8806834f140401441a1867227b20cec4b70385063609a91b683131c4c4e24185826e17ca0afc3391d9105761ad87dc8297004445c414783d20e02099c3630525015612e8054825b159c884410786a61092029c2e3026500de1a58376805322c4014843d114e226c0298107025a14a401b821e825b226c096805380222324439805310c104b6083877f09ce226c008812d10e6232c430850b063e09340308f8901d21e62096c349069a21da083ca1f005103a625586ea81b703cc2e740d789d20c8c2d540bd8a1a206c3af87d713f23d648bd89fb0a5e1a6c30680f3015a092204bc3590a3a3b7c40b815502a602b407982d11faa183437784a8809b004402640658196001a029c349017900de31483b50e0208c401b91c6809b014c44a4029805232da01bc39b05fe474c0b6402990e6004444d8065005200dc4cf8eef009900de44d8065069200a401b810909d2290c1a4801110ca47d404b4037805201942748011113600dc06b879b0f3a3b8c3cb91b90a62142c43285df1169035e030803a805300dc294895500ca226c1a48011006e00a44d9910101720a9a032c8c9006f21cc44d8065002200dc27388b0806f142c1a48037049a2182032c06511950356294871b0fa10196885915700ca00a205ec24d012f177c1534061869209348a64053913a27a442b404d89d2062201dc05310c500de7c5831f10c100d652c8850805314a40b78029002214a401b80bb018200d407481850e3240bc0264037805214a401a80e9167100d601480350a521c7448f8170805314a40b78029160a00d2014c51d0a5200a42e081710e32035438d4029806a14a435e80290a3a0044080803705a210cc32a861f0c52100405e8718806f0bcc38d871d1e4a05c4030892f006e075c1f48ab8806f063401d803703c901861798061012e36dc0ec91cf040d018617981de806b14a40b780610a5200d40748719033205c204bc02d147500d604b813700c214a401a865f01ae1c040b8851d040e2c4426d89ad0951035e03080350cb2035c06080bb012e14a428e871906da1f6c37a81711bc6321476a8493056a3cac2b8847e806b035c06080970052147401a87c320e9) (q (ReplayFast.packedGroup 6 0x142429787d50f920db4291818b10e6279c24a8639018a03cc34d8491089a10ec20083ff020a1b640898b7903ca18140678257040e00547a6829f21660692082c49513ce04143ae86af074e1a443d7418b823a060c06a803b0efe0394273802900aa22e425685090a5e1f7c39a834900c244044b18ed71236018c490411d81aa060c62f80e500761dfc014805510e6139c1b788b9095a142429787df0e6a04541bc82e1035a0dcc172411584a2230a01dc05506de0354294811d0076152c38e8f2321f609bc05c8e368077047402a836f01aa060c1b685291232139c01488b9095a142429787df0e6a1f5c77187a1022a3cd40d982e912c60de41a4824b034e45ac4f382d3038600ea08ec05501aa060c27380e518be00a445c84ad0a1214bc3ef8735023a06b41a341838e7201520b6c2ed1a89047625685090a5e1f7c39a8a6d0692258c0d0888081cb26f402a407d807e01f40f9822d0b81015602a889a80c709d4176914a80ab018c02a80d501ca42fc0b080d503be12b428490f509ce14bc3eb8ee30eaa07b4220818f104a0634431410180fa0402072c0d500c601540ef90bf09ce12b4284852f0fae3b8c41c80d521ea139c25685090a5e1f5c77189f105ea02e436b88c880c708e444d80d5005222e4471850921ea060a02ac06301ca226c014811d02c2139c45c84ad0a1214bc3ea8edf02da0154437416d828a212a08ec0d518ba317c06a90bf0052035487a8c5d067214a450b83891e4a149c1b0833905e205fc1c78fe503b21a7c8458601158604068b48b4281cb226c03180d501ca077c080818b02c212b4273918702da04720c5c13503d20ccc1b087050c6a2c5a0b6c4e70a1212b429787d71dc605b441e9191109905b6256850909ce27c490582f51166223a080c0d518be3172072c029020208cc45c408d8a461752031c0d50d9214a40d1827500c6023477a872b026a05b2031c1a309ce00a403180e5117221a40a2807910810396885806383460ce406a82eb03be1d6c07280630d06058447184e7095a142429787d71dc608ec4248dbd1099018e1b386c9067209d409a831b03d6368c175903703162f1454380631ed1039606a81a303be039438286930c7d039606a833905d61d6c27384ad0a1214bc3eb8ee304ea1b2411d8249161e039410182a50d0623244fb89d30da10396175883309ce12b4284852f0fae0ce407288c8849347dc411423b8a12139c4f8814505ea21d44598870834703542738029047608e444d86c9053622e40568509095a14bc3ea8edf154a068a080c0d50052040445c423b805208e445c889b0467139c0b082328473077c11c84e70a1212b429787d70eaa21ec82c88e084730354080c10118b908ce4258229828a21ca080c5270baa139c28484ad0a5e1f5c7718755020220a444187f121ea21fa080d0591065035646582290202139c06a81df095a23bc351888d09ce12b44f187df0e6a23bc34d886100c204cc439423184e6151a115c17f14ad03561158229020217d41b780d4845708a4080834d0a16139c01488b9095a23bc4f186a30fae1f7c77187350456223c19191371d6e1b5c2d5824b12b908ae45c84ad04ea232427389e30fae0d342858ee306463adc2d5868305c22a2a114c101005222041a6850b09ce0ba418e8d7b0b55088e3908887035b27fc4d78157018202ec6648f2b1be5040644d88cb035a040210fc40f17b5085e35187ca835b00a445c84e7035a068a108c08d1079068e0b0884a8203068c10881df095a142c273852f0fae1d5410b844103da20cc3aa84e714b244e4080421783be084462e84e70a1612b429787d5102e27ac3eb88330eaa0cdc36384ad0a1626e452c885310aa0bac13a8b0f22721a548bc82a50b923cfa0d1c21103be12b428584e70a5e1f5c77181a3042e20947748834842f1d542c08a5910c5068e0ef84e70a1612b429787d5102e27ac10884e70a5e1f5c3aa81a3031e0404412867110c5084610f8a1f03be087c28584ad09ce14ac3ea881713d6084410b882b137221e402ac2f100a9085e28584ad011a085a108c8c3042221ca10fd193043e077c256850b09ce14bc3eb88c90b0220ca10fd19303be087c28584ad09ce14ac3ea881713d6223210fc1df04d6142c25684e70a561f5c199821f05d623240728832843f12b42858217906626e444041df805222e20d8c98b12d906b61ac89f0828b0d544f840e9869a0d2c48040c98f9a11a2014c029116101360a28608806b176c12980c8805300d4014804d0c7203a20c6c7f110bd03a606282d0809b00d40148011009a03a4220818d0f7a217c06291bb0a160c7c168888b0c1a26c2074c04d0022139c07488cb0a1614c43ef873510c20c7c2d0819185ce2232026c011006a00a40c6804d08821ef444c850b018a46ec0b082d1111607b43068353222101360268191031a141401a81610d8e004429081370a521c6c50e8eed0aea18142e38f5c832306c427388cb0a1614c43eb875514b220ca026c0350322058444f850b0099063601a9063005104064128a9710a503a601a91bb0051032618f91d705f6020204bc2f114ed01a6131862722b900d64258069005214a401a816f0a3e18ac513403580d214a40b7850d09ce14c43ea8edf1f22147c00880290c56025c0d8895b13d2232401a91751055025e3eb8ee30192) (ReplayFast.packedGroup 6 0x9140d58d8083ff3ac46b184871d1506be1e38e8c80fb13a43978fac80f3132c71a407580f201d2034c069067601f412082470c423f2c34b8ae881b7036c2f185b71415061e6ae848f1cfd01f6188807d1b01056e1418101018a00ec141810113ce056c305415f8b6a16ec2aa411f8d921b1c38a40978662025a080c1ff020221cc01f811e82bb1b242918434823f00ec2568331090614a40af835501f2051426084e909d6144434d811f06b609d417582150dee452474f86950d1e46b40c387c50e2a23a457f815c830f06bc151411f895a057c1aa80f9028a1304288869b09d200ec24185290222047c372818703e708e44d4418786620d843848aa11ace1be437d84bd0c4613545ad8f950bc6082c5be411f828a13a401d84830a5209dc46487d10e0a047c1aa89bf0ec6207c0a284eb0906095c475415f807614a4119824d05d609d401d823b0dca0cc4241815d030e015448587d713ee233a0aec15f05d609d419881350bda03b41288ce1012a1fb400c815d1a4e082c0f9854f21e61bdc0da8668849b08ec87a811c847700ec2948233049a08ec01d84830a52093c38a87c502d609461758275066204d42f680ed19c202543f68019035e057437b81f30a9e43ca127c06302d5093611d811d91e60474486411f8bda250407685ed0fa245e434a83870bce1084574847d023e12f211dc23b049a00ec57f8c5c849b13a402a87d71dc6241c23488ec847742fc485423395fe05aa10ac0dd06aa1424241814501f2130410a851105c21a6c69a90031ed107fe0ff88b8845b03b48b34029805214a43c2810483ff00fc0ff415f8662057a0ffc18b18b906760828028831704fc014418789d213ac468415f85e244c209fc1350209047e2da806b07dd040601f8cb681cb0ccc072403f807e21ca055c3f916b500fe01f888080f3283c092811f19cd01d65fc8c1b02362faa030c4db00f100fe03a8061007e0584293803b056e052c8f680550fae3b8c3aa85270d9204dc5938185106602ac464407580c200fc03a81610e0a00ec46491ed0f4209ac45c80550fae1d54771810111463bc455a893d0106037434185d104a104064128469106102ae451893d0106252a03ac061007e0cc43648137015626dc317810105d601d2080c061015618bc4db803f06621b2409b810100eb01d41c8802882030cc413a863f00fb061c8f4407989f6265c23f40758b3a0db409b807c807f018401f8529047605c201fc03b0a5205c403a80790d92362c19d836d007e02ec0608100807f149c1b681370b8208b4799862f0c6607cc01f8b7d123217e40cb40758d92057a030c07500c220cc0b0813f0a52093401d413f819a04fc88582331172478c01d811d03160d5c6e289570d3606c4306836504ea447c0ab82ed05b1062e274807912dd04fe066898e82631a8c44640cd82c220ca048c105117101d601d8061051e0674066819d1af613ac03a869522f21f442e888b9138e1f5c3aa877d01220cac0f1813f113e231c06e824f03fe05cc1c382a881231a5422f893880eb13ac0ce8d7b1172271c3eb87551dc60a4c0c585090a4a1014098813713521b0c19788a31de21b5c04180210ba61fcc0008b27089a131c03a83f70e8602420c5c937134e0cbc4518ef10daa062c36b4293919a11a446340cd819a0d5c27582930d2a117c45c84ad12ae184449a429386ae142c27588b91af6255c6e2852f0c261854308869d0fae3b8c4d1832f02ea273c36a40cd86ae13ac066829312ae184446142938a4a04dc3638b2708a612ac3df40cd86ae13ac45c8d7b12ae033430888c4833b04dc082c391000206742e740cd86ae1b140f1832b09d604c44e389571b8a05d43ea87d70fbe184c35185dd0f221d5408280cd027d0a3e09b8525050309cc39f424d867a0932139c62507f2088456e85e304e30e8c5d4426b826e150207fc0ff04ed095e54a897f13d6239a128c1850851093634a87d122761c6a030c87300c22202124c02d20190186030803b137a362c4a44061937a08ec1a488c910c213a48f788c30f42232c030886084772bfc01d4239823a2602119c029122e362c0148cc9070501861a4806082bf469401d406180c209343cc84c9054e205c11940e381c6057a119c5610a161bb42a986150c2619cc34442178462085a059c301016508c61188a6b034508c61e783db07ba308a115cc391a4a0f246144217a28230da0ecc03d0751060e0ec862f0c661bc40c142038aaa42348ea4081865602020f6c0f91b9107963718f210aea18fa0efc799098a3b92045c31104f20ec2003c513064213bc1a68a9b0e6200dc11a87990116032c76f800702a9060e1a084fd03061f3a0ecc52306ce0d0437f91ab09fa1b9c825818283870d0436f85e91e0506ce279847a834f05fc77b8a7d0a862bd20c7c4ed031d067e20e8a210aea1c4419b84f70d8e0d7412e81e901320b3c4fa915b033e2a320d2c3410bf615bc37341a39cd23a9c1eb8c3883433884643840d1c59063e126834906e1063619c822a8317020c06e85d1133504066f8810103e505ee2b4817a83071a3434886a4823b12b428583530d46047426089ba807700ec458411d93d603ec10b41058d8a0d5c6e287950d3a1a8411840e584ce3e5a06ac3030715015628482dc807704740c180e501aa00ec3bf84e7005201541b788b9095a))))) (q (q (q (ReplayFast.packedGroup 6 0x206440580211dbe054c032815482030c0483e40118022111207ac0111159035e00884b281a3004449940cd80221122064c011134103166218e57039e38b2061c5130649027e25d847c80ab01548cb825b01a2027c0a3833f0189015612d814700ee032409a833f018603341638054818746a41b180c9067e07a409a89cd147a051c03b825b232e066c15780c301ae1c5c07a915900be043c13d915b06360b1c2bb8b9716fe2d8457c83bb206503d60cd836302da096c06480d7018622e40758163113603d44429199107903d6396884a81d7004445f40d792c20cd2061c0c9028e030c56340c9828e0324062c333018a05a2068c62d232d03260a3807704b607a40649203019b17442f8804300a9032612d9197028e066c0f48077070a46547f0918d15ee06043d2856d03b5027e0f491af1e01026e2b687a48123092c23c81f903f631b2039c39920e22d6a034c21702d601a40d183d31ce901a61ef91e080c30cfc7ed8395043100fe28b84e4807704c446540298d4623ca008c0611102004425680291171004600884eb0192142c01d4011802220ca01dc9b50a5d004604d803f007601cc6dd803b026a041403482e9117214242568011069a035c464803b007e1eb4039c73900d100460088073118e01a41748011119a13a404f876110c901ce03980eb0022213a039c74b00d301a40b0803b026a041445c884b01921c84034803f047a2232034c069007e024401d406980e612b4034407380e60ca406481750a5222642ec88570296088c0b740919b7632da039c98d007600fc3d68cb680ab07a41b189cd159e097c0f48363139a06ac0d480d11da6086a01fc873007601cc09b809100e6015407a803e80ab442c01d8073026e024401d8073019a245402a84e911910156039803f020201543ef8735053a226a066c10100e600fc06690590ea6205c54a88c2819b01cc0668833002200ec0398137020a14a438d83f90a4a040401f88b91af61c8408f90fb04de2c947188b27097a05e409f8fd4823f01cc0d6888c820301cc01f81010022047c01d410180e605840a28073007e040419484e9002200ec09b81050bee227c45c91f51445051608084e9002200ec039803f026e041444f88c711720d2404f91ef10c904060808011007601cc01f811f826e20dc1568090820304040b08072820301cc01f811f23da040208fc011119a01cc075c0eb007504060088837064e227a039c84b18ba04d40808073028a2322080c19d117101ce01d80730202212a034c06900750406439803b0a5204043c2809082030324461861103d9032646580118022047c064803e813f13a4284831d00760ba42568055166a027c06b87d70fbe037417c878b1dc61cd414686d706f205cc2e8824b04390046008852902e2040401d8787023d0406080818b023e232419484e9020222e402a87d71dc61b5c2e8803b07f206148f8411f802232da080c0112215026e03088808023026c00880c99e7600ea04dc01122fa026c00881010075026e0f28c5d026a00ec008815b0122026c27480550192218204dc503026a026c08f415b83ca212c28688c919de218204dc7f30c72057404d872282030ccc1b0830f0c722a34370815a80230044487803a80230044364803f026e00ec07a8391117103d615680cc802300440808880802303d446480111172212c0a2c4e9045103d607a88c909d200ec09a88731096051404840f583ca2324430883301ea11a20f2d0f5118506c681890e28357097c788417b82f6263a06dc0db11d5060e1a084fd030607920bdc483036103ae29280ea827f149409f416b895608c205ec4fb01790406141810082b7096c15040df896e037a0a8c5230b2503ae075897a827f04dc4894027804e05ea099c74d00e1047608e8b6303f62d4a08ecde50ece38ba073cd611d5e121c74440db8d46237a05ec13908a6057204ac5d10086106203ec62d21050186030803a80e714a4495406181ce082c03084ad00d304fc45c4061841601a42748283020201f4286852f0fae3b8c030827505d633844f7868301e61b5417a919c80c301a4274807d0a1a14bc3eb8ee30faa3b7c1058503026a01cc141810104ca056c29485ed01da041445c811113e22a9413b82f5015a250436b86d50ba21a0c0308b5b097a11ec23e845107462b3c0d5407d8416362c09a806900e60a0c080826506ba0cc40ad80bd04ea0bac85285ed01da338404a87ed22921a0c34789ef040621f40e6850718e6174403e40bd80e60a0c080835d02b602f44ee890c817b082c09a815b0dd20474082890280d301cc372820b00d212b4100822d117101a6039816b041602f417582830202099413a8d8b06ba17b46708095026627bc347869b01e621f403488b9015a05442608f7c817b140c141810104ca056c29481f30e1218ac05e84d31172044425680f91ace12f41cc80db01da126a0f9c1350dca07cc0484201896226620b5c0730dca056c485411f888622a2073c15b196d01ce039803a812f0cac1008af08117114c07340738a52056c0b782830202025c294815b02d60a0c080816f06ba0cc43c2811f070e0e2404587150bda02546c585230c722c9c22980730029022e2f680951b1603b48bc86950bf206648a585e7084211f45e28279011612f40af8ab0842b14741fc86b68417056c62e41ab98aa) (ReplayFast.packedGroup 6 0x30fc5f281f90516024c3a442a5859207542b885bb03dd024e04980ea83df07bc7338c1f04b639720f7c1ef04ee091c73f41ef9852090461b41df81d615cc1648071035a07542b881af0b7615b410d87770eca1f8400081bf054a2d1c60f8e011cba43ac3fa81df19aa145c21681ee854b15cc1648071035a07542b881af0b7615b410d87770eda1ea42ab8093072d086e16c8e6a83bf0a9473641ad83a2075416485710b76045616e8e1e81e307f45ea40ef913604544394093859216ec20281d50ada16e416c8411059e024c053892f0171024e2dd82c903aa06fc2b9807103ea0bf43b287e103a215b420282d908220b3c50485710ade024c1c2833f0436059c70882dd05c61bcc28b82f3029206b415788b904be0b5c6148e7f05a610b480281ef1aaa046468940938b760b240ea857303a215b416c8411059e15bc2b880ef146a018404981de81df16ec16481d50ae601c40e8816b0ada101416c8411059e15bc2b880cf0b7203c48ca87f71db203bc7ed40f188220b3c20280f1056a230c2eb888285c70b8c6148c071af230f2171c247054a43ac70242dd9822091c71142b5856a0a2c1238be485b33a0c1238c3a85af091c6ec8c0685a73364711804f1c090b3e5ec824719290b363818892859316e446180eb0b76080445885710ada03d2163c3b70b2a301c1238e00828f1a540a342bd825630ea15ccb81045a2e6215bcbe9049e2f8a15acd1305163a1a152c24704d63a1213cc2e505e609e2151cc4704a23a3a0f9c1f30476094461341f3986a09ac73240cf819e3a1c61f82471cdd06be03891450056307a067c0cf1cc6094461240cf84d6033a0aec15d03e606ba149cca91d82103c753421f986e087c6234279822235320d3c4a7034d06ce62182471d15062e25d839907d5061e651848c81cf039c0c38489090a3552093d0910409048664a82571941045e77381170365035e7388e89048e3102067cc31047630fa058c5170c1644947e3405784be22e2001c05717f6000c69482a302423652001c05717f60a8c6ca800304c201c2001cd9100ae2fec1518d95025636340c58d770b2a000c02b8bfb009609ea001c05717f60a8c6ca812b1b1a09e46cf82c5024e33ac067804b0f621ecc3db90231e8a1d0406b8a730906000c0888a7f029a02c465c42798546365402b8bfb1baa12141524057856a0a4c6c883e71b2e161c02b82a304f23652149c057056a0a8c6ca8d91052609e613c82a58f663d1406b427980ae09e415a429385460ad41f58d910b2a07046bb40579b220ad41518d95090a121c6cf8d29056e0b4c1528d770ef2015c2ca8292856f0a8c6ca84871a52120c86380b4856b0a8c6ca8d91049a01c2101c59504050ab62cc86752236367435d42a5855e0b4c15242a9833a2022153c14301e10a966ec8d7685473684150c53d01d500467dc8010853f313c75982511d310a7633081a885372f6c5eb846d17a10a660b280ea852b195c7fd42938f6a09ea147c57111790a362ce904283bb13cc225411d8266047412681dc80230ee4008428387720e4a06bc3b901ad09ee1dc83b284f30ee41d7427787ae229a137c3d5114d09ae1e988a684cb0f44453426187ba229a12fc4af114d096e1e588a684af0f244534251878e229a127c3c5114d09361e188a6848f0f044534245877e229a120c3bd114d08ee1dd88a684730eb445342338756229a118c3e1114d08b61ef88a6825f0f6c45340c98ba20322012c12f0049026e329809a845721740754019860e00620a3c14701d507662b881d884530f3c453422383d20ccc1ae831a842f13cc075420f9136082e17488808407015c85440d18a7a287477684f70ee214dc363845d097611ac34685c7114e1e8c2cb82d1211a18144ff910f01a101a603483f3114d05be077816e840310fc45341f3881e36d20f6c8bd05a1079634f87a4807700ec45c41df88a61eba0eec7f903ba31c40fc8c9a83bb07dc0fd8dca82db0fc40b641bd88323fda013c673004d06be0ae8c890816322a0aac3ef02aa229a0d5c33b1e3201820d1c45b148d042608487e681e346540784081940e0bec0404037869a258c3cc881705d2144c39689f9034600da0d4c1311ec506961d29056834703cc34d82cd1171067626592128323077470b8e151c260eec4b8416d82da229a0c5c1bf037a0fc445381bf037a05b20b9c57b208611c41fd83a882e327ac45c416f8d2a45520b6c16d02e205bc0b98c2a830b15345974091812231fa01fc4f507f200fa0c0c26318e500f64068149007a3b9a0bcc4f319d105864a380eb02c2135a068c0d114b6309c1dd8c3482eb064444d41618a7a378a010c32f02c20082003c563000d0086289802082e705c41e28c4482e305b40b783db078630b20b7c3df07ba06ba0b6c22b1a4a0f841e58e8082d713dc0d2415582aa28543948a6482c3144c15e415d9c7a39442068c8c82b73954647840d1c7d055650a815507a60eec616415598460f1c7304153869a20820a5c70b0e9d051e27b820e828b00e481440218bae0082061c4b90185014e07b847503be014a098c4f5140a292208fc7ff09c903d627a8c7881a3019c52d83c707a63992064c0b9144203d406885db0191043e09c82611b320024012c0250ed20c5c18280430ba21f9200cc31500320a8a032c5710aee19ba010c7f10afe)) (q (ReplayFast.packedGroup 6 0x1060be856d04de043410d817d01ea0a840208123177a197c0968aab0db62412020c17d0ada09bc32f821b04620a8483c86050c020d0412c8125117207b4073805902ae01040b441bb8d7e0bca0bec2a1025221ac0b2401d854222c45608f55003a059414980330752155c2bd817d0126093c18b417d852639fc64f8ea900e2161c0fe81b303fa3ab40e78e4d02fa0a1c3b58f4f1f9e1fa42a285d70b4d024e64b824f1951007650c8f5501ea0a8410f83191cfe327c0388eab1d5207f42b2858d10c2087433281bb0126382c75781d1003a0acc7264319854609442078c96862f103c747426f8cbe3c3a12bc2bd042e19e2114cc8505b104a611481288483443c17741ef859a086c07a873e824707bc09181ef0482308411d8c2a848307bc128826b1cbd02be2529096808b38947038e451b8e34547488e95015e3bac0224229845204bc12b4229848209341148e60848339a41208e8084af04a412b826f1cb90c56106813b1dfd0c4e2278308861f197c17141298252399c72f824f1ce904a60948e7f048a3a9a094c23b04ca3a32075c12901d502c605880ea817302e407542a9855203aa0c5c18b01d50a7614e80ea83bb07740754309956e03aa102c20501d5045e08b80ea824f049c0754307917603aa01bc03701d506a60d480ea81a30344075419d833a03aa01ec03d01d50c167e380ea82f305e4075403f807e03aa098c13101d5030e06180ea8297052c075409f813e03aa0cfc19f01d506260c480ea860723040754301938203aa17fc5a301d50bf629680ea85f7259c07542f98fde03aa17ac82f01d5082610480ea844f089c07542ef9ec603aa175c78f01d50ba626680ea85c7135c07542dd890203aa142c28501d5043608680ea85b343e40754149829203aa16bcee701d50b4e20e80ea859f270c07542cd94aa03aa164ca2101d50b1e7c080ea857b145407542b9897603aa15ac4b901d50a9e28b80ea854b1c3407542978e0e03aa145c51901d509ee38180ea84ef146c075416382c603aa12ec71301d5096638880ea848f1c2c07542438a7e03aa118c53b01d5086e29c80ea843313e4075421189ee03aa106c4f501d5080629b80ea8023163400841f3849e3dcc62041f193521a8c4c040c9807603220f4c4b501d5077e90a80ea824b049445841679e8203aa0b2c0eb0a7a05b209ec16701d504b602485be8257315c75c82511d410046008827a825313dc386853e824b0804461412384c209341148c1c8127012478740318062024c5c2823113ad024e130812f13bd00c615c89da805f07cc09640218126008446180eb0e2600bc26b80eb006222e437486b9007603ac38980fb092e35d2017c0eb0e2603ac44680fd005d024e01088c30532212c1ac80eb0e2609b43e288b109de2204853802e804322c4277832f0bae008452980eb02ca212a018c165107d0086458832f15f6202c40b863d0dd2183430880210062024c45c803b0d7227ac06488671f6a20fa049c0210c221834458832f15f6204c29a85d709de04f407581650afe2064422883b01ba020c199881d11ba07a412e835d152e043c10c883d1dce0a5c0f3403180421844458832f15f6204c29a85d701d6059441d813d0afe21140708210804322c41ac8020805f135c45c400f9c96003c61a812b024a3a5c68c846d03e63a2a007ce4b001e346408d8d5b00b63e9c8718031006632746e98e650ad602bc3b687a91d161034049400f9c96048c74b802f21de11b4887800f00ba399466d90bd1c1232740948e9d1d16074c0e6840d1c5209646e9412984ca3a2a091c129024634643a38d5a8367087443041af809222ba058c05b016106b60fd8bd282d71bc47f38f068083438c02040f5809222f2064c0c90a96023a05cc4f3097611b422d846b1af902c6279806f022612d433c405183a607041214049816201241648e570ae6012416480b10ade483c2b88e730ada3ae42dc80eb01ea224c03880b9035e01440d987eb194d02e62dc856f0ada15cc1648049016205ac075857101ea06b405c41b3835e27f20d6c893049607c484d8eb9241e01420b5c0b1059238b40e982c90ae202c42dd812c816303ac29e80b0817305d4107827520d902c605880eb0e1615bc2b682cd00920b242b885b90b7603d40b581b3035a02e415e8ea8836703d416681d3118602e4715886104a6226a0b5c56f0ada15c407580f509e611f423b8fd5059215c42dd903d03de074c58540b18b7202c429e856f0ada077a058c20d0366012416485730ae215b42b785b90b76155c03880f502d61c5c10d8e671d5a00ac6d2876d0f5211f4049816715820a9c661903d0161086e12f8149117105ae2b68571041a03d42b982c900e206cc2b786cf125e05ac05388b7194a3dfc648420d8ada15bc2dc81df8e2a1c6c19b91768367012416485710b7638ec72682411c8506be208820c835b38ec7268277182d04b60d98e7281af0bfc65740cf95ae3e9a049c02b072d01260d681bf03aa0b242b985710ada15bc2dd8071035e0a940ef80cf04361ddc3b287e11f56012414585bb0ae20b240ea81bf035a15cc03882a503be15bc06781af0ada086c3bb87650fc23eac024876d0f52091c68980930259012660f8e011cba34340248dd9055e0b1c2418b79004e035a145c2a503be15cc16481d500e206b42b6856f1876) (ReplayFast.packedGroup 6 0x3b48aa40258006002401983a9003604f40b18a1900de016c88791df030a09bc247805d042e17b400b846d16e60a8405982788037000c0048a190066443c8ef83a9030a09bc247857b00de016c02e8fd5042e21ac1c2801708da0a8410b866f039e09b46be82db05ca3532004c003054e182c02c910f00660c6a001c01b00060834153873f07f2182c329842700ee09ca001c003063202a2001c01b0ae240a400480650b661ffc012845b0005019600d85711f76085c45c801784be0b64020801c8007006c10b81d911720a9c272800304c6199432d81d105a2200403a400380360ffc84685711f7611ac7aa9029071a000c329806513fe04043408017058e022617e8168802f006c2b88fbb054240a40068f550006194c1688a7f08d612ac00b81d9071a1ae407280751626304c0df808880cb174445883f510c2450c068883314b213bc3ab4003800606ca00dc16d02aa116c2358217014e006c151824f04a2277c01f82a709ca0ffc1508f5503b60784336806502f63f2c316800915760b0c05b401b814e05b40aa846d0436116c00d8c39170e2e1401f8f55023207840ed82a1048a0a440bd401b814e05b40aa845b1ee627644eb801b007e3d5200dc16d02aa11ac116846d043618f403881e103b608fc7a787e90035029e0b6815508da086c235822d08b618f445c8233014e032c7b9855b13b2275c01f8f5500e2225c11f40cb814e05b41508eb4814f09b40b6815508da11ac10b845b0546093c12889df007e029c6be820f04b5029e0b6815508da086c235822d049e0944151826d1172116c4ef803f1eaa300411f87650fc208cc11c826905c206dc6048dd9032a0abc07d834f05e6091411582ab02221b64180816317ba0c5c11280da8037006c0f98c4305860a5c35c40898c7a075c04482af05e606ec11586088113094411c8c0b1bb21dcc3ba8f4f0e8a0334044829b17a608fc5ef40899e9e029c5f08c0317da032c44480890e49029e0fb8db311123162051c2031bb1000e095813304a2000c0fc80f0800706b40014099838a3762042c25d059d01de09a8137008605a202fc297133e017c14b816301d2258c3cc88fd1dbe2a1430e88b880bf09744c34043808604f48e48299031243b4053819f00ee028c01c82cb054e41e4042815480870a6409e805f044e010c02c82491fde18dc04c4043844e017c2108299027a05542cb865301520a84096804304ce08dc89040a987da048a02fc3f9054e10c414c813d026231ec01c80a91fde017c02c80d901aa043c150816d01560a3a087cc7b059a11b44f98aa1023229ea06cc2670de5035614c813d026231ec01c80a91fde0164153803f015600e409e82b702da0a3c0ce40a9821e28dc6cc822301b200fa04cc35d05320ccc04e8f990bd609fc6cc4043854e026410682cf07f20f8c5d49079086217442b6815f0ca6165c02186cb1f423ebc27282d3050a19fc30182230b89026614c813d014e465487681890132067c165868b01520f948e8822280fb01f4401405184da075414c80d520ba0d743168050831304f4053818921d90c2e1278ec48193096412e82850191035618580d484af07a412b4327843e312a048c21d0121057675c8ea1047639f2048c09102b90c96035816c84ab09544bc428b852e0a2c175411792d625d446d811712e500a6287802902a50c7e20b88fe853f3d5408e4121841a444c11386550599047608e81b28127024c090824d025e3262116c29f045a3dcc1278c3e845b30c41168e8685030a9c1404145824605140b642ad9b2618a415642b39d4a3afc1288c5a85470a8c128822d16d90a8e4f0824f13a9091615182b2837306e4122431ba1c6059a132cd6304ca35aa17fcd4b1a9208ec6a3424585420912159c2b317e10a8e1518d57045a35520bec17d1ab5008601088ca84b7096c17f8e43045a391a17fcf7304a2393a159cbf5049e2fca10dc2b30436345c1288d1a84370acc10d822d1a2506e615081b90476099474e424585fe091475a4319854200ba18bc31717e90086419802111910c5e6288c19058a1ae215bc45b042e13942459124854709447b98d5e83fb0adc0fe82a304a2314a15bceb51d163dcc62142a3849e07f212dcc17182a093c60c41b985fe39941278e78822b06e408a415d82ba24c2122c2451d1506e60dc823b04d6303a0dccc0d04a23872095c2a30372094412d812b1d510a8e0dc8e8304c20a8c095c2a1025506e66178c3b049a06e41514287909e21340108822838b3bac11f41b98542315a011c02319fa297c52e8d01049a0adc67f8a1902ef116c01f402383a606e40e281cf19e6346c67a8d07049a0c5c2ca8d1f08d600cc7d38d21221e33942b482871b121dcc7a78da502ee008c0fa8c6105de45fa18bc317049e099468543179a2e08ec68742b799f208ec67d42b3856e2f92149c21f05263a52137c26f043e0acc74a821f049e3aba159c26f05420a4c1278ebe85270a8475241f383e630cc1168e8884df087c76182a11d99087e12f810d1171086e7b9824f17c907f674e822d1869024e0498c9e82e705cc0fe8c35049a310a0fec26104b63a2a0b9ceb1189a094474b4117869a101a069c2bd042e113c272807f00be21f40b980d3022d07c62cb812c82fb354c11d8d6282f701941d440db81b605ec20381f081eb318c633823b18c9))) (q (q (ReplayFast.packedGroup 6 0x24e1368093003a05a2049c16304d2024c15080b90362073c0618257016d030e1138657157902e605a80930542058c134865b03a20a740b080b78006003a049c09302da199432d82288127058c13481d30362024c09088b6816b05940fe402f842e00ba059c21701bd01c62278070814f083410a40a3856a229204fc1e90211026e13d81c281170fac0944089856a0faa039c2b90115019e10b88d480bf09ec7bd40238272008a02ac1e903bd0126183819e808b09ec8ab403d85920a9c07582d30d1a11ac2f0908d0572002201cc28b003a0222017c2b900e5007e02a8860803b00740f48003054200bc0b1801f019e30d200ec13505020072013c1ef02510076153803d1172097c001821904860a5c0178041004e00e4094801d0cb219940e681c103aa050c72f847d2236011201cc0031855009e1538049007a086412180411172097c14b802f08c6118400e8f5500063eec01c818500be443c05a8d150526009c749405f97fe2f9c6248027064d0126153803d0432090c02088b904be017c02482a70432090c02088b904be007202fc2a70432090c18480ed02862b0402f895e807b0a9c0758257007a0c4c03481490286027a01ec85b089e00f4024c1430072077201ec2a704ae08641218165054e216c0758049013e00f2017c067013600ba04fc2a703d217b437a8fbe81370b8c0f48165015216cc32c86650cbe026c0a2829e813707a40ef844f203600040b18135074a034c168402f854e019c10c81351172097c01782430502006e0b2865f003500be1508163026a0a040178ad7003d00be1508067005e40a40fe4089a1ea022204cc5ff16b5025623b809f08a6460a047c00d02263e9c15940438222010a008c2550021010e15c800c8023010c08883890021010e08886b91ac2023c04a8bf705de02641cc804302cd02661538a9f153a087c1358d651392354204ac08f05de023c1fc804302ce00cc7ca910e811f044435c8d431ac2023c6b486511186097416e826e811f1ae40888d61011e16f40018d58811f044435c88c30022096406482671a8619243278d6f0136023a048c88d01ee212a03bca25109501d61d082a880e309dc18a81a480cb0a9c6f182d1202e042c401405d856a3d1a02dc0391fd5013e036806b002900ae1ac80c280471b2c22c803e803f0b74006c023003e004402d81d3039a07040ea806521de0164006802b00b9003687780591d1639cc0388e2d1c1a337490e81f503ee0034653402b805639947108e0319ae1654158902501f2028a015c23b1c52374c704800f19b615ac01582b1080a013c850877280cb007c02d81d500460044528805d0236346411d8d1080bb392c11d8e4080b70024011c065003e00cc037910f00ba008c0e781d500ea01dc2368091055222e400181ff00b6049203ac01f006615ec03a83a881233a2c74e812f1d2d01de03b8dd31a32382466d8ea31d3a0244714407780ee093c66e8d1d1c1a3af40388e2d012307146eb40779d96337c7078ded1a4638cc11f85951979008e1718077003e00cc037805d221e019400880b5012211ac45c8a5101f603e404a8cb31a3233dc119824f204a008a04ac11b1c96396c04c8dfe8123007c019910f040901de00f803300b6095c814846d001e22e412f830b03fd01d6120801e80b7016c00f4065803e3d5402dc0330481007e00f85a503f9007e008801f18a6016c2cd8599181630d4159848f0576028a02dc01f18a604b461a82e30005007e0b9801f005e11b4589401f805e09440b9801108da007a025c227007e07c42288adc803f046468c40119ac6016c0088d5315422a8c00f8d5b049a05dc6b3401f85720b32008c011071a05f2008c05b041a1014032838d15422a8c03a8bf9003e356c0088d710b2e0a9c63d83f9007e15b483c85551f5e19dc6ba8d730b22159c554906b05050046025805b080a004203ac05b00ca0fa4166406585ba099202dc2dd00b62fe41288d5a80b70b746ad817d049e28646b54051801219bc05c845b012900b615e82b5059d00960f882268037051400e401791720004004846d08b60804150816903fa04d40678033037a006c00b8e8a803707f4037805d221e019c11980171ac6347466e8e0d1d72046c72b80c50392298c2508070802f0904092400d828606c2004c1b90251000e45c801b054e00240018217002e17440209079004a07540e080490b66194c84682d108a20164887805121c643bc006847f14fe3e3c33a82ad0d1e182416d89ff05ca0bfc24780fb02b6045a012c009002e010400d821703720b6200bc00904be000c0128403003a002410b8003004a100c00b801b037207340e980490b6619ac56e87ff0c3e18a42288805005a0a64067821d10c20a1c09980f9047603d46a081fb1a9d00b633580030012100c10e801b054e05a409b84e5085a02d44588861034207e40ae4025842e002409e80250bda005c00d8009000600b40ea81cd03a6083c048402d803606e2012c13d0006058c10b801b0012438c02c8fd505a2477c312802521e6434c23f4025827a058c86990e300b23f5402d805d22fe09a4016813d04660774150866f03aa26ac16d82e503220bfc24780f91bfa4094669401b8012000c0198f5510d6443c03783a923be017402d857b030a006c09e802522fe09a44e8833f124e035c18882df05e6) (ReplayFast.packedGroup 6 0x15a002c00300160b34004836f11861c5c0088017054e1b1c1fc820d18f600145008471040e06a2002c00317020014320864b174207c45cc40178006002c004836f059a1c5c36380170f4e00fa00bc003054e00241b7800b059a1c5c2ff86db0dba004436383f909be3f5400983a508e61ff409f8cb08027059c0ac847c80230b341fc87f301560e6404c802f0db611f40ac8fd4801f000c4618819127a15fc041881501c21cd4440867b031a21ca005c2b900120dbc00581e90006009400b400b85720a9c001813700120dbc00082f5007e27240d1816705de084c060813f21c6027487d81148013002444d800f029622e414c884b011a232409e883309e20bec005887312fa2202007c0031196230c14c884b047a21cc3088d85015a0bba004c0091136232c14c813d1066023446484f1050a1a6c446884b01220d442d788810017000c1538331027a20cc04688c909e2091c660836111860bec43982f10716092c13388610bb2078c04b8083157a0a540b3400991361ba414c800f0016002411382a1015d002e810822705de471489980a708ae008c0008f0712510026016800c800700cc0138003001603b4008400380120a8456280028017004401380290026006419d8b730072058c00e802b0646002400588b904ba000c035804f128201ec03b803b1d3e05d201dc2a7001209743d3823109ca114415080030b7a1a5c56e80a480270cec5b98039000601cc0094039800616f4134817f0e7a01b403580e300c100a60138163002200740158323001622e417082ed144a00a2013c01d069a004401580030b7a20cc013860d0072218413486690ba2101c17081a6807300ac41980090542000c34280bf1161009e015883309e200741918009001622e41a6850f00220a8400186ed10361d547718ef102822ad449e80dd0d06174458380bf116d004600e802b0646002400588b9054208c400185bd00660d34008803912860dd4306879b1dc6220411780270ba21b4c2c5868311ca0e6404a8068804f00ac00e80030b7a2c6c33488d904d2009c46b818f11c900e6105801c8023002412e820f02c600740158323001622e4019834d000616f4512894306ea18343cd8ee30022062c47e40118056007400482a5000616f400891eb0b1500ce001828b119500ae00482a511910076004825d1135002e004800b0cba0a846f1800b001219744a3801c804f002433182690542000c2de8b5b08560ff40c980a0803b002c004865d04c60a84032400b8072002412e87a7054a000c2de8033001600740b1805520420a24401807d129a060404484e101660b5c2e8802702fe06ac3418ef305c20d1401d802b06463bec369402b8076002c001803300aa01f4270800904ba1e9c152801d02c625340598289100616f40c08089004e3bcc1a29021007205fc0d582e105d2020c496869b071a17441fa80f3020a00f401588f5008212fc18f87bb057e1f02020c2a7003a058c00482a5001600cc02a80030b7a00ec01e802b11ea408440181810112009c01c894d016605fc0d582e1125a1a6c22782a102a60bdc083403d80120a94001828b135100ee00580030066015403e84e1001209743d382a5003a058c4a680b30512200c2de81810112009c779834505ae1a0c1748083071a17441fa80f3020a02b4145803d007623ec0158990807713b401d403d803a000c004825d0f4e058c082828b11ee00ac4c4403b80120974368880b10223b7c3dc814f082e23da005c033001600f400482a1000616f4020808900ca189401d40418066002c05d803900120a8400180c702ae01d201ec0390006136c03f80c702ae1732005c0030016115c08185cc8017066c01980391b32002415080030b7a002c0368c6b00d100ee153800904ba1e9c1188003073a113c08f403980120a8400185bd064900ce7c9801d02c6002415080030b7a0fc402e808900ca071c30f830511560a34200804f10fa05aa013c2a70aee002412e87a704620a940018399089e013200ec01d159a000a00ec00904ba05a4001806d0145006e363855c802309b4131826911f223b4478818f1215002615382eb0007000c12e82e300060044004809304ba03940c3828080230a9c0018009010a0a6412e8042801f00ec00840098006002409e80390041002601e8003854e00740b48093042e006c1708175041e03fc13a8e7b0006090c00484db004e02a40b2865f001e01fc02d8f5f0239003e0938003854e006c1708175003a05a43d38001013e083c00180930542014400785b90095006e00e8169012601c404f800300360a84006816902ae053466d8e291c960b041628e090b0a3a9200dc01d02d201c41b2800909b6006c05a8f61004f019c037401b854e01c400484db042e090c3d3801d02d2000404f88b900060d94049865f0036009c18a83fb074a107c8469159023a09f40e581b505a9006e12f8e4503aa006a004c2a7042e1e9c4078243003a05a41b280871ec2438c037800900661c9c02040098126047403c81cd1eaa0022043c2a7010e0592038c2a70072085c000801d02d2024c047824301622c0c35c82571b9e02a40b28071061e3d547dd811c8163043401c808f000622e401d80b101ce392474a80b7025e075474d40b1854e00e401d8003011e02c405bce891d2a0984619408f854207a435c803b011d)) (q (ReplayFast.packedGroup 4 0x24289883306421d644398001116200d4430919900060dbc4258009000222c400288c31066232c0ba800680130014465800b001222040cc8063117203f444640058006002c1b781471102003c42580050686082417c887301de014c44640058006003c425800b028e22041b78001116220cc02f83030ba221cc077879f10c200140c188b90afa2232007c0030016051c13d80011162230c322804510c220cc12985db04160202005c00311920c8c4618001116228cc40a873500163cd433d884b111a21cc527801e8017000c4618001116223242eb800b1032003c1bd400b82c620ca004c31d006d00161538341089e07a4108827b0136254c1cd400180060a9c00083f9001602f400280ab18f609c41d2801102760c3400a81af152600c2002c2a700160004004836f002600140568f33032e1e9c1104013874615b40454005854e0014000800b059a004c79981ed032e08845208a45025e28fa009c2a70006001400080bd0016004c0b383a51b32005c18690c5035e01640184017854e0004106822102a1004e2e884210022137c023830880230a9c0084005854e0014000800906de1e9c008c221032e089a002c2a70fe6020c1cc85d10002002c00485fd0aea218400986c11e6618e44394001802e02ac004836f0f4e000400283f902f2) (q (ReplayFast.packedGroup 3 0x1e4658003000e0bec43980011162023446484ed118604f44198247050a1a6c2f788610012220454b87530f1a039444682990c9a212a004c003000e04f441982fb10e6000445888c30bde2184199824712ee0a9c0018007027a20cc17d8873000222c446185ef10c2091c660808d02fe0bc413381e51309001e44d80058006001c004888102c620cc0059179026e000445888c3006a2184002888d06ca006c13a80ff03ce07ac0b7899c800b001c004888102c620cc00088b109de002c34a800511960b9c4ac82350f32037440b82d702e10026003800511960d3400088b102c60dac41940078006001446588c31096) (ReplayFast.packedGroup 1 0x51136000414c813d000e1ba4010884b1066000c12c82dc8007000c0038259000222c4461800d01e645ec2ac875f0eaa2964430804910e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32012 : (runProg 6 (evenMask 217) (s32012,get4 s32012 0) p32012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s32012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1119,Z6052,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6800,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R Z7589 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z244,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z244,Z244⟩,⟨(R Z1304 u81 81),Z6244,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2188 106),(R Z6973 u99 99),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2942,(R (R Z7770 u99 99) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z551,Z5284,Z551,Z551⟩,⟨(R u93 Z1485 93),Z6456,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z7232,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3292⟩,⟨⟨(R u84 Z921 84),(R (R Z5705 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1644 80),(R Z6602 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2575,Z7494,Z2575,Z2575⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,Z6090,Z1146,Z1146⟩,⟨Z1969,Z6841,Z1969,Z1969⟩,⟨Z2817,(R Z7651 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4859 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,(R Z6290 u64 64),Z1353,Z1353⟩,⟨(R Z2237 u99 99),(R Z7010 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3016,(R (R Z7790 u64 64) u99 99),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5451 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1503 29),Z6488,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z7280,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3318⟩,⟨⟨(R u84 Z970 84),(R (R Z5863 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z6638,Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z7511 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨Z87,(R (R Z4773 u8 8) u72 72),Z87,Z87⟩,⟨Z1195,Z6142,Z1195,Z1195⟩,⟨Z2044,(R Z6861 u104 104),Z2044,Z2044⟩,⟨Z2843,(R Z7696 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4896 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1394,Z6382,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R Z7087 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,Z7818,Z3105,Z3105⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5548 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),(R Z6532 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z7333,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨(R u84 Z1025 84),Z5976,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1822,(R Z6688 u64 64),Z1822,Z1822⟩,⟨Z2681,Z7529,Z2681,Z2681⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1232 84),Z6192,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u106 Z2170 106),Z6911,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2879,(R Z7735 u99 99),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5145 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,(R Z6418 u104 104),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7165,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3206⟩,⟨⟨(R u80 Z806 80),Z5623,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),(R Z6568 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R Z7375 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨(R u84 Z1041 84),Z6008,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1838,Z6750,Z1838,Z1838⟩,⟨Z2762,(R (R Z7545 u64 64) u104 104),Z2762,Z2762⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,Z6062,Z1128,Z1128⟩,⟨Z1935,Z6812,Z1935,Z1935⟩,⟨Z2785,(R (R Z7604 u64 64) u99 99),Z2785,Z2785⟩⟩,⟨⟨Z257,(R (R Z4839 u8 8) u72 72),Z257,Z257⟩,⟨Z1323,Z6256,Z1323,Z1323⟩,⟨Z2199,Z6982,Z2199,Z2199⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7774 u99 99) u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z557,Z5309,Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z6464 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z7247 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3299⟩,⟨⟨Z926,Z5724,Z926,Z926⟩,⟨(R u80 Z1652 80),(R Z6610 u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2579 49),Z7499,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4755 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R Z6098 u64 64),Z1155,Z1155⟩,⟨Z1975,(R (R Z6848 u99 99) u104 104),Z1975,Z1975⟩,⟨(R u103 Z2821 103),(R (R Z7659 u64 64) u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z298,(R (R Z4866 u8 8) u72 72),Z298,Z298⟩,⟨Z1357,Z6354,Z1357,Z1357⟩,⟨(R Z2241 u99 99),Z7016,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3038,(R Z7798 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5470 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1507 29),Z6496,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7308,Z2435,Z2435⟩,Z3325⟩,⟨⟨Z980,(R (R Z5872 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1761 u97 97),Z6654,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2651 u20 20),Z7515,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4780 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6150,Z1199,Z1199⟩,⟨(R (R Z2054 u8 8) u39 39),Z6866,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2850,(R Z7703 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z406,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z406,Z406⟩,⟨Z1401,Z6390,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z7092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7835,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z715,Z5592,Z715,Z715⟩,⟨(R u29 Z1555 29),(R Z6540 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z7344 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3378⟩,⟨⟨(R u84 Z1029 84),Z5984,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1826,(R Z6700 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z7533 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4815 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1240 84),(R Z6200 u99 99),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u106 Z2175 106),Z6946,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2889 u104 104),(R Z7742 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z502,(R (R Z5190 u60 60) u124 124),Z502,Z502⟩,⟨(R u12 Z1425 12),Z6426,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),Z7202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5650 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R Z6576 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z7386,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩,⟨⟨(R u93 Z1070 93),Z6016,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z6758,Z1864,Z1864⟩,⟨Z2769,Z7553,Z2769,Z2769⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z6070 u104 104),Z1135,Z1135⟩,⟨Z1943,(R Z6821 u104 104),Z1943,Z1943⟩,⟨Z2796,Z7625,Z2796,Z2796⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4848 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1336,Z6272,Z1336,Z1336⟩,⟨Z2212,(R Z6993 u104 104),Z2212,Z2212⟩,⟨(R u106 Z2989 106),(R Z7778 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5428 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z6472,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z7256 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3306⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5752,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1734 u33 33) u42 42),(R Z6618 u104 104),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u49 Z2589 49),(R Z7503 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4764 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z6120,Z1172,Z1172⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6853 u99 99),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z7672 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1368,(R Z6366 u99 99),Z1368,Z1368⟩,⟨(R u12 Z2260 12),Z7039,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3044,(R (R Z7802 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5478 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z6508,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7313,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩,⟨⟨(R u84 Z1017 84),Z5956,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6664,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2660,Z7519,Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4799 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,(R Z6168 u64 64),Z1210,Z1210⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6872,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,(R Z7707 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z5071,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z6400 u64 64),Z1405,Z1405⟩,⟨(R u109 Z2317 109),(R Z7117 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z7846,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z5597,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z6548,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z7360,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R u84 Z1033 84),Z5992,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1830,Z6714,Z1830,Z1830⟩,⟨Z2734,(R Z7537 u99 99),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨Z194,(R (R Z4822 u8 8) u72 72),Z194,Z194⟩,⟨(R u29 Z1255 29),Z6212,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2179 106),(R Z6950 u99 99),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2893,(R Z7746 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5232 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1450 84),Z6434,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2339 45),(R Z7207 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3242⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5669 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1627 u16 16),(R Z6584 u99 99),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R Z7394 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩,⟨⟨(R u93 Z1083 93),Z6024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6770 u99 99),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2773,Z7559,Z2773,Z2773⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,Z6082,Z1142,Z1142⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,⟨Z2809,Z7638,Z2809,Z2809⟩⟩,⟨⟨Z290,(R (R Z4855 u8 8) u72 72),Z290,Z290⟩,⟨Z1343,Z6280,Z1343,Z1343⟩,⟨Z2225,(R Z7003 u99 99),Z2225,Z2225⟩,⟨(R Z2994 u124 124),(R Z7784 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z5439,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z6480,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R (R Z7264 u64 64) u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z962 u17 17),(R (R Z5786 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u106 Z1749 106),Z6630,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2603 113),Z7507,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4769 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,Z6132,Z1186,Z1186⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6857 u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7684 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z340,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z340,Z340⟩,⟨Z1378,Z6377,Z1378,Z1378⟩,⟨Z2273,Z7083,Z2273,Z2273⟩,⟨(R Z3048 u124 124),(R (R Z7811 u64 64) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5507 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6518,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R Z7319 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3351⟩,⟨⟨(R u84 Z1021 84),Z5964,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1818,Z6678,Z1818,Z1818⟩,⟨(R u84 Z2667 84),(R Z7523 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4803 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6182,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2128 109),Z6878,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z7725,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5112 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z6410,Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R Z7137 u99 99) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3183⟩,⟨⟨(R u80 Z756 80),Z5613,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),Z6556,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z7368 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨(R u84 Z1037 84),(R Z6000 u104 104),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,(R Z6723 u104 104),Z1834,Z1834⟩,⟨Z2749,(R Z7541 u104 104),Z2749,Z2749⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4826 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z6228,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2184 106),Z6955,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2928 113),(R Z7758 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5265 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R Z6448 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z7228,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3259⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5695 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6594 u99 99),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z7490,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z1108,Z6038,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6778 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,(R Z7577 u64 64),Z2777,Z2777⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3855,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1122,Z6054,Z1122,Z1122⟩,⟨(R u109 Z1917 109),Z6802,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,(R Z7596 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z247,(R (R Z4836 u8 8) u72 72),Z247,Z247⟩,⟨Z1307,Z6246,Z1307,Z1307⟩,⟨Z2189,(R Z6974 u104 104),Z2189,Z2189⟩,⟨Z2946,(R (R Z7771 u99 99) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z554,(R (R Z5300 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z6458 u99 99),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z7237 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3293⟩,⟨⟨(R u84 Z922 84),(R (R Z5714 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1649 80),(R Z6604 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2576 49),Z7495,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4751 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z6092,Z1147,Z1147⟩,⟨(R Z1971 u104 104),Z6842,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,(R (R Z7652 u99 99) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4862 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,(R Z6292 u64 64),Z1354,Z1354⟩,⟨Z2238,(R Z7011 u104 104),Z2238,Z2238⟩,⟨Z3018,(R (R Z7795 u64 64) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z575 12),Z5464,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1504 29),(R Z6490 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7282 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3319⟩,⟨⟨(R u84 Z971 84),(R (R Z5869 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u106 Z1755 106),Z6644,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2626 u99 99),Z7512,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3632⟩⟩,⟨⟨⟨Z88,(R (R Z4774 u8 8) u72 72),Z88,Z88⟩,⟨Z1196,Z6144,Z1196,Z1196⟩,⟨Z2047,(R (R Z6862 u64 64) u104 104),Z2047,Z2047⟩,⟨Z2844,(R (R Z7697 u99 99) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z6384,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z7088,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7821,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),Z5550,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),(R Z6534 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z7341,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨(R u84 Z1026 84),Z5978,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1823,Z6692,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z7530 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4811 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1234 84),Z6194,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u106 Z2171 106),Z6922,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2881,(R Z7738 u99 99),Z2881,Z2881⟩⟩,⟨⟨Z491,Z5148,Z491,Z491⟩,⟨Z1414,(R Z6420 u104 104),Z1414,Z1414⟩,⟨(R u109 Z2326 109),(R Z7180 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3207⟩,⟨⟨(R u80 Z807 80),Z5639,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),(R (R Z6570 u99 99) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R u29 Z1044 29),Z6010,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z6755 u99 99),Z1858,Z1858⟩,⟨Z2763,Z7546,Z2763,Z2763⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,Z6064,Z1131,Z1131⟩,⟨Z1936,(R Z6817 u64 64),Z1936,Z1936⟩,⟨Z2786,(R Z7605 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z265,(R (R Z4845 u8 8) u72 72),Z265,Z265⟩,⟨Z1327,(R Z6258 u99 99),Z1327,Z1327⟩,⟨Z2203,(R Z6984 u104 104),Z2203,Z2203⟩,⟨(R (R Z2972 u42 42) u60 60),(R (R (R Z7775 u64 64) u99 99) u104 104),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z558,(R (R Z5310 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1490 93),Z6466,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z7248 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3300⟩,⟨⟨Z927,(R (R Z5740 u60 60) u124 124),Z927,Z927⟩,⟨Z1654,(R Z6612 u104 104),Z1654,Z1654⟩,⟨(R u49 Z2586 49),(R Z7500 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4756 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R Z6100 u64 64),Z1158,Z1158⟩,⟨(R Z1976 u104 104),(R Z6849 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,(R Z7662 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4867 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1358,Z6356,Z1358,Z1358⟩,⟨Z2242,Z7017,Z2242,Z2242⟩,⟨Z3041,(R Z7799 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z585 12),Z5471,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1508 29),(R Z6500 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z7309,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3327⟩,⟨⟨Z981,Z5935,Z981,Z981⟩,⟨Z1773,Z6656,Z1773,Z1773⟩,⟨(R (R Z2652 u20 20) u60 60),Z7516,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z6154,Z1201,Z1201⟩,⟨(R (R Z2055 u8 8) u39 39),Z6867,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R (R Z7704 u64 64) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z6392,Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z7093,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7841 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z722,Z5593,Z722,Z722⟩,⟨(R u29 Z1556 29),Z6542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z7345 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨(R u84 Z1030 84),Z5986,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,Z6704,Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z7534 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4816 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1242,(R Z6202 u104 104),Z1242,Z1242⟩,⟨(R u106 Z2176 106),Z6947,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2890 u104 104),(R Z7743 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z5191 u60 60) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1440,Z6428,Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z7203,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5654,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z6578 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z7387 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3493⟩,⟨⟨(R u93 Z1076 93),Z6018,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6763 u64 64),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2770,Z7555,Z2770,Z2770⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z6074,Z1137,Z1137⟩,⟨Z1945,(R Z6828 u64 64),Z1945,Z1945⟩,⟨Z2802,Z7633,Z2802,Z2802⟩⟩,⟨⟨Z281,(R (R Z4849 u8 8) u72 72),Z281,Z281⟩,⟨Z1337,Z6274,Z1337,Z1337⟩,⟨Z2218,Z6994,Z2218,Z2218⟩,⟨Z2990,(R Z7779 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),Z5433,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z6474,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R Z7257 u99 99) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3310⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5776 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R Z6620 u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2590 49),(R Z7504 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1180,Z6122,Z1180,Z1180⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6854 u99 99),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z7677 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4874 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1369,(R Z6368 u99 99),Z1369,Z1369⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z7052 u64 64),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3045,(R Z7805 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5500 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z6512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7314,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R u84 Z1018 84),Z5958,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6668,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u84 Z2661 84),Z7520,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4800 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1216,Z6172,Z1216,Z1216⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6873 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2867,(R Z7708 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z5089,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z6402,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z7126,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),(R Z7848 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z5604,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z6550,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z7361 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨(R u84 Z1034 84),(R Z5994 u99 99),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1831,Z6717,Z1831,Z1831⟩,⟨Z2736,(R (R Z7538 u64 64) u99 99),Z2736,Z2736⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1278 u17 17),Z6214,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u106 Z2180 106),(R Z6951 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2895 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z5255 u60 60) u124 124),Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z6436,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7209,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3243⟩,⟨⟨Z883,Z5678,Z883,Z883⟩,⟨(R Z1628 u64 64),(R Z6586 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7396 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R Z1091 u81 81),(R Z6026 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1870 u104 104),(R Z6771 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,(R Z7560 u64 64),Z2774,Z2774⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,Z6084,Z1143,Z1143⟩,⟨Z1957,(R Z6838 u64 64),Z1957,Z1957⟩,⟨(R Z2810 u39 39),Z7641,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z291,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z291,Z291⟩,⟨Z1347,Z6284,Z1347,Z1347⟩,⟨Z2231,(R Z7004 u99 99),Z2231,Z2231⟩,⟨Z2999,(R Z7785 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5440 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),Z6482,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R Z7266 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u84 Z967 84),(R (R Z5787 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,Z6632,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z7508,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4770 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R Z6134 u99 99),Z1187,Z1187⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6858 u104 104),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2835,(R Z7689 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4892 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,Z6378,Z1380,Z1380⟩,⟨(R u106 Z2279 106),Z7084,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3049 u124 124),(R (R Z7814 u64 64) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5526,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6520,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2477 80),Z7320,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3352⟩,⟨⟨(R u84 Z1022 84),Z5966,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1819,Z6680,Z1819,Z1819⟩,⟨(R u84 Z2670 84),Z7524,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4804 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),Z6184,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u106 Z2164 106),(R Z6883 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2873,(R Z7731 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z455,Z5129,Z455,Z455⟩,⟨Z1410,Z6412,Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z7144 u64 64) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3195⟩,⟨⟨(R u80 Z757 80),(R (R Z5614 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z6558,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z7369 u64 64) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R u84 Z1038 84),Z6002,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,Z6724,Z1835,Z1835⟩,⟨Z2750,(R Z7542 u104 104),Z2750,Z2750⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4827 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z6230 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2185 106),Z6957,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2933 113),Z7761,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z5266,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),Z6450,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7229 u99 99),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3260⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5696,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6596 u99 99),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z7491,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z1111,Z6046,Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6794,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z7580 u104 104),Z2778,Z2778⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,Z6056,Z1124,Z1124⟩,⟨Z1924,(R Z6809 u99 99),Z1924,Z1924⟩,⟨Z2783,(R (R Z7597 u99 99) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z255,(R (R Z4837 u8 8) u72 72),Z255,Z255⟩,⟨Z1321,Z6248,Z1321,Z1321⟩,⟨Z2197,Z6975,Z2197,Z2197⟩,⟨Z2953,(R (R Z7772 u99 99) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z555,Z5302,Z555,Z555⟩,⟨(R u93 Z1487 93),(R Z6460 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z7240 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3294⟩,⟨⟨(R u84 Z923 84),Z5716,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1650,(R Z6606 u104 104),Z1650,Z1650⟩,⟨(R u49 Z2577 49),Z7496,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4753 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z6094,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z6845,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),(R Z7653 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4864 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,⟨(R Z2239 u99 99),(R Z7013 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3023 u60 60),(R (R Z7796 u64 64) u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z5468,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),(R Z6492 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7285,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3320⟩,⟨⟨(R u84 Z972 84),(R (R Z5870 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u106 Z1756 106),Z6648,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2628,(R Z7513 u99 99),Z2628,Z2628⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4775 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6146,Z1197,Z1197⟩,⟨(R (R Z2052 u8 8) u39 39),Z6863,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2846,(R Z7698 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4899 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1396,Z6386,Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z7089,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7822 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5584 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1553,(R Z6536 u99 99),Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z7342 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3373⟩,⟨⟨(R u84 Z1027 84),Z5980,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1824,Z6694,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z7531 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3690⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4812 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1236,Z6196,Z1236,Z1236⟩,⟨(R u106 Z2173 106),(R Z6923 u99 99),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2884,(R (R Z7740 u64 64) u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5162 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u12 Z1416 12),Z6422,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),Z7182,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3208⟩,⟨⟨(R u80 Z813 80),Z5648,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R (R Z6572 u99 99) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z7381,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R u29 Z1051 29),Z6012,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,(R Z6756 u104 104),Z1859,Z1859⟩,⟨Z2764,Z7547,Z2764,Z2764⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z6066 u99 99),Z1133,Z1133⟩,⟨Z1937,Z6819,Z1937,Z1937⟩,⟨Z2787,(R (R Z7611 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z267,Z267⟩,⟨Z1328,(R Z6260 u99 99),Z1328,Z1328⟩,⟨Z2206,Z6987,Z2206,Z2206⟩,⟨(R u106 Z2978 106),(R Z7776 u99 99),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5311 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),Z6468,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z7249 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3304⟩,⟨⟨(R Z934 u81 81),(R (R Z5750 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,(R Z6614 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z7501,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4758 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,Z6114,Z1160,Z1160⟩,⟨(R u103 Z2019 103),(R Z6850 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2823 103),(R (R Z7666 u64 64) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z300,(R (R Z4871 u8 8) u72 72),Z300,Z300⟩,⟨Z1359,Z6362,Z1359,Z1359⟩,⟨(R u12 Z2249 12),(R Z7021 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R Z7800 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5472,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1509 29),(R Z6502 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),(R Z7311 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3328⟩,⟨⟨(R Z988 u81 81),Z5938,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1774,Z6658,Z1774,Z1774⟩,⟨(R (R Z2653 u20 20) u60 60),Z7517,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4782 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z6156,Z1203,Z1203⟩,⟨Z2083,(R Z6868 u64 64),Z2083,Z2083⟩,⟨Z2853,(R Z7705 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4903 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z6396,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z7094 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7842 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5595 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1557 29),Z6544,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z7352 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3384⟩,⟨⟨(R u84 Z1031 84),Z5988,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,(R Z6708 u64 64),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z7535 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4817 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1245 84),Z6208,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u106 Z2177 106),Z6948,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2891 u104 104),(R Z7744 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z5219 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1441 84),Z6430,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2337 45),Z7204,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5660 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1595 93),(R Z6580 u99 99),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z7390,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩,⟨⟨(R u93 Z1077 93),Z6020,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6765,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2771,(R Z7556 u64 64),Z2771,Z2771⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3879,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1139,Z6078,Z1139,Z1139⟩,⟨Z1948,(R Z6830 u99 99),Z1948,Z1948⟩,⟨Z2805,(R Z7634 u99 99),Z2805,Z2805⟩⟩,⟨⟨Z282,(R (R Z4850 u8 8) u72 72),Z282,Z282⟩,⟨Z1341,Z6276,Z1341,Z1341⟩,⟨Z2219,(R (R Z7001 u99 99) u104 104),Z2219,Z2219⟩,⟨(R u106 Z2991 106),(R Z7780 u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z563 u76 76),Z5434,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z6476,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R Z7258 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5783 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6624 u104 104),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u49 Z2591 49),Z7505,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4766 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z6124,Z1181,Z1181⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z6855 u64 64) u99 99),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2831,Z7680,Z2831,Z2831⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4875 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1370,(R Z6370 u104 104),Z1370,Z1370⟩,⟨(R u106 Z2269 106),Z7054,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3046 u124 124),(R (R Z7807 u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z6514,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7316,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R u84 Z1019 84),Z5960,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1789 u33 33),(R Z6672 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u84 Z2664 84),(R Z7521 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4801 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6178,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2121 109),Z6876,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R Z7710 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z5093,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z6404,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R Z7129 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5605 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z6552,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7362 u99 99) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3452⟩,⟨⟨(R u84 Z1035 84),(R Z5996 u99 99),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,Z6719,Z1832,Z1832⟩,⟨Z2743,(R Z7539 u104 104),Z2743,Z2743⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4824 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1281 93),Z6220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2182 106),Z6952,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2921 113),Z7748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z513 12),Z5256,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),Z6440,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z7221,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3245⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5679,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6588 u99 99),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7397 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩,⟨⟨Z1095,(R Z6028 u64 64),Z1095,Z1095⟩,⟨Z1871,Z6773,Z1871,Z1871⟩,⟨Z2775,Z7567,Z2775,Z2775⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,Z6086,Z1144,Z1144⟩,⟨Z1967,(R Z6839 u99 99),Z1967,Z1967⟩,⟨Z2815,(R Z7643 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z292,(R (R Z4857 u8 8) u72 72),Z292,Z292⟩,⟨Z1348,Z6286,Z1348,Z1348⟩,⟨Z2234,(R (R Z7008 u64 64) u99 99),Z2234,Z2234⟩,⟨Z3011,(R (R Z7786 u64 64) u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z569 12),Z5441,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1501 29),Z6484,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7271 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u84 Z968 84),Z5788,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u106 Z1752 106),Z6634,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2612 113),Z7509,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4771 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R Z6136 u99 99),Z1190,Z1190⟩,⟨Z2041,(R Z6859 u104 104),Z2041,Z2041⟩,⟨Z2840,Z7692,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4894 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,Z6379,Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u124 124),Z7085,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R (R Z7816 u64 64) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z671,Z5528,Z671,Z671⟩,⟨(R u93 Z1533 93),Z6524,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2480 80),(R Z7323 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3353⟩,⟨⟨(R u84 Z1023 84),Z5968,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1820,Z6682,Z1820,Z1820⟩,⟨(R u84 Z2673 84),Z7525,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4807 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,Z6186,Z1229,Z1229⟩,⟨(R u106 Z2165 106),Z6887,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2875,(R (R Z7733 u99 99) u104 104),Z2875,Z2875⟩⟩,⟨⟨Z459,Z5132,Z459,Z459⟩,⟨Z1411,(R Z6414 u99 99),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3199⟩,⟨⟨(R u80 Z758 80),Z5621,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),Z6560,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z7370 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨(R u84 Z1039 84),Z6004,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,Z6725,Z1836,Z1836⟩,⟨Z2752,(R Z7543 u104 104),Z2752,Z2752⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4829 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z6232 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2186 106),(R Z6958 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2934 113),(R Z7762 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R (R Z5282 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1483 29),Z6452,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7230 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3261⟩,⟨⟨(R Z908 u17 17),Z5697,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u80 Z1638 80),(R (R Z6598 u64 64) u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),(R Z7492 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3528⟩,⟨⟨Z1114,Z6048,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z6798 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z7586,Z2779,Z2779⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3866,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1127,Z6058,Z1127,Z1127⟩,⟨Z1925,(R Z6810 u104 104),Z1925,Z1925⟩,⟨Z2784,(R Z7598 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z256,(R (R Z4838 u8 8) u72 72),Z256,Z256⟩,⟨Z1322,Z6252,Z1322,Z1322⟩,⟨Z2198,(R Z6981 u64 64),Z2198,Z2198⟩,⟨(R (R Z2969 u42 42) u60 60),(R (R Z7773 u99 99) u104 104),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z556,(R (R Z5307 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z6462 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z7242,Z2382,Z2382⟩,Z3298⟩,⟨⟨(R u84 Z924 84),(R (R Z5722 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1651 80),(R Z6608 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2578 49),Z7498,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,Z6096,Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R Z6847 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R Z7655 u99 99),Z2820,Z2820⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,Z6352,Z1356,Z1356⟩,⟨(R Z2240 u99 99),(R (R Z7015 u64 64) u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3037,(R Z7797 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z580 12),Z5469,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1506 29),Z6494,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),Z7307,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3321⟩,⟨⟨Z979,Z5871,Z979,Z979⟩,⟨(R u106 Z1758 106),(R Z6652 u64 64),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7514 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4778 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z6148,Z1198,Z1198⟩,⟨(R (R Z2053 u8 8) u39 39),Z6864,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2847,(R Z7699 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4900 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,Z6388,Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z7091,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7825,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),Z5587,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1554 29),(R Z6538 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7343,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3375⟩,⟨⟨(R u84 Z1028 84),Z5982,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1825,Z6696,Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z7532 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R (R Z4814 u8 8) u72 72),Z141,Z141⟩,⟨(R u84 Z1238 84),(R Z6198 u99 99),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u106 Z2174 106),(R Z6924 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2888,(R Z7741 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u106 Z495 106),Z5179,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u12 Z1419 12),Z6424,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2331 45),(R Z7187 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩,⟨⟨(R u80 Z819 80),Z5649,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1592 93),(R Z6574 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z7382 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R u29 Z1057 29),Z6014,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z6757,Z1860,Z1860⟩,⟨Z2768,Z7552,Z2768,Z2768⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z6068 u99 99),Z1134,Z1134⟩,⟨Z1940,(R Z6820 u99 99),Z1940,Z1940⟩,⟨Z2791,(R Z7622 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4847 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1335,(R Z6264 u104 104),Z1335,Z1335⟩,⟨Z2209,Z6990,Z2209,Z2209⟩,⟨(R u106 Z2982 106),(R Z7777 u99 99),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z560 u76 76),Z5421,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z6470,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z7251,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3305⟩,⟨⟨Z936,(R (R Z5751 u60 60) u124 124),Z936,Z936⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z6616 u104 104),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2588 49),Z7502,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4763 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z6118,Z1167,Z1167⟩,⟨(R u103 Z2023 103),(R Z6851 u99 99),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2827 103),Z7668,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4872 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,Z6364,Z1360,Z1360⟩,⟨(R u12 Z2251 12),Z7029,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,(R Z7801 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z618,Z5477,Z618,Z618⟩,⟨(R u29 Z1510 29),(R Z6504 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7312 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3331⟩,⟨⟨(R u84 Z1016 84),Z5954,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6660,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7518,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4783 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1205,Z6164,Z1205,Z1205⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6871,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2856,(R Z7706 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5070 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z6398 u64 64),Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z7106 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z7844,Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),Z5596,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z6546,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7357,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R u84 Z1032 84),Z5990,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1829,(R Z6712 u64 64),Z1829,Z1829⟩,⟨Z2731,(R Z7536 u99 99),Z2731,Z2731⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4820 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),Z6210,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u106 Z2178 106),Z6949,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2892 u104 104),(R Z7745 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u106 Z505 106),Z5223,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1444 84),Z6432,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),(R Z7206 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3237⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5661,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,(R Z6582 u99 99),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7393,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩,⟨⟨(R u93 Z1082 93),Z6022,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6766,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2772,Z7557,Z2772,Z2772⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1140,Z6080,Z1140,Z1140⟩,⟨Z1949,(R Z6831 u104 104),Z1949,Z1949⟩,⟨(R Z2808 u39 39),(R Z7635 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z283,(R (R Z4853 u8 8) u72 72),Z283,Z283⟩,⟨Z1342,Z6278,Z1342,Z1342⟩,⟨Z2222,(R Z7002 u99 99),Z2222,Z2222⟩,⟨(R u106 Z2992 106),(R (R Z7781 u64 64) u99 99),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z564,Z5438,Z564,Z564⟩,⟨(R u93 Z1496 93),Z6478,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7259 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5785,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z6628 u64 64) u104 104),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2602 113),Z7506,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4767 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,Z6128,Z1184,Z1184⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6856 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7681 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4890 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1375,(R Z6372 u104 104),Z1375,Z1375⟩,⟨(R u106 Z2270 106),Z7082,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3047 u124 124),(R Z7810 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5505,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z6516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2468 80),Z7318,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3341⟩,⟨⟨(R u84 Z1020 84),Z5962,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6676,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2666,(R Z7522 u99 99),Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4802 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6180,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),(R Z6877 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,(R (R Z7711 u64 64) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5099 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z6408,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R Z7136 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z755 80),Z5608,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z6554,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z7364 u99 99),Z2522,Z2522⟩,Z3455⟩,⟨⟨(R u84 Z1036 84),(R Z5998 u104 104),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,Z6721,Z1833,Z1833⟩,⟨Z2748,(R Z7540 u104 104),Z2748,Z2748⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4825 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z6224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2183 106),Z6953,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2927 113),Z7749,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z5259,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z6444,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R Z7226 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3258⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5694,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6592 u99 99),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7489,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z1107,Z6034,Z1107,Z1107⟩,⟨(R (R Z1894 u33 33) u39 39),Z6777,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2776,Z7576,Z2776,Z2776⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,Z6088,Z1145,Z1145⟩,⟨Z1968,(R Z6840 u104 104),Z1968,Z1968⟩,⟨(R u103 Z2816 103),(R Z7644 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z293,(R (R Z4858 u8 8) u72 72),Z293,Z293⟩,⟨Z1349,Z6288,Z1349,Z1349⟩,⟨(R Z2236 u99 99),(R Z7009 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3012,(R Z7789 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z573 12),Z5442,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1502 29),Z6486,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z7272,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3317⟩,⟨⟨(R u84 Z969 84),(R (R Z5815 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u106 Z1753 106),Z6636,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2614 113),Z7510,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4772 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z6138 u104 104),Z1193,Z1193⟩,⟨Z2042,(R Z6860 u104 104),Z2042,Z2042⟩,⟨Z2841,Z7695,Z2841,Z2841⟩⟩,⟨⟨Z343,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z343,Z343⟩,⟨Z1383,Z6380,Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z7086 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R Z7817 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5529 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z6528,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u104 104),Z7332,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3357⟩,⟨⟨(R u84 Z1024 84),Z5974,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1821,Z6684,Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z7527,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4809 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1231,Z6188,Z1231,Z1231⟩,⟨(R u106 Z2166 106),Z6903,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2877,(R Z7734 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5135 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1412,(R Z6416 u99 99),Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z7162 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3205⟩,⟨⟨Z776,(R (R Z5622 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1582 93),Z6564,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z7371 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨(R u84 Z1040 84),Z6006,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,Z6728,Z1837,Z1837⟩,⟨Z2754,(R Z7544 u104 104),Z2754,Z2754⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4834 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z6242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2187 106),Z6971,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2939 113),(R (R Z7769 u99 99) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z5283,Z550,Z550⟩,⟨(R u93 Z1484 93),Z6454,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7231,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3263⟩,⟨⟨(R u84 Z920 84),(R (R Z5702 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1642 80),(R (R Z6600 u64 64) u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2558 113),(R Z7493 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3531⟩,⟨⟨Z1117,Z6050,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6799,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,(R Z7587 u64 64),Z2780,Z2780⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32012 ok32012)
