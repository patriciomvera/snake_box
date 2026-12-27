import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s16800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954858784957300782) (lf 57349) (lf 57349)) (node (lf 99517749035156) (lf 891803991590617126) (lf 99517749035156) (lf 99517749035156)) (lf 15638241445) (lf 3408241)) (node (node (lf 9740205152082650513412) (lf 137998239203342) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1630279) (lf 1135037413930401964) (lf 963886879429279828)) (node (node (lf 1220745) (lf 138004279394360) (lf 1220745) (lf 1220745)) (lf 130855441318030) (lf 9372058511608756486326) (lf 138549740404776)) (node (node (lf 11342749833) (lf 6125057697579801018376) (lf 11342749833) (lf 11342749833)) (lf 2056413) (lf 3162407) (lf 16912449648))) (node (node (node (lf 1597579) (lf 963882477960216652) (lf 1597579) (lf 1597579)) (node (lf 135252212596902) (lf 655416) (lf 135252212596902) (lf 135252212596902)) (lf 6912794663) (lf 3441021)) (node (node (lf 112711552835717) (lf 1044920335634071572) (lf 112711552835717) (lf 112711552835717)) (lf 44535120453641) (lf 62129856913489) (lf 92361661333520)) (node (node (lf 1400995) (lf 1130537660042870852) (lf 1400995) (lf 1400995)) (lf 14430150867) (lf 1040507) (lf 112161863598126)) (node (node (lf 59926403915789) (lf 9127460872) (lf 59926403915789) (lf 59926403915789)) (lf 6241820749) (lf 3424567) (lf 94565516541982))) (node (node (node (lf 10000375941) (lf 1130511267736879112) (lf 10000375941) (lf 10000375941)) (node (lf 2056347) (lf 1044943972181082182) (lf 2056347) (lf 2056347)) (lf 62129453998121) (lf 11678277678)) (node (node (lf 44531361882121) (lf 882795697320525860) (lf 44531361882121) (lf 44531361882121)) (lf 110514274869385) (lf 68727329169461) (lf 918844280247222288)) (node (node (lf 8412526037914533249156) (lf 138005219033168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9003002017000365523092) (lf 14093884496544365527102) (lf 112162400469046)) (node (node (lf 11142328850567594852390) (lf 891790796914212878) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12986944728738600517712) (lf 3211591) (lf 7379481348182792060968))) (node (node (node (lf 9597689991) (lf 1130494775330652172) (lf 9597689991) (lf 9597689991)) (lf 1630403) (lf 62129722662957) (lf 17046683715)) (node (node (lf 12147925125) (lf 137999850078246) (lf 12147925125) (lf 12147925125)) (lf 44535388872717) (lf 8523800679) (lf 14227767326)) (node (node (lf 1384489) (lf 16846225512) (lf 1384489) (lf 1384489)) (lf 5973401685) (lf 3293449) (lf 13690994764)) (node (node (lf 1466419) (lf 82469278318614) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 3408225) (lf 900812291967615016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144009971320225838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 1107976775717748774) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3252619)) (node (node (lf 13490004101) (lf 1130531059349127182) (lf 13490004101) (lf 13490004101)) (lf 15503794375) (lf 62129856929839) (lf 11543085072)) (node (node (lf 1269899) (lf 138005084799032) (lf 1269899) (lf 1269899)) (lf 53331750395977) (lf 7986815033) (lf 100067101294636)) (node (node (lf 1044928033423917192) (lf 8560036922513145774088) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2056415) (lf 3457321) (lf 783718697226534942))) (node (node (node (lf 1409359877) (lf 1135024762163822678) (lf 1409359877) (lf 1409359877)) (node (lf 3825655849) (lf 15570108472) (lf 3825655849) (lf 3825655849)) (lf 15638257831) (lf 3383707)) (node (node (lf 112161729912970) (lf 1130537656821645332) (lf 112161729912970) (lf 112161729912970)) (lf 48933703852101) (lf 1657386792527921232) (lf 819747494782369808)) (node (node (lf 29140078338053) (lf 108862053744710) (lf 29140078338053) (lf 29140078338053)) (lf 14430134419) (lf 2056427) (lf 11677859886)) (node (node (lf 11068532865973856010252) (lf 1044912086343680012) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 16980353237) (lf 3391803) (lf 98962489376798))) (node (node (node (lf 13221798021) (lf 137997836812296) (lf 13221798021) (lf 13221798021)) (node (lf 8389107757) (lf 720976) (lf 8389107757) (lf 8389107757)) (lf 128108541542568) (lf 13423370312)) (node (node (lf 1543675923) (lf 1044925283906158628) (lf 1543675923) (lf 1543675923)) (lf 110514207752328) (lf 139104664461525) (lf 112157702848528)) (node (node (lf 30239724199943) (lf 138004279394392) (lf 30239724199943) (lf 30239724199943)) (lf 48934106488855) (lf 140204511707358) (lf 12214730806)) (node (node (lf 11745452175) (lf 9530114062) (lf 11745452175) (lf 11745452175)) (lf 1585320401457315920) (lf 3391821) (lf 783718701655769128))) (node (node (node (lf 10134610055) (lf 1130512367516958732) (lf 10134610055) (lf 10134610055)) (lf 97926681115943860034904130) (lf 68726792233005) (lf 918841537642201128)) (node (node (lf 30238650327059) (lf 1130537658029604902) (lf 30238650327059) (lf 30238650327059)) (lf 100344827939109294114947084) (lf 69826975260727) (lf 16912449566)) (node (node (lf 31338833174537) (lf 16846258284) (lf 31338833174537) (lf 31338833174537)) (lf 6510288981) (lf 3457297) (lf 117661971955796)) (node (node (lf 16308936883) (lf 1044925280483213348) (lf 16308936883) (lf 16308936883)) (lf 8929278100447367282850) (lf 3514795) (lf 918826690477129768)))) (node (node (node (node (lf 1335429) (lf 100063075106870) (lf 1335429) (lf 1335429)) (node (lf 65424633159703) (lf 129753513033766) (lf 65424633159703) (lf 65424633159703)) (lf 7449944167) (lf 3449251)) (node (node (lf 9597722763) (lf 1130485979774369812) (lf 9597722763) (lf 9597722763)) (lf 8486466154191170060422) (lf 16040943791) (lf 13422362640)) (node (node (lf 10551960982613777399822) (lf 1130512371275055172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 62127843418129) (lf 7852466233) (lf 117659287601196)) (node (node (lf 7181033515) (lf 7305793433487435923464) (lf 7181033515) (lf 7181033515)) (lf 1728667) (lf 3522861) (lf 954855485616750622))) (node (node (node (lf 4630618117) (lf 1130480481410842632) (lf 4630618117) (lf 4630618117)) (node (lf 499755) (lf 891820484265033796) (lf 499755) (lf 499755)) (lf 16577781959) (lf 3506559)) (node (node (lf 17043571204103) (lf 747682760361295894) (lf 17043571204103) (lf 17043571204103)) (lf 48933166948361) (lf 16577880243) (lf 92366493253648)) (node (node (lf 125906229469349) (lf 1130534361642156102) (lf 125906229469349) (lf 125906229469349)) (lf 64327403610133) (lf 14020088513050675216444) (lf 112162266251316)) (node (node (lf 11611185293) (lf 675618014800035854) (lf 11611185293) (lf 11611185293)) (lf 8523620447) (lf 3547567) (lf 116555749425182))) (node (node (node (lf 1543577607) (lf 1130534357481406472) (lf 1543577607) (lf 1543577607)) (node (lf 4228243487) (lf 15838576728) (lf 4228243487) (lf 4228243487)) (lf 128108407095464) (lf 786467)) (node (node (lf 7748434236364146507923) (lf 91269867438118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 127556839309448) (lf 1135041812513980628) (lf 1144030862041055248)) (node (node (lf 100616656707719) (lf 138005219033176) (lf 100616656707719) (lf 100616656707719)) (lf 135804116066455) (lf 3219847) (lf 116561655005256)) (node (node (lf 16040452239) (lf 747678905762365460) (lf 16040452239) (lf 16040452239)) (lf 1925349) (lf 3391829) (lf 7379517376979811090472))) (node (node (node (lf 13355901063) (lf 1130533258238197772) (lf 13355901063) (lf 13355901063)) (lf 125907840344261) (lf 130307900154029) (lf 107213658914856)) (node (node (lf 14429642899) (lf 138001863180344) (lf 14429642899) (lf 14429642899)) (lf 990904631520952460) (lf 140204310323415) (lf 98967321215016)) (node (node (lf 57728185999397) (lf 16510050422) (lf 57728185999397) (lf 57728185999397)) (lf 761939) (lf 3277079) (lf 139652204838996)) (node (node (lf 31339638464533) (lf 11006574628) (lf 31339638464533) (lf 31339638464533)) (lf 7852630117) (lf 3309923) (lf 9298113868637915480104)))) (node (node (node (node (lf 1335431) (lf 7896161336625625464904) (lf 1335431) (lf 1335431)) (node (lf 135801968418983) (lf 108857557303352) (lf 135801968418983) (lf 135801968418983)) (lf 7449927751) (lf 3219847)) (node (node (lf 1155085) (lf 85222083723284) (lf 1155085) (lf 1155085)) (lf 57729259987013) (lf 17114718383) (lf 786448)) (node (node (lf 352291) (lf 1044942876092203076) (lf 352291) (lf 352291)) (lf 62128917192721) (lf 1693418338862694456) (lf 139649520484396)) (node (node (lf 11745452171) (lf 107761266884616) (lf 11745452171) (lf 11745452171)) (lf 1810525) (lf 3506479) (lf 1144006672784883742))) (node (node (node (lf 9463472261) (lf 747682759421771784) (lf 9463472261) (lf 9463472261)) (node (lf 1466523) (lf 13153992772) (lf 1466523) (lf 1466523)) (lf 1908841) (lf 1335326)) (node (node (lf 95667109314694) (lf 1130531059885998102) (lf 95667109314694) (lf 95667109314694)) (lf 57729796874249) (lf 68727329415221) (lf 954857684640038928)) (node (node (lf 125906229436549) (lf 138004279394384) (lf 125906229436549) (lf 125906229436549)) (lf 1098999269653364932) (lf 139105000128732) (lf 12080513076)) (node (node (lf 1062944631225090188) (lf 91268994875406) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8523603999) (lf 3260741) (lf 138546787385374))) (node (node (node (lf 4764852231) (lf 698136016963354636) (lf 4764852231) (lf 4764852231)) (lf 581699) (lf 9224444023324234301610) (lf 1335408)) (node (node (lf 10182981059645083369476) (lf 891803996086911014) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1925323) (lf 9298262528114529304756) (lf 12080021534)) (node (node (lf 8486322024707362447522) (lf 1130533264412213352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1108003719927611542) (lf 3482023) (lf 138551887888456)) (node (node (lf 1433773) (lf 7305658333195195957270) (lf 1433773) (lf 1433773)) (lf 1925351) (lf 3359067) (lf 9371765736944066543656))) (node (node (node (lf 40133315338247) (lf 16845471756) (lf 40133315338247) (lf 40133315338247)) (lf 117111747289221) (lf 139104127393965) (lf 963870386754863158)) (node (node (lf 118209782145171) (lf 16844980280) (lf 118209782145171) (lf 118209782145171)) (lf 1062970472097415308) (lf 1144050111280365750) (lf 116559507521576)) (node (node (lf 11342766245) (lf 8559928836122088685576) (lf 11342766245) (lf 11342766245)) (lf 104576584825608356753915930) (lf 3473695) (lf 139652339056726)) (node (node (lf 99517816152213) (lf 1044926379994841126) (lf 99517816152213) (lf 99517816152213)) (lf 6778560549) (lf 3244397) (lf 1144006672785342504))))) (node (node (node (node (node (lf 155653) (lf 963865984212058158) (lf 155653) (lf 155653)) (node (lf 134152566751396) (lf 91265371340838) (lf 134152566751396) (lf 134152566751396)) (lf 16443613413) (lf 3457393)) (node (node (lf 9740205152083120300038) (lf 1130511268139532302) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12027736542807803314182) (lf 1135037413527748780) (lf 963886881576763476)) (node (node (lf 10067542152) (lf 138004547862584) (lf 10067542152) (lf 10067542152)) (lf 130856783528078) (lf 7986913385) (lf 139649252048936)) (node (node (lf 15637749925) (lf 90169080578056) (lf 15637749925) (lf 15637749925)) (lf 1810587) (lf 3211559) (lf 17046683760))) (node (node (node (lf 7158066364012550996100) (lf 9371909876321398472788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135252212596886) (lf 127550328864824) (lf 135252212596886) (lf 135252212596886)) (lf 16040927463) (lf 3473789)) (node (node (lf 94567463469188) (lf 1130531059751780372) (lf 94567463469188) (lf 94567463469188)) (lf 57730333745223) (lf 62129722695761) (lf 116553869934608)) (node (node (lf 1466531) (lf 1130538759554515012) (lf 1466531) (lf 1466531)) (lf 16309199059) (lf 2072827) (lf 116559910174766)) (node (node (lf 11068532865973856059428) (lf 1044909887320686600) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 8389369941) (lf 3473719) (lf 1144008871808172062))) (node (node (node (lf 11074117765) (lf 1130512367248523272) (lf 11074117765) (lf 11074117765)) (node (lf 137450900242586) (lf 1044943972181147718) (lf 137450900242586) (lf 137450900242586)) (lf 7047028777) (lf 12214362166)) (node (node (lf 1225023080250851340) (lf 891802896575283236) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 128106595147913) (lf 139104664576213) (lf 954873077803057168)) (node (node (lf 8412526040113556504708) (lf 1269840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1098999269653250196) (lf 140204310388959) (lf 116560447045686)) (node (node (lf 11142328850567594852366) (lf 78071231807502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12986944728738600517712) (lf 3227975) (lf 7527055300772736909352))) (node (node (node (lf 10134560903) (lf 85221546852364) (lf 10134560903) (lf 10134560903)) (lf 1663171) (lf 68727060930637) (lf 98966985670686)) (node (node (lf 14295408773) (lf 1044926383417786406) (lf 14295408773) (lf 14295408773)) (lf 59928820162573) (lf 8523800663) (lf 14362001438)) (node (node (lf 31338833174565) (lf 1130534364192292972) (lf 31338833174565) (lf 31338833174565)) (lf 53332287348809) (lf 3326217) (lf 13691125836)) (node (node (lf 3691421747) (lf 1044917583902015510) (lf 3691421747) (lf 3691421747)) (lf 1925283) (lf 3440993) (lf 9298059825442386935848)))) (node (node (node (node (lf 1106053) (lf 98963563479092) (lf 1106053) (lf 1106053)) (node (lf 31339772698647) (lf 11140726822) (lf 31339772698647) (lf 31339772698647)) (lf 16443547813) (lf 3375481)) (node (node (lf 13490266249) (lf 1130533258372415502) (lf 13490266249) (lf 13490266249)) (lf 118210990497927) (lf 69826572574767) (lf 11677319184)) (node (node (lf 10551816850382935736334) (lf 138005219033144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 62127843418185) (lf 7986683961) (lf 109962706092076)) (node (node (lf 1400875) (lf 91268592222216) (lf 1400875) (lf 1400875)) (lf 1826971) (lf 3375405) (lf 810740295393411102))) (node (node (node (lf 2483101701) (lf 138546787516512) (lf 2483101701) (lf 2483101701)) (node (lf 3825639465) (lf 15838576696) (lf 3825639465) (lf 3825639465)) (lf 16577847527) (lf 3408255)) (node (node (lf 112161729912964) (lf 1130538756333289492) (lf 112161729912964) (lf 112161729912964)) (lf 57729796874309) (lf 16577896691) (lf 900812289282998288)) (node (node (lf 55528894341157) (lf 138001997561926) (lf 55528894341157) (lf 55528894341157)) (lf 1744981) (lf 2072701) (lf 138550143057966)) (node (node (lf 11611234469) (lf 9395699724) (lf 11611234469) (lf 11611234469)) (lf 16980353229) (lf 3473723) (lf 100062001020958))) (node (node (node (lf 7231862348606289805445) (lf 1044920334828765192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228309039) (lf 1108013059601662032) (lf 4228309039) (lf 4228309039)) (lf 1049465172316979368) (lf 13690830915)) (node (node (lf 10134659219) (lf 11007123492) (lf 10134659219) (lf 10134659219)) (lf 1044945627757707400) (lf 139104664461493) (lf 1144026463994478608)) (node (node (lf 56628540203047) (lf 138004547862616) (lf 56628540203047) (lf 56628540203047)) (lf 65426780905495) (lf 1148555360443678942) (lf 138550679928886)) (node (node (lf 16040452267) (lf 9530179598) (lf 16040452267) (lf 16040452267)) (lf 1585320401323098192) (lf 3457357) (lf 9297942731852075089960))) (node (node (node (lf 11208351879) (lf 85221547048972) (lf 11208351879) (lf 11208351879)) (lf 97926681079912863791333380) (lf 110016382146554406048989228) (lf 963877533915988008)) (node (node (lf 47832447049751) (lf 1130538757541249062) (lf 47832447049751) (lf 47832447049751)) (lf 100344827939109294114897932) (lf 69826975031351) (lf 17046683678)) (node (node (lf 57728185999399) (lf 1130538762373087342) (lf 57728185999399) (lf 57728185999399)) (lf 5973385289) (lf 3522833) (lf 14227865684)) (node (node (lf 12282388627) (lf 11006312484) (lf 12282388627) (lf 12282388627)) (lf 7315726437) (lf 3539297) (lf 9298077839840896450600)))) (node (node (node (node (lf 1597573) (lf 1135007169977778230) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855654) (lf 1044942872669356088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047274567) (lf 3506553)) (node (node (lf 11476787339) (lf 738675560972320788) (lf 11476787339) (lf 11476787339)) (lf 1646665) (lf 17114718439) (lf 13690830864)) (node (node (lf 86441664369572064459407374) (lf 138001863278660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62128917192777) (lf 7047159865) (lf 11543511084)) (node (node (lf 11745468587) (lf 882780299124572168) (lf 11745468587) (lf 11745468587)) (lf 2056395) (lf 3359023) (lf 92365419511838))) (node (node (node (lf 2483200005) (lf 698136016694919176) (lf 2483200005) (lf 2483200005)) (node (lf 417835) (lf 8560181070686570725444) (lf 417835) (lf 417835)) (lf 16577781927) (lf 1335312)) (node (node (lf 25840603766799) (lf 1130494776001740822) (lf 25840603766799) (lf 25840603766799)) (lf 57729259970569) (lf 16309182643) (lf 1144006672784883728)) (node (node (lf 99517413499013) (lf 1130538759688732742) (lf 99517413499013) (lf 99517413499013)) (lf 64327135043605) (lf 14020088513050138345532) (lf 116560312827956)) (node (node (lf 15906218149) (lf 738668407972724750) (lf 15906218149) (lf 15906218149)) (lf 6510338079) (lf 3178821) (lf 1144030862041055262))) (node (node (node (lf 2617319431) (lf 1130537656016338952) (lf 2617319431) (lf 2617319431)) (node (lf 8523341871) (lf 16375513176) (lf 8523341871) (lf 8523341871)) (lf 7449976939) (lf 1335392)) (node (node (lf 1220629) (lf 137999849816102) (lf 1220629) (lf 1220629)) (lf 1679563) (lf 1135041812513980596) (lf 11274616862)) (node (node (lf 100617059360903) (lf 1269848) (lf 100617059360903) (lf 100617059360903)) (lf 1108007568553951430) (lf 3293443) (lf 117661166649416)) (node (node (lf 96218744414351) (lf 747678907372978196) (lf 96218744414351) (lf 96218744414351)) (lf 1990885) (lf 3359063) (lf 7527091329569755938856))) (node (node (node (lf 13356032135) (lf 1130537656284774412) (lf 13356032135) (lf 13356032135)) (lf 112713432342661) (lf 139104127590605) (lf 1135014319756378152)) (node (node (lf 12282159239) (lf 108862053597240) (lf 12282159239) (lf 12282159239)) (lf 1062962225558880396) (lf 140204310323383) (lf 100066832859176)) (node (node (lf 57727112224777) (lf 16846340214) (lf 57727112224777) (lf 57727112224777)) (lf 761931) (lf 3359007) (lf 14362083414)) (node (node (lf 64325255864357) (lf 127554355527716) (lf 64325255864357) (lf 64325255864357)) (lf 7315693637) (lf 3178857) (lf 9371900844932887904296)))) (node (node (node (node (lf 1597575) (lf 954873079682203720) (lf 1597575) (lf 1597575)) (node (lf 135801968418967) (lf 5906235448) (lf 135801968418967) (lf 135801968418967)) (lf 7449927719) (lf 3375485)) (node (node (lf 24740152582155) (lf 137998641856532) (lf 24740152582155) (lf 24740152582155)) (lf 40136939708425) (lf 1144045712696983726) (lf 917520)) (node (node (lf 417827) (lf 1130531062973005892) (lf 417827) (lf 417827)) (lf 12396716465226405969936) (lf 1693418338057388088) (lf 98967723868206)) (node (node (lf 15772016811) (lf 891787498379329544) (lf 15772016811) (lf 15772016811)) (lf 6510321749) (lf 3391797) (lf 819749693805658142))) (node (node (node (lf 10000343173) (lf 1130494775062216712) (lf 10000343173) (lf 10000343173)) (node (lf 2056371) (lf 1044942872669519940) (lf 2056371) (lf 2056371)) (lf 7584161893) (lf 548894)) (node (node (lf 9346855575561) (lf 1130538756467507222) (lf 9346855575561) (lf 9346855575561)) (lf 57730333745161) (lf 8389566549) (lf 918829986595848208)) (node (node (lf 6641602578041397330052) (lf 138004547862608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 990909030104334484) (lf 139105000063196) (lf 138550545711156)) (node (node (lf 1433647) (lf 78070694739982) (lf 1433647) (lf 1433647)) (lf 1827031) (lf 3293509) (lf 139646433230878))) (node (node (node (lf 2617434119) (lf 698139315498287116) (lf 2617434119) (lf 2617434119)) (lf 614467) (lf 1941613) (lf 917571)) (node (node (lf 12147925139) (lf 1130512369261789222) (lf 12147925139) (lf 12147925139)) (lf 1663115) (lf 1135041811574325428) (lf 12214255646)) (node (node (lf 8486285992611741450374) (lf 1130534363923857512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553853078) (lf 3383707) (lf 139651399532616)) (node (node (lf 1433769) (lf 747680006884605974) (lf 1433769) (lf 1433769)) (lf 1990887) (lf 3391835) (lf 7527172394363048755240))) (node (node (node (lf 22541129293829) (lf 747682759824424974) (lf 22541129293829) (lf 22541129293829)) (lf 8412634141899923931268) (lf 1135037413930598604) (lf 963877534855512118)) (node (node (lf 963870385950048390) (lf 10402594872) (lf 963870385950048390) (lf 963870385950048390)) (lf 16040648847) (lf 1144050111280234678) (lf 117659019165736)) (node (node (lf 11342766217) (lf 78074452492296) (lf 11342766217) (lf 11342766217)) (lf 1827037) (lf 3490079) (lf 917600)) (node (node (lf 134702322573477) (lf 11140530214) (lf 134702322573477) (lf 134702322573477)) (lf 15906709733) (lf 3309933) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 155655) (lf 95665028595758) (lf 155655) (lf 155655)) (node (lf 134152566751380) (lf 1044926379995037734) (lf 134152566751380) (lf 134152566751380)) (lf 15906676933) (lf 3482023)) (node (node (lf 9740205152083120300036) (lf 1130512367651176462) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 98531217821732469624815622) (lf 1957999) (lf 245776)) (node (node (lf 253979) (lf 130852286480440) (lf 253979) (lf 253979)) (lf 130856783495310) (lf 7986913337) (lf 95669054717996)) (node (node (lf 128104447385737) (lf 747672308692598792) (lf 128104447385737) (lf 128104447385737)) (lf 1827027) (lf 3260711) (lf 139654889193596))) (node (node (node (lf 1089541) (lf 1144030862041284692) (lf 1089541) (lf 1089541)) (node (lf 31339772813353) (lf 720952) (lf 31339772813353) (lf 31339772813353)) (lf 16577798375) (lf 3506557)) (node (node (lf 112159649513604) (lf 1130533258775068692) (lf 112159649513604) (lf 112159649513604)) (lf 48933166964745) (lf 1657386792662171728) (lf 139646432690192)) (node (node (lf 1351717) (lf 16845930564) (lf 1351717) (lf 1351717)) (lf 14295916691) (lf 2089211) (lf 117659421818926)) (node (node (lf 11068532857727317475340) (lf 9127526408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8389369933) (lf 3522871) (lf 95663954444318))) (node (node (node (lf 13221601413) (lf 85221278613512) (lf 13221601413) (lf 13221601413)) (node (lf 4094074925) (lf 127550328864848) (lf 4094074925) (lf 4094074925)) (lf 108807456308923179341512744) (lf 13422362659)) (node (node (lf 1225023080250851336) (lf 1130512369127571492) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 128106595131529) (lf 139104664576181) (lf 109958679560208)) (node (node (lf 1368103) (lf 2056272) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 140204511772910) (lf 117659958689846)) (node (node (lf 11142328850567594819598) (lf 1044913185855504398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1585320401457348696) (lf 3293511) (lf 7822203205952626606120))) (node (node (node (lf 11208302727) (lf 137998104985612) (lf 11208302727) (lf 11208302727)) (lf 1728707) (lf 68727060930605) (lf 900812295390167080)) (node (node (lf 14295670933) (lf 1130531060959739942) (lf 14295670933) (lf 14295670933)) (lf 59928551661581) (lf 8523800631) (lf 786462)) (node (node (lf 22542605918217) (lf 1130537662727225452) (lf 22542605918217) (lf 22542605918217)) (lf 6510288983) (lf 3375377) (lf 138552156323916)) (node (node (lf 12282405043) (lf 747687703466000420) (lf 12282405043) (lf 12282405043)) (lf 1990851) (lf 3473761) (lf 7822338313941447966760)))) (node (node (node (node (lf 1138821) (lf 1135006070466150452) (lf 1138821) (lf 1138821)) (node (lf 65424767508519) (lf 11140792358) (lf 65424767508519) (lf 65424767508519)) (lf 15369543845) (lf 3408249)) (node (node (lf 900812293645844612) (lf 10403037198) (lf 900812293645844612) (lf 900812293645844612)) (lf 15503909063) (lf 17114718443) (lf 12080021520)) (node (node (lf 10551960965571011592206) (lf 1269816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 62128917192781) (lf 7852597337) (lf 112161729380396)) (node (node (lf 3154485291) (lf 1044909887320424456) (lf 3154485291) (lf 3154485291)) (lf 1728715) (lf 3391789) (lf 900812289282998302))) (node (node (node (lf 4630585349) (lf 1144052852273938528) (lf 4630585349) (lf 4630585349)) (node (lf 516157) (lf 16375513144) (lf 516157) (lf 516157)) (lf 16040911047) (lf 3441023)) (node (node (lf 1171471) (lf 10403086356) (lf 1171471) (lf 1171471)) (lf 44535120437257) (lf 16443662515) (lf 918826688060915728)) (node (node (lf 88255274414891845003001860) (lf 1130531063107223622) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 64327403610181) (lf 14020088513050675347548) (lf 139649654702126)) (node (node (lf 11611234445) (lf 9395896332) (lf 11611234445) (lf 11611234445)) (lf 1826911) (lf 3506491) (lf 963886874261880862))) (node (node (node (lf 1105927) (lf 1130531058946473992) (lf 1105927) (lf 1105927)) (node (lf 4228309023) (lf 15570108496) (lf 4228309023) (lf 4228309023)) (lf 1049465172316979368) (lf 14227767363)) (node (node (lf 12013723795) (lf 16845668388) (lf 12013723795) (lf 12013723795)) (lf 1044945627757707400) (lf 139104664330421) (lf 116555749425168)) (node (node (lf 88859811084653856798556166) (lf 138004682096728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103367511432038939215151174) (lf 3187075) (lf 139650191573046)) (node (node (lf 11745419407) (lf 127552879132686) (lf 11745419407) (lf 11745419407)) (lf 106994141370981130044981282) (lf 3244369) (lf 9371729708147047514152))) (node (node (node (lf 13355835527) (lf 137998105182220) (lf 13355835527) (lf 13355835527)) (lf 97926681115941660810297348) (lf 139104127639757) (lf 92369916264488)) (node (node (lf 10256777044238822162438) (lf 16845684774) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 130305886822541) (lf 140204310421719) (lf 94569274638376)) (node (node (lf 57727112241161) (lf 1130538762775740532) (lf 57727112241161) (lf 57727112241161)) (lf 6510288969) (lf 3277077) (lf 14227996756)) (node (node (lf 8929043885775664726162) (lf 891802892078989348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7047258181) (lf 3162467) (lf 9371864816135868874792)))) (node (node (node (node (lf 1138823) (lf 1144014369366736950) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 13153894456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 3539321)) (node (node (lf 13624270987) (lf 747682760227078164) (lf 13624270987) (lf 13624270987)) (lf 44535120453701) (lf 140203773452463) (lf 14227767312)) (node (node (lf 303139) (lf 107762542116932) (lf 303139) (lf 303139)) (lf 53331750363153) (lf 1693418338862825560) (lf 11543642156)) (node (node (lf 11611234443) (lf 882780299661443080) (lf 11611234443) (lf 11611234443)) (lf 1663131) (lf 3408175) (lf 92366493253662))) (node (node (node (lf 4630683653) (lf 1130481580922486792) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558540946620442) (lf 107758045757508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15503777959) (lf 548880)) (node (node (lf 11745222795) (lf 85222217941014) (lf 11745222795) (lf 11745222795)) (lf 57730333810761) (lf 9224480056519836713138) (lf 900814488306286608)) (node (node (lf 125906229502117) (lf 16845946950) (lf 125906229502117) (lf 125906229502117)) (lf 102762974726248130400632852) (lf 114852565098911132447113276) (lf 117659824472116)) (node (node (lf 15906218125) (lf 8560027918612425900046) (lf 15906218125) (lf 15906218125)) (lf 8523604055) (lf 3195205) (lf 117654187327518))) (node (node (node (lf 4764803079) (lf 1130538755527983112) (lf 4764803079) (lf 4764803079)) (node (lf 8523341855) (lf 135255768875116) (lf 8523341855) (lf 8523341855)) (lf 16040960235) (lf 786499)) (node (node (lf 46732801122323) (lf 882796796832153638) (lf 46732801122323) (lf 46732801122323)) (lf 15772262603) (lf 1135041812513849524) (lf 11543085086)) (node (node (lf 127005875364007) (lf 1007704) (lf 127005875364007) (lf 127005875364007)) (lf 999917328870719638) (lf 3449251) (lf 13422559304)) (node (node (lf 131403384938639) (lf 1044916484390191124) (lf 131403384938639) (lf 131403384938639)) (lf 1876163) (lf 3424599) (lf 819747497601056808))) (node (node (node (lf 7305658333200028598407) (lf 1130538755796418572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 117111478853765) (lf 139104127590573) (lf 810743601377476654)) (node (node (lf 14429642887) (lf 138001997414456) (lf 14429642887) (lf 14429642887)) (lf 1062970472097464460) (lf 140204310192311) (lf 109962437656616)) (node (node (lf 57728185999369) (lf 6051171642093026263048) (lf 57728185999369) (lf 57728185999369)) (lf 778315) (lf 3408159) (lf 14362214486)) (node (node (lf 64325255864341) (lf 129753378816036) (lf 64325255864341) (lf 64325255864341)) (lf 7852564549) (lf 3211625) (lf 92366493712424)))) (node (node (node (node (lf 1204363) (lf 954875278705459276) (lf 1204363) (lf 1204363)) (node (lf 135801968320663) (lf 127550328799288) (lf 135801968320663) (lf 135801968320663)) (lf 7986798663) (lf 3391869)) (node (node (lf 24740152582149) (lf 137998642053140) (lf 24740152582149) (lf 24740152582149)) (lf 48933703852103) (lf 62129856946281) (lf 16912449552)) (node (node (lf 1351843) (lf 1130533261996294212) (lf 1351843) (lf 1351843)) (lf 5839167571) (lf 1693417238545760312) (lf 100067235512366)) (node (node (lf 15771984011) (lf 891787498916200456) (lf 15771984011) (lf 15771984011)) (lf 6510321741) (lf 3424565) (lf 900814488306286622))) (node (node (node (lf 11074084997) (lf 85221278416904) (lf 11074084997) (lf 11074084997)) (node (lf 1400987) (lf 127556503011396) (lf 1400987) (lf 1400987)) (lf 7584161865) (lf 11275624488)) (node (node (lf 44531361898509) (lf 747687708499165220) (lf 44531361898509) (lf 44531361898509)) (lf 99135754527527676485877768) (lf 8389566517) (lf 954862082686615568)) (node (node (lf 8412526040113757855906) (lf 138004682096720) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1098999269653364884) (lf 1139548161054703836) (lf 139650057355316)) (node (node (lf 61026049777679) (lf 1044913185855307790) (lf 61026049777679) (lf 61026049777679)) (lf 17114587351) (lf 3342661) (lf 7379472340983537303592))) (node (node (node (lf 4764917767) (lf 1130484879725854732) (lf 4764917767) (lf 4764917767)) (lf 680003) (lf 68727060930667) (lf 16912769148)) (node (node (lf 14295408787) (lf 137999850012710) (lf 14295408787) (lf 14295408787)) (lf 1679437) (lf 2023543) (lf 13422362654)) (node (node (lf 8486322021408760414342) (lf 1130537662458789992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076798001593970114710) (lf 3178761) (lf 116561923440716)) (node (node (lf 1417385) (lf 82468741251094) (lf 1417385) (lf 1417385)) (lf 1892547) (lf 3318163) (lf 7822320299542938452008))) (node (node (node (lf 40134926016521) (lf 1130494775464869902) (lf 40134926016521) (lf 40134926016521)) (lf 8412670170696942895236) (lf 1135037413930598572) (lf 918844288233209928)) (node (node (lf 1237141) (lf 16845045816) (lf 1237141) (lf 1237141)) (lf 130856783528134) (lf 1112522164304265398) (lf 11275075624)) (node (node (lf 15637749927) (lf 6124994647185017716744) (lf 15637749927) (lf 15637749927)) (lf 1810643) (lf 3178789) (lf 16912449632)) (node (node (lf 134702322573461) (lf 882796791798988838) (lf 134702322573461) (lf 134702322573461)) (lf 16443580645) (lf 3285391) (lf 810743596881182766))))) (node (node (node (node (node (lf 548871) (lf 1135002771931267118) (lf 548871) (lf 548871)) (node (lf 134152566636692) (lf 1098969576328790054) (lf 134152566636692) (lf 134152566636692)) (lf 15906676901) (lf 3539313)) (node (node (lf 13490004103) (lf 85221681266702) (lf 13490004103) (lf 13490004103)) (lf 14430052551) (lf 69826572574827) (lf 11274616848)) (node (node (lf 1269907) (lf 138004682096696) (lf 1269907) (lf 1269907)) (lf 1071978770662473870) (lf 7986815065) (lf 98967589650476)) (node (node (lf 15637749897) (lf 7305658325498614562824) (lf 15637749897) (lf 15637749897)) (lf 1827019) (lf 3309863) (lf 774711497837576222))) (node (node (node (lf 872488965) (lf 117655261151318) (lf 872488965) (lf 872488965)) (node (lf 3825655861) (lf 1071984262045827128) (lf 3825655861) (lf 3825655861)) (lf 15638257863) (lf 3359103)) (node (node (lf 918828891447050372) (lf 1130534358286712852) (lf 918828891447050372) (lf 918828891447050372)) (lf 57729259986953) (lf 1657386792662138960) (lf 783718697226534928)) (node (node (lf 29140078370853) (lf 138001997496390) (lf 29140078370853) (lf 29140078370853)) (lf 16309215443) (lf 2056435) (lf 11677728814)) (node (node (lf 11068532865973856059404) (lf 127552476479496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14832804045) (lf 3359035) (lf 819754091852234782))) (node (node (node (lf 11074183301) (lf 137997836746760) (lf 11074183301) (lf 11074183301)) (node (lf 8389107765) (lf 135247849783376) (lf 8389107765) (lf 8389107765)) (lf 128108541542600) (lf 13422362691)) (node (node (lf 1225023080250834952) (lf 90170356072484) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 127556839325892) (lf 134706483601589) (lf 1135017065582231568)) (node (node (lf 30239724216359) (lf 127553751547992) (lf 30239724216359) (lf 30239724216359)) (lf 65426915254343) (lf 140204511772894) (lf 12214599734)) (node (node (lf 11745452199) (lf 1107963581578215438) (lf 11745452199) (lf 11745452199)) (lf 1585320401457348688) (lf 3457353) (lf 783718700582027304))) (node (node (node (lf 13355786375) (lf 1130511268005314572) (lf 13355786375) (lf 13355786375)) (lf 46734143692805) (lf 62129722466349) (lf 918826688060915747)) (node (node (lf 1237015) (lf 1130533259983028262) (lf 1237015) (lf 1237015)) (lf 100344827885064449117683724) (lf 7986667575) (lf 917534)) (node (node (lf 57727112241189) (lf 15838961772) (lf 57727112241189) (lf 57727112241189)) (lf 53332287332425) (lf 3408145) (lf 139651667968076)) (node (node (lf 12148170899) (lf 91270471270436) (lf 12148170899) (lf 12148170899)) (lf 1990819) (lf 3490145) (lf 7896125290236420390952)))) (node (node (node (node (lf 1204357) (lf 1144013269855109172) (lf 1204357) (lf 1204357)) (node (lf 30239992635415) (lf 127554489745446) (lf 30239992635415) (lf 30239992635415)) (lf 1892455) (lf 3424633)) (node (node (lf 1006739467) (lf 16845488142) (lf 1006739467) (lf 1006739467)) (lf 14430036103) (lf 140203773485231) (lf 12214255632)) (node (node (lf 10551960982613777399830) (lf 2056248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750395921) (lf 7852597305) (lf 116559775957036)) (node (node (lf 3020251147) (lf 9127264264) (lf 3020251147) (lf 3020251147)) (lf 2056403) (lf 3457325) (lf 918826688060915742))) (node (node (node (lf 1409392645) (lf 698134917183275016) (lf 1409392645) (lf 1409392645)) (node (lf 499763) (lf 891820483728162884) (lf 499763) (lf 499763)) (lf 16040911015) (lf 3473791)) (node (node (lf 17043571204107) (lf 738675561106538518) (lf 17043571204107) (lf 17043571204107)) (lf 57730333745221) (lf 16577880275) (lf 954855485616750608)) (node (node (lf 99517413531813) (lf 1130533262130511942) (lf 99517413531813) (lf 99517413531813)) (lf 48933972254741) (lf 14020088513050675347516) (lf 109963242962996)) (node (node (lf 15906218155) (lf 129751768203276) (lf 15906218155) (lf 15906218155)) (lf 6510338135) (lf 3350935) (lf 116554675683358))) (node (node (node (lf 1006706695) (lf 1130533257969762312) (lf 1006706695) (lf 1006706695)) (node (lf 8523341879) (lf 15570108504) (lf 8523341879) (lf 8523341879)) (lf 128108541313192) (lf 14362001475)) (node (node (lf 14161436819) (lf 91263223513115) (lf 14161436819) (lf 14161436819)) (lf 127556839325832) (lf 134705544077493) (lf 1135023662652096528)) (node (node (lf 88859811120682653817520134) (lf 138005084799064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 103367511432038939215151126) (lf 3195139) (lf 112163608428616)) (node (node (lf 16040452263) (lf 738671706507608084) (lf 16040452263) (lf 16040452263)) (lf 1892581) (lf 3375445) (lf 7379508369780556333096))) (node (node (node (lf 11208417415) (lf 1130531059214909452) (lf 11208417415) (lf 11208417415)) (lf 117111747322053) (lf 139104127639725) (lf 107213658783784)) (node (node (lf 12282159251) (lf 107762541953080) (lf 12282159251) (lf 12282159251)) (lf 1062970472097464516) (lf 140204310421687) (lf 95668786282536)) (node (node (lf 31338833158153) (lf 16846323828) (lf 31338833158153) (lf 31338833158153)) (lf 778333) (lf 3211543) (lf 138552693194836)) (node (node (lf 1482805) (lf 11006509092) (lf 1482805) (lf 1482805)) (lf 7047258149) (lf 3195235) (lf 954855487496159272)))) (node (node (node (node (lf 1204359) (lf 918844282663174216) (lf 1204359) (lf 1204359)) (node (lf 100617327796375) (lf 108857020432440) (lf 100617327796375) (lf 100617327796375)) (lf 7986864231) (lf 3187075)) (node (node (lf 7453250302387237781643) (lf 1130494775867523092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 48933166964805) (lf 16040911023) (lf 14362001424)) (node (node (lf 319523) (lf 138001863344196) (lf 319523) (lf 319523)) (lf 62127843385361) (lf 1693418338862825528) (lf 138550008840236)) (node (node (lf 15772000427) (lf 8560172030501967134728) (lf 15772000427) (lf 15772000427)) (lf 9224371956932425629850) (lf 3457327) (lf 1134999473395925022))) (node (node (node (lf 78582687194285503361908741) (lf 738675560167014408) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1466539) (lf 1044942872669454404) (lf 1466539) (lf 1466539)) (lf 9076870068535266164902) (lf 1597456)) (node (node (lf 11745222791) (lf 137998776074262) (lf 11745222791) (lf 11745222791)) (lf 48933703852041) (lf 2007157) (lf 918828887084204048)) (node (node (lf 125905692565637) (lf 16845045840) (lf 125905692565637) (lf 125905692565637)) (lf 134704470204565) (lf 139105000128748) (lf 12080382004)) (node (node (lf 130303739076749) (lf 747675607227482126) (lf 130303739076749) (lf 130303739076749)) (lf 6376054815) (lf 3227973) (lf 7516979230))) (node (node (node (lf 1543626759) (lf 16845438984) (lf 1543626759) (lf 1543626759)) (node (lf 565315) (lf 135255903092846) (lf 565315) (lf 565315)) (lf 15906726091) (lf 1597536)) (node (node (lf 46732801122309) (lf 1130511269750145062) (lf 46732801122309) (lf 46732801122309)) (lf 13758980235) (lf 1103514964915290292) (lf 11677319198)) (node (node (lf 6715398561535624495238) (lf 2056280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1108007568553951382) (lf 3457285) (lf 13422690376)) (node (node (lf 1071952929991475342) (lf 891794095985967124) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1876131) (lf 3490135) (lf 819747498674798632))) (node (node (node (lf 1122313) (lf 10403020812) (lf 1122313) (lf 1122313)) (lf 125907571875973) (lf 130307497500845) (lf 954870335466537012)) (node (node (lf 14429905047) (lf 10402529336) (lf 14429905047) (lf 14429905047)) (lf 8707854107422429315212) (lf 1144050111280365782) (lf 112161460944936)) (node (node (lf 10920940896786378424328) (lf 639585917635510280) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1007711) (lf 3440927) (lf 138552827412566)) (node (node (lf 93091568025198314593337380) (lf 91264834273318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7852564517) (lf 3309929) (lf 1134999473396383784)))) (node (node (node (node (lf 1335435) (lf 963882476886474828) (lf 1335435) (lf 1335435)) (node (lf 100617260679318) (lf 135247849717816) (lf 100617260679318) (lf 100617260679318)) (lf 7986798631) (lf 3416479)) (node (node (lf 42334217707533) (lf 137998642118676) (lf 42334217707533) (lf 42334217707533)) (lf 57729796874311) (lf 62129856946257) (lf 17046683664)) (node (node (lf 1368227) (lf 1130534361507938372) (lf 1368227) (lf 1368227)) (lf 5704933395) (lf 1024123) (lf 109962840309806)) (node (node (lf 1417261) (lf 74772696924168) (lf 1417261) (lf 1417261)) (lf 8389402717) (lf 3359031) (lf 918828887084204062))) (node (node (node (lf 13221568645) (lf 137997836550152) (lf 13221568645) (lf 13221568645)) (node (lf 2056363) (lf 108857557385286) (lf 2056363) (lf 2056363)) (lf 7584161833) (lf 11544059948)) (node (node (lf 44531361898505) (lf 90170355810340) (lf 44531361898505) (lf 44531361898505)) (lf 128106595147973) (lf 7852433461) (lf 1135006070465789968)) (node (node (lf 8412490009117514285188) (lf 138005084799056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1098995421161226388) (lf 14093884496544902398014) (lf 109963377180726)) (node (node (lf 11142112669538808283150) (lf 9529917454) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 2089183) (lf 3162439) (lf 6641611585233067819048))) (node (node (node (lf 4765048839) (lf 738675560435449868) (lf 4765048839) (lf 4765048839)) (lf 1614019) (lf 62129722662989) (lf 16912449603)) (node (node (lf 117110136283283) (lf 91269867700262) (lf 117110136283283) (lf 117110136283283)) (lf 59928820162629) (lf 8523800691) (lf 13690830878)) (node (node (lf 8486322024707295297670) (lf 1130538761970434152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348821) (lf 3211529) (lf 117661435084876)) (node (node (lf 11678351528) (lf 891795195497594902) (lf 11678351528) (lf 11678351528)) (lf 1892515) (lf 3375457) (lf 7896107275837910876200))) (node (node (node (lf 79791760605864921497911300) (lf 85221681070094) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 112163273179212)) (node (node (lf 1237129) (lf 127553751547960) (lf 1237129) (lf 1237129)) (lf 122059348295822) (lf 1144050110474928310) (lf 11275206696)) (node (node (lf 128104447402121) (lf 7305586267904576503816) (lf 128104447402121) (lf 128104447402121)) (lf 1810635) (lf 3309861) (lf 17046683744)) (node (node (lf 134702322458773) (lf 891803991053746214) (lf 134702322458773) (lf 134702322458773)) (lf 15638241477) (lf 3375473) (lf 819750796135940142))))))
set_option maxRecDepth 524288 in
private def p16800 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x262a98008955b017c55649ff80be27fa29dc5230a7500ce0b88032800f01ac00340d1820e034225ac5270969151e29285468a9314942a4415b823e056a0acc11f02b1050e08e8142828304740a0413d823a04f209fc11d027d055e08f815684ff097c13f44598a52116229cc5230a7114de29185368523098414841ed824607b209dc11d027514f6291853c951b01bc5464abb877e2aea1c3c431070d171603585c494fb01cc53e4a8b84be2a2a568c23704412b3e190835283fb07f41214acd82f60232550c2af154101162028044829f05ac0a74acb86fa0d4a564c2d305e927864f08444958f10ac22a83e8951b047c10e8a8c93b7276c22245c1857e1702562c38d06b92af62f085d18c3e1742550c25707da2a8255bc259157909b612b826c829f045c20a814e883b045c55b81bd08392b0e2098282958300a40404abf816a008a55ec34905092a962098aa4957712642a549e393c602021c3c26100e20d4414841d38762074a182c18708950c0618083870609169e31485a704690366064832f006a0362502c4ab09ed136e1058aac8687047c26d433f867e0df41a1408380be020a13ec25f04f918661fe8425089116d61c6838706a509ee2da861900be28120a7c20b029d011612f804504f50d1e214844881070d1c176808295730b4c1814083822e020a553c45308d517160e6807886970f741ef802284230964108834b155a0bb655385c484f70bb413d461787760e5a2dfc9ff0c2e16fa55bc41905052ad610c82428bdf18642f783cc82bb047c0ae4a058b8227fa042c11700a6020e20f8a048003020c00080849567095c016826c9563066c12149e393c616d21fac02d07e92abe0be8448955b045c210814e883b1714553814c868f096420e834705092aae0e780788c2f185c2ae8080955306b41214aa78bba161a1f0c3e109352a9614189db93a617ca1fac25707ea0cb4136435b84c20b044ed435986b20e141ad4aa3895610241f44aa1865e09b2001c05101da000c0404a9f805a02022fec2110bf90d2e20e834b050915862ee8560806704540194a9d89a207a424145fd822e105402d814e8ae317f42b84a9b820a14841d882550a7e29640874a7587760a1c1a944db80e629d226ac2d305fd120e26d83d309a9120624183d109012a6628f83a5013e0bac23481a70c46163e302858e812b0c1417e8095017116462d88590952f02440514a958956134a549c3e700452a461e78a5d87a2126a525c1c30a422972523c09f0ec1287e04880b8814f02440534a1d94c6090c25881ec89ff12ac26b44fb89f60f6c27f45a18c22168250dc4f909ee08741aa4a1781220292504c1090149281e09081950045277602a89dc940b08340a74a0380320fa24ffc4210507096414149fd84b2017c14249f783ca090a4f2c11f085e0fa2367c5810ab91afe03080928d7b1b3c35f84bb0d791b3e25e84bf0d9d278e30c855e93c316042f949dd84b20a0c03f86278b7e185c2ae45cf8c4e18a42e749db807e09f2257c3e90a4e12bc1cb460f884611222aac5550c1d14b61cf852c84d7095c13549d38c2e16fa4e3c383072a0bc23e8c20d0fa114be28f852e8a5b147c29643ef8a3e091c297419384ae0fb4155826a806707c41f780330259024e0c98093017102ae2668538815302a400680aa938b0c3c06149c1874e09bc17849bb8a4a0ef427a854686e7132426183e885d70924234853285cf0b9c1b982ea93630d3c2ea85768a770eac29d45518a520efc24685488a9f148c29c853b0956100c1f443f98abe0afe00485510a9d074e1e38541009b0f2c2ef4005800a03040288053009e01344ed89b100f2278c4ee851313c10016060805300aa013c00289c113fe07340268a1700f3047c214817d02b5001e04981d3017100164dd8261018201e4029804d000e001400080fd13a627dc501850b0a2614445048a05140e0d4421883fd0522112415f818313fa279419783f89387079411049bb938a0874060804f143626ec4e3850b1385286e21a811f009a07340ad817d148e286c50e8507143d291e5238a450a16292a523c5130a12291a4e2c435023e0304027804d14fa27140ae454b8a4a152a50bca41142e144c51f49c5839a270c4e289ba95171034024827a8b7717742dd49c582fa144c4e240978212025a53dc1c704850fe61fc81f114f609b24d8c9b1039a276a2b9ca8b0ae52a3e0ed86ec8ab715cc2ad85df078d057e292815f085e10cc2a54a8d88660572545c6290bbd2a2606e80e300452a1e1f084d2950b0e9c19d4a8383b61b5a540ca71078d29fe29283bf0932152253ec11f086a057a53dc0d90b7215b62fe856c8bf318242fc4a798a4614ea53bc6190b6929d621a815c94e717e430485b68ba718a42e9458d8c3e1632538c61d0bc1175e2f485d68bab15542ea45458a4a1512537c5b50c3217d2536c4bd048e14c2535c45508f929a630184a488a30f3c27c444f889e0f3c2284a67885613e2301c6270c5217fa2acc5590c0529961e5861a94c70484091824294c315642b480c28b37187c2cd426384c609941cb4a5f86c20c7419a45ed83c608522bec57d0b03185c2c0454d8a9a17b41e64a5d8a8218bc2cbc6050b2d164e3148592867b0c8419e461d8c3e187252dc6290ae52966318857b8bd215ea1e5c6290c4d0f261e5836f0791) (q (ReplayFast.packedGroup 6 0x59c4684677807a00fc0b086770e6622d444c88fb0016286c4828411007e23bc0128aa1055e16cc4e98ab715be23ca399c03d02e2144c46346778472080445088ff119207c448c88a107060e4419d8947065e1cca132c161020e0e0c11c83910212099445088ff169a0804464816303e2238c08f8065167a008c48c833b128e0cbc33b4893858e0232132c161020e04245a6826502e2059c468811f00ca2cf45a0802284cb0e54083838b07060e4408488af112622fc0b588bd023e019459e8023067623041308265118e0cbc59f88c295bf286c1ca838b15be07341814b4d807a2c7a5a5c3fb08fd2d0e083810916852c7e0d98b1e95570e541c585c515560c1a5a4c10900d6073405c486b839a01ac2f4886a968f0ee4088488787d605b4222486b872a0e2c17e884580e62b7a419c833105f20bc05d80bd108920be41780bf10d520ce41988590182221a20cc2a10831112e1fd844a968b0d243134b4387aa0f5c0114b4184c20e2c1c18391020203fc19d889906aa22d447788f311f60cbc59fc3490d052cf6083810904be00fc0114af787722bda543ca8708f9050e02381428003009c000428580aa0a12549c45513c90f96083810907ca2a4a59dc05502de02021a5c10702120d2a59cc2e5056609aa54ec3b3153902ae1d480aa84cb09941308354966f0c8419d414383fe050a594c4c509960fa258cc3b113b201341e243db87b60f3c26b49d9849e27622f5c3c9018615ae2b585ea958b01f40634a9d822206a62b983c4834b06a411881a495370f2c52d8255164e044424280ad060d28f61dd8ac5060d28e619083bb050e29d41aa84dd01ce2a6a4ccc2ad0556269a311ca3913320ae451e4621953a08020a1c40b0285167627a8b288b1f12f412484650a5e1884311859d0b1e2c6259ac12503452cce219815896630e7c2d845d9831a1762068c32901a12cbe093822b087e27a2596c06b02ad17761c385dd04412cae2458b26965303dc1114b2784aa0ee42a04b25877a152204bc2db012d2c8e124875896430c345344b1f880e04fa1f0c3db07c12c762d3858b034516662cc81c296370efc2a4413d880e04f22ccc57b0b312c6609381a3046607da58bc4dd0a352c561cd836907812c4e09e840b080e14f24ecc3b113b10e961b4833485d70e94175434f863a0d841a74b1181ce0d3a0a9c153043d2c2600483cc95d70ed45844a27887e08240a3822913f22c3c5134601848e130429842e994d212941ba82e90c01173e18e836109c60cd42e7853e8b43122c2a0457783ca081210ac3b915d5044e12683b701d6139c08982150b4215da587c42f02b118b6272853f0c5a145a586c3cb0a812c2e19280d09613138c29f4b07887e12a2582c12f04052c0e190835496030a341f44aff828e084a57ec48b14d1168e0e285970b452bee31285af078129a6534854085d316b4174455783c6051c2ab859703812be61b283c895ef095429f8a5902212bd61d184bb0a612bce1ba82e895e311a43c04aef94ca14c2316c5550c592bb6275853e95d7093c4ecc4e50a7d175e2eb8630938b102c09e49878c461724174497f81ce1374111497d813e02cc08889c50ad215e202ec9d912fe017c02e897c92ff27644c3805b12fd2766028805300aa2762313c053054a1084040862705092ba62008ae7807a04fa572c9f709ad0006000808095c7165c2ab41d580d60752570c5a70b16069a4eec043027d09f6206827c8bcf002c0a043f7895a07b2002c047081607fc0a04001800a000213ec04904f906f60de85e685071044141411583e60fdc08a44198832009c06089dc8d9f039410242d585aa116220dc41b00a602fc0de807f0d9e053256fc43502b52b76205814095b70794111433d81ca0cf256cc0f101a1185e200813e8b830c8430b40c9881a04fa047c1b1027d00be064808f005e09642e08ab695730eec55c4ad780ce0b0c04645e7882a05b40a642f980a605b456042f385e60dfc17c41d583aa179a314c6290c092ade02e8ab695ab177c1e245a9878a16a42f04ad383ca0802566c19b07d12abe1c2838d06052a8e21189db87f611220c9c2df0325128616982ee829f016c0a74283850612844ed4a9987d6128c222460580621812536c17f00ca0232502c4251409286e0bd80650bd127fe0328acc918b101456442d785ae025a461c8c3118a0e5a3d3c22904561e9a314ca6f0c21187e30883ed006a17d453b826c8c230fb4222460993fe0bb61768aac8c0b0b840c945f1870a0e3417f45e9839e179e217815a8bbb10d414845db8866286a20ec419083917661248a9882bf047c0af45cd88460c122e5c3fb155d14d612f8aa28423017c10844db80be136a175c51f05d502ae29180aa821704140854111820a0442096c51f0a69045608a812c84d3095c1344113820a044a087c105021d0436082810c850b0964142414d822e053229fc5210a7d16c628f8a6c8a63147c29845338a3e14ca2a0c5210a8116962d885a48ad716c42b545af8bd2179a2b1c5af0ac500262ee8008806f181401b45c98c0a172a2e3c6050b8d162630285888ad318142b4459d8c2216722d4c61f0b51154e30f85528b5b187c2e443798c520de22cfc6290b3d16ae30485cc879b17c41e643798bb20de22d4c5db06f108d62d682348aaf16ac11a45538b5208d201bc557006d) (ReplayFast.packedGroup 6 0x29b24f0c42515d213e24bdc289060125e63bd877f12ef1c9c3e386e492eb0b4c225487d8932075a43dc2550772212e4f08b2680f3076403c482f83ca087a3eac37b06fe0c1a3d2c2d3060d112e14383bb05f9099655f898a80f3077422587a503ca1bf403c82230866056c035806504c91ed64ba897702e225e2132c1e504ca11241a5c13507fa080a132c1e504ca1ed43ea82430f6e06ac21f89a7145205bc4f9426584ca06c441787d480f3077422587a50dfa0794037807902b603fc1a54811921e25840b888cc869703f4100813303560d2c12187b5921e25840ba88568f5710cc035815a8f4b0774225884502b22c3c59988d902ae2cb4214806f10221514275c4eb147a1e92275c7d50f561edc05987bb147a122c3da84eb14ad20462a287928fab25ec4e68175137d112e0ee88110faa079410f822101e603bc07b80ff01fa081410084ab026a04cc0d5884b0a4a20542258242909713dc1ee834b14c2281448748118faa1d1c4088726902b112430784250a8920460a3822913f5202621284f890070184046800d01711ffe3d587fe8ff3121458d47f590fa21ec12147d583ba1bf23d2c7ff100620243d283b704aa212c07589e08f5720443d588150f8f094452c47938f8e1fd43ea87930ff2092c52c4a0595e6090c0d58203105228140b58169134d2bce42b816911d92bb61298aea95d30f4c22441f983f2090a450c4ab114120a64fd898b02de279a2d1c4850a9115e621583e109f107160598597091607142bc411381660934114811310520ef42a3854909ba12142d18afe94c3090c53080e1140d024e034809295bf2c3c5998544959b01940ae4a598916165c52c8b26942b0cb450a45f18be20d52563cb3314fa055c0378358957f260c0b389a68fef1fdc40945998916166240fc311103d159e0cd88f687430c441d085669557119c583445985b2123422c4aa188620c1a1bbc2870591083e52d80b3041e0ddc0884a8189ba2c42131c2630a9d122626688c08323064424481c28fef1fdc0a3880694e70a1c180428b81ea0a2c1ac4a6d90fe278652c810e92ff21fc4bf810e85ef0df41c682f6824b049410348df8a52065c121420f820a296c2c9820f0b4d165e1dc88de834711940c681a2838b165c0e2480593c21c9a3dbc7b71009298612182010266281a501ca610af1278637288c90ee5276e39380b30dc9271e1b781110dc926c61288110816f02dc55f48c981660944464497d80de056a4b3c4d10409251e539846a9233081c064833e8f6f02cc3db44b5877e151a11ec237047a23ca0f4c1e9096924160f488fb84060814023813e91ef0b6422c420f837e083c08548d189e62342479ca63159a090a109c1e1046e084c0a281d691df010c30b48e383d2090a46fc0b3022123660328156846708cc0e048d5892a0fa2468c4ef07d123161d388c486470c8c19c48c9876e0442463c48f05a9023e021808e918b09bc25048c381d60edc08748c184de0cfa45fc3bb060522f6128897c916b094c57e462d849e18b2458c0490145074e29081d284db0a64136405f853e017a443c415110d22be1528b3a874b0e6c1d24629855618a22d0c2530b4120f6169883c8b1f08ac2c742f985760be20dec053037921fe1dc887e9097093c42541b782fa06da300c3a30c010fd615883f48b9710a42e540c9809203220c2c18515d122862a48ac70a8d226612a8a5b07960ee443f810f09ba039c1ab4895873a0c341e3487f84aa14fa435c0e5099a0812425c3b515d920f646282f0907326c40874837878a013429f48198622030a399c4010371159e06185650ace296c2d68af302210a0e141830288f311e429d42858ab60442141ca1f00da0bf2136c02d07da104c040855f0aba29dc4e9826d06c20a120a6c3a705a6170202fc05f0505045e4f0814c8083259c02081168d070b8437b468180c20bfa20ec05f083919ee00d8a028cef2a04299405b8086016a161c967058619dc33d802f805e19e233dc16107f606cc58f85cd0086276c1ec89c708fd19de0b08395071621ac55183028b9b012458f42c392ce00bc2e682658586099433b42c3907a0b0c42545cd805e058458f844b02c2002c2f485cc8897112c425883902d620f233cc679106e20e40b1883c822f042408b45cd87160e5443583028897112c2e646798cf205bc0b488bc8cf323440b288be8cef23fc0b988be84cb05d413245cd91fe05b4468444b82ea05a447142c382e205d441b4265909605bc46441b78852112a08bc1b50145016e20381b7027d00be07f810104ca19dc0b0802f0b9a0b14161805b00ca2aaa02dc38b07220d540b08239043e045c02d820b02c619ec3408349010e19e2340c39507160e0c1c88b4d118519ee5a688c68cf3041c08486790cf6008a02dc39107060cec0838109112a237c46c805b11a917360b0867707f60e541c5808d00c2019c2e68306822f05844588163169a22ba017c11714da00bc468411791f6226445a810707160e0c1c88109058a0b0c19d88ef06aa23cc02dc32f06921a0c3408087004500be45a805b022e23ec44c838b07220234030806710fe0d54479834908421ccc02288f710c60a74017473391f622641c18391067623bc1978297103119de0b08089089d0996132803d0cee1ccc47f88c902c6238a399c73302e205ac45e4733917e))) (q (ReplayFast.packedGroup 6 0xd8428c41e388de11d446841c3877e0fa446884930a9506fe259832903d9068e00e800f014903a607486fc8323022c16440e983ba03a201cc039014903a607481db0df9052622d8a7881d31c4c07486570dca194c39389db0ef606340a4877f03860efc2b285490a8e162c249848d0ec20eac2a7414984a2068a096c42707d1042e1d484d681d31df437e81db0e261dec23280790e6e091c37281050caa194428f872713b6063412883170e8e078c10782350aa62c74570861b0af6165409581290136271c0858191037e04b40748148862f094412381050a3e12f41f7861b0b4e07842cb414989720522112c403150d01b6036877c838b071c568406d80da0764089877b0b1e1c4a036c77d00da01e408987270ca6195c3bd86e50f8e1dfc0aa84bd087e28b451483fd14c105662c7877a82af05bc4da415584561cda090c24d118501b603686fc819f05cc514406d8efa01b40678113097a28b2036c6fd0e8e01e403689c502260894389812713d5044e03c8736819f1d1c03c845680db076406786fd0316055456f806d0226201a036c7270e8e06ac0cb81950242062c0a381570d7e02e403683bf0a8e152425584930a6a19ec1fe8981059626220abc1470496147c0ab8247044a233c3fc855682af051c03c87a9016626e20aac1550ffe1c9c3dd81470dca147c08280b307ca06fc12381e315c5033e0e280cf0372100c0ab866d0cde1e4c1df88a10a8d055e201845b00f20b0c0ab8525048612b4269415780f21ffc0ac81570e4e051c18b80b307ca089446989b7048602e400e83f687cb01e440787c7101505663ff8079002e0fdc12183e502b2051c0308b2d10510f963fe8225121d033e37e81c5091e2b7c03c84eb019e1c9a089c079101a204c3fb87b903c6044a067c48f15be033c4c28746819f123c2928079020200e404683e504860fdc067801d014a185424143e587222d0c50483e50c2a1362275c525002e0fdc5548391071619e42a3854901fe019c255842b06aa13f2247c7930ffe1c9c2478147165a287c0308828891f01e43ff8727028e05640ab8317016626dc22bc2250e6d05663ff8079002e0fdc22b8a7d11b22ccc0ac8b0f00de10a427541c580f2102c56e800d001e002c05c83f70389115e0a3831701661fd218bc7a9044a27ea0e5c833048507160ab8079038a1494121838b152a151a0e2c1c50f250556403882d04a605520e2c7ff0e4e051c4ed87f482ab201c3fb882d0f720714415414b891e2352092c457060d01e60928a7f024a076c3bf8079024a0c5c291862d0aea07940e5814b0996181c23686e5140a047c0aa886a90330ee412a810e8c0f206423f88770c0d21ae32b8b288aeb07942ba80e101fa028c10f82230212066455a41cb862e18b409281e510d6148c29b8a79098a132c1bd837f07062b9453d81cb039220bc11080f71541262e26683a90a7918b63bf831713560eac29c84b70dca0ee43a3877b0dfa262c21f862c95d304043b549ff807227fa558c255168d26ae03c80a9103226ac4c5c6fd04521d1a3b5c97f007a08023aac06f03ad145e28b81d6862f0c5c3be452f82d6262a18bc125062e1b9453f8079024a07943bf8713140a0eb412481cf0c3614bc57a876a862f04940ed83170ef9139620083fd040d0c5e0928a7f00f21d1c372877f049a13941dc821515ee18ac31883cb015a18742bd810f01d61dcc1dd8713062e0bac14384d50ec117fe14385f0862f17fc3bd86fd0eaa11942208317095117c61dd85f0950b0c8430ac26f150916962d28614948f066404b49dd877a152a4bfc201074204fa4bcc40708f9181e2948ab08b231644303476b840a03943b5452f8492079409284b70ca61dfc32b86e5140a0eb40aa861b05d62bd429787610ed6116c26784c707d2066c16a44978922125c1f448fb87962c9a471c52711c52066523871288a312ac22884d08b330ca41cb459794b6164c08581bf01ce051410f458b813e206216cc30306020b6458045758742277410043ad8772095452d83cb12fd0e86100840b04090d7626e835c834702cc0d142e982f2080a0d1c5990b2d052e101840711f5049639380790e2604941d680ab0a6e14e43b5845b06f60eac3b0809f0ef6068c2a4845503be11fc098820303ca1d1c125814b0dc9068e09283ad0a720eac3b0877b073214dc22d87270efe01e4389809f05d1052e05983a0824b25e439380790e261df41d686e5024a07942ce82050aea039425d876a824b09443bd80790e2609240c6874715d2083c25d858b0ed6068c07281248293052c0a48b0895e7287c0058a96900b10f425445a3886213e21d6c80512f2194c32b8a588387094452d85930222070c1d685a294b3296458d4abf886613e21fcc3f90101201625b897915e607942ce8abf0efa15d6124877b100a11942ba861d0a5d2bce25b87270dca2afc3be8ae9831a09443a38249041e1dec30d84650a5d2afe03c87128f77094412987ba931301f43aa4985828e20a24c0c985130205c44c44839871e0e0419d43b789ce0c74188c3b710710ba6188825309160ba252cc48d14b1285e50f800b142d145e1a183068663145c198851a82a703cc0a94aa1954213da536c42f093529861df85490a8e12344684a5989262ca252bc4cb08ea14da46fc8df093528161dc825503ca088441784dd01ce) (q (ReplayFast.packedGroup 6 0xc02885a310a901461308529072609041c48381023a017447288b311d60144218831707e2102c46b88e90102238421b855e80bb014c02e843112be22ec0a785870ac21ed415d895081030acc54f405d80a6098429485270a4a04741f883e9081601741ab80810a010d5e287896c8103149c1c48525071e13e41ab405d80ba246c4ae802d0102157c4a4843794ee0fd202ec05d12360ac44a4405d85760acc48b4003830608ec10f818102c210dc1f887a900ba149c292800309f22152001c4db0006157226dc5270a4a13e445d40038416000c26d814f1259000e29385250b0a161c2b88561000602041a2802d0a02248a2aec5270a4a13e44754437830201740c18161081e10dc472883b1166236c15387b90f6e15723dcc2a70002020443080290362225c0a1850f11d11ede4e98ab711c110de0c0805d0306058421b842b12be215445d8933054e053c2c385610f6b0004040850f10ea00a44b681b1028622aa21bc1830476087c21b8389071e0d5429284fa8f5f0aec49547ad924a0a6c42b421191a622dc47a821112151ea63d4884912560a6c48b47a98f52210415289108f530a5c15888428f27243c3bfc50912e51df6283851312151dee284850711f90fc62948527023a097c20683e884d30fc419682df04d11d86496891b053621323aec30d08c6194a08bc415022d074e24581d28e6f0c6405987368e8f092423286528e6f0ecc1cf82848e4f20a40b4816313051c4e0d880c88dfb06c44774421884227f2372ca25142a28b2367c3b3078e013443f46c58d9e1b1418486c88d9f0c5418788168d830e9c19c46ad86260c6436046a5945627d40b18a108d3328944f8816f134919ee0f286ce8a87129428fc5590bc9010602089430a3e150c020839b0d2a148c0a686970c6f0d9452444a186420a1c1c2826f01fe0b22191c12713dd0106191867b07361a542a185230a3e0e64250845b0d360c4c34882d304de270434c869f0c6e1a5c0a68041166d1a6624983bf05f918de271863708460c040568af70d0918de13782c689430e6c34a851f0732128413786368cf70c8c144863686470e6c34a85430a3e0e6419186378d220c4c34d43238c6618dc13784a108e611b41f4837306450b5623682d4899311cc264853c8cf309545754677875e0d941e2429185220c02337c25309591226072848884db0154136466d805622ba32bc19b118d159e05a8a46892312442b343b987722a6a2e7c3b50b9d194e1cf86768bbb01c42ee4565876215941e246518e962c643c24531849214c2316c3b107661e6230ac43109ed115e06d84568c0f0e2417f4205816608122cbc3b107661a922cac0b3136112ce05986ee86070e241c98302870b0eec1aa418f870a063a258c4b309620ecc12a884a865f0cbc1e3458b886a0fa2148c8bf052115d6546835289ff13ac4ca84ff1345159658685de8aaf0e241c982fc8a870e7c34e40df801e079c06f897e8a6b09543e6451f873a1a4a28cc27d03620bca275c4eb14760a6c52144ff85322672275c2a7056628c222bc32908ad13661b686f4858703dc41741ed858607b435544d387fa100410144b9873a0e6c3ae44b386ca0da43d644b186ca0da441144af965214f2256c3b1106d12ae1d9855b0219123e1cf870088df101c573445783ce2b62201c39f073a1d9205cc0c9067607fc19c400d801a002c05c43f7873e0e6c3b743ef86ca0da43b443d180ce00f4046432f8ae6043a0d4c3b30352043a185c09f0dbd0c1e29289f685870c5418486ac84c712ec296406980d201ac417423386d20db4361421b80d20184081420584a22a720f6c30f0fb5078e1258afe831f0e34183415b840a12ac0acc3a112cd055e2d783c882ab0ebc1a6413d86162012089c06f06a9042e1c18149058503a6307842314b900be0178698819b0fec53540bb8816134a003c0071569024e4e589cd0a2626fa010c01900420fa203cc0bb135901b610d80cc80cb2b740a084070a6d00762008814802f007400b80b8805f044c09e802f036603a40b0807900da29e429b837b0752102c27f8546805f04f425a813d022607640748161005e01b40ac83bf0a9212140b0877b0e4e289c3a3402f827a03a40b0806d00f213bc0ab802f07a2115453c810b0a6d00be09e811303b203a40b0806d08f20564279806502ae150c292802f0706298c04985370cae078a049c13d01d20584089806d09e6076423c815900ca024c0ab854300f205540ad402f94f200bc22d82c314c5056e09e8525031e1edc21f89e913f223fc0b28a6304c6263429a83a90202284c51181ed065e200405987ae82af2c6c09e409389e613bc23c8019142e0efc2a4848d012606e423a81e3004319ec01080b8812708dc049821e805f098c0178a7880cb03a40b0807902b60054005806500d60294119815704561ea405987fc82af1ed40ba8156846708cc3db843f135202ec4c64233936626f40b987b483db27444ea8167139d063e4db89b302ce26f20acc81507fa0fec29b40cd819a12c40f64147828e08a41198afe827b1dfc08981d912ee1dea089c113031e1c4c0748079024e056409e815513d5056607481590ef904f64e2813d0a6d01b603680e8831f0584074409b831e026c0d343e58776226203ac28f00e90c5e21884ae846b101c23d4019803e006405c420f89ce) (ReplayFast.packedGroup 6 0x148c292811d042224e416f87eb0cd2199c3f6826b0fd211741f485b3093e103c2c0895b0a9a279421588e512be13a4556421180b601c4000821105be128c3f442118826016c1f98005006a01c412c8025000214a429385230a4a0474047821110da12741728031127a1fac33486670fda16cc22e83e90a9a10ac26f894084230fcc20984450bea29dc0c9803110d9016e03885290a46016c11a893a80b702ec00280d3107201c414080250002084402d83330fba0b1c15c82ed8a52148c11a421180021a0a013c7ed09c61f9a002c00107020e3c013800506720842155c4130946184202dc00112ca016c43942a78fd612ec3f242118422009c0008005127e23e42888936806300c41ab4211804e084416f82e105560a9a15cc4010002023c43842ab808e0004200808f00022c7c43842a785c20b7c0008005054e2194439850f10dd0a9e000800500b6240c4ac850f12c909b614082c6842301c400082110fc9093e14085568423000403885230fd60e8c29287ed0cd200943ed82810a52149c1c4823b071e0474163840107d210a4212822106a61f4c25d87e7049e173a013c89f11360a0401280010a4608ec08e8839004e102c20083a111520b1c0ff4027804e142c455402784220a04294852707120e3c1368355151a225c01385131145009e212802684db19ac3ef83e9084a0b1a108c5270a4a0d141a48891151a225c30482090a02144c21288a2841b144448040bb881602ea0ffc7e30fba13043e7418391ca137411d8901044205a410687d682c314a429281cf14d9050e28180bb129d04b64818175109d02160b48084817700042938523000a20e4268407180020e4c1c082f100b60bba012c2930002009422780710176249c151893881770ad414e892c80e324ac4a4829f126d0096149800100e20f44012407180e2014414980bb1236032e545800107260e042e6871305e902ee03882bb122e1dec1c48261023a0e04294839304821034053c31712a1024628488f08107114c24e846a810305ac41f402580a20094426407180e20aac157893680e3014449c82a91291014608e840100a1017e016819280ab14a429382610b1500060bc80008093149c292843309ed009642382b51091000e490850d122d00060c180010092000c29485270a4a0474012805504c20fa4205895d00be0d4427b405f8a0a257a02ac183000200941f888e503020584496876100e2009e293852509ee13e41a2820900bd009602a8001030623940b0852500e210c4215892d12b6009427d82090c120a944a44025868a25241528627083a0094013888910de06c454b40718002060c024843712bd017e176842080ab00040c0818310990146294852704c204b2021c0430362029a000c0010092149c29185130a1e253c20584d1017607fc41c40458a520e4c12083890702248c4888261062d00a64f18ab28003012400080510052144c287894e805300a419b8080805300a428988e080530a9c02a828107e210e40c08161059e16fc153802900e2227c44e80450106229445583eb0856017c4534081850210e40c082cf04f901c6013802910b9014602481810a262122000c40d04be06040248529072609041c48381023a000442183170a122152000c00100e20144497407180020124206825f0a520e4c12083890702047418b805100bb142452a4001809200041c4840d023a097c1c085290726090418b877e80030584024805d07e2236c2848933085624c403885f30bee16042b081bd110a24ac15d800110d206c404888b080e31ebc443405d87e2014402e892f093a24c42158509126501761f8840d04be14a41c9824107120e0408e8317085a14244b5849d14a90126001818102c220fc469805d11e20fc404088f5084e10b4480890705720fc42168907084e2404038804904be04740a185f30bee16042b081bd110223f415d82f91136032c0118091000221920a1c3f1084e24041088142810302040c189008103017447883f1030220fc4698053054e02045528143910e050a040c05112061274483842b0ef6242a02ec05d11ea060c4808181107e058413688fc80bb14a4293811d04c201744808401025901764698003030220fc02e890b083e09840b082b3010210b4483855f0c220ae624e814380a2240a040c5290a4e04741f4813109b50176293852506a21852001c18102c208ec10f8183000620fc4698901116e014c20a805d12160ae40a188f10102149c292861100a2299c2ae89028abf014c040c5f70ac202020a1c181107e060c48081610a4e148c2af8909028604bc05d455f8a1a23f20a1c389023a097c1c0852907260904206831711ea050c44d8029168a23f215cc2b3054e23c447a843107e101760c08003107e234c02988b7030624040b085fd0b0e158402e82110a0624240a18ac1113501760c180031202234c0b088b70bfa16042f98415030220fc0d9805d12060ae454c44db8a4e148c28180bb121101760c180031202234c0b088b70bfa160c53b8181107e06cc0d8890310ca136c02e8211857623f202ec3eb11a622dc2fe85810be6137420a8211088a01742aec49d120d136e01383eb16710d5e172826a8007000c1ab8183086f142c4a443578a12000a028c5290a46014202ec42d07e2244a028c1b312f1000e0c1823b043e06040b085270a4a)))) (q (q (ReplayFast.packedGroup 6 0x9e21182ce800b000c1f88035000600141f8855708561e4c4b040058006032c002840d04be14a41c9824107120e0408e8317058221243be884c800b01dc00183f10196009c24f8031059e10b40024031884610944b5894d0a16241a013c0030002032c01383f1081a097c08e8031006b014401a403180ee14a41c9824107120e041678055062e060c4af402780ee000c1f88439004a0a2416740258196000a002c4a3093e256a001c00100060014422807301210016018800300a2009c0028025008a246c472802d07e60b7c029826b0b7a158c021807f02d22402021c00300a2009c0028071017e0304444804310dd01160188027000a01c401280010a52149425183eb008a235c0b6888700b217cc0dd858100b60b8c433808f00860f3c44181bd0936247a02dc00300a2009c03b8071004a00040404045800a00c42518027004a017c53b85f5110e01140ba88d2808b00c400284a305be01c400087e88063000c02882610a52149c08e819312b200c44b1842d07d2102c4b2850f120500c60c980030062239c0008845090a020a018c193000a00c448e82e110e2000c0288959004e00b4038802502da106c021888a8063009c03b800300a20b440018051004e01c4012800107261f6c176895902da239c422843500e617a40e68290800701c4001803105da24ba018c003122200c44968005004e01dc1658071004a000416f87db02ea23d2018c027000624440168077000a01c401285290a4e04742008193125e0fcc16f826b0b6e17e4018819f008a24c421183e9059219f2022c49f154d00c60018911000a064c49782df004e00b401283f304d616cc2c08401000214a4293811d0c2e004c1f48425085224cc46d808511e9009e013800300a2210c0c2819f122210040028071004a000429483930712149408e82ed011e24bc43483f305be00c42db85f9008a127c1368930808b14a42938aa71262108c33f83e8804f000c0008027108600f4449839307121a02013c027008a01c405d805b0a1a0bb44b2405b84c214a41c9824107120e0408e894b129e101c28180a6808b009c03882ed12b1009e1308005004a14a4293811d008a016c013891b12b610b41f4840b12ba252413485b90ada03fc08088b9114624040fa80d8804f009c48b851311e1009e0338001004e2114048c5e9010707341814027804e25342898906804f001416f84a304c201c42948527023a10b41f4840b004e23a41c0838f06722384196881c804f01c4000802702d61fa2013c11d0a4e14a4130842d07d2102c01388fc80b7011413085290a4e04744268851085a0fa4205805b10a5020616887da80b714344244045800a0094000849f008a2134420841100b620c431486050b6e16ac0418835010220ec0e688448107127c108405b890a01c40218302808b0114205805b004e253c28788fc808b016c01e8001027e06c4001811d010602440224083807a000409f819f0712098408e83810a520e4c120831707d6001416f80830bf616ec30288750a0e050a02dc03d000a127c22980250002246c1f982df00b604fc047819f02c221ba02dc40b12ba08344a4405982da014c08b40278a1a144c48440058006249c0288939046a000c493805112720984294839304820e241c0811d08160c5c4a0850911f1000e03880050006009c02c89390502016c11ac93f0a1e23e20b0c9470061016e1f6802500020e4c1c4840b05da023c49d886d05ca00c42db85f902c2067c041893d00b623740b588f882c3102c000813f007a23e40ba884680b30a042ab82810a52108c1c983890a4a08d2013c2810a520e4c1c48525049e09b41278003004e0b7c0028071050200041c9838905da016c4ac88e702d6240a013c24f000601c402c82ed12b20fcc012816111ca009c021827b10dd01660388281004a0164163881680b3093c0b0807105da0014140800107260e2425188e702da213c02c82fe84f709ec018419380e20bb2001c0710a52148c001891b0802064c23d891c8327000c48d8913050214a41c983890a4a064c24f891f04db108c11ac49b03a20bfa0c9c24f0006246c200891300e214a4293811d08460fa40c9886705c619fa0c9c00100061bf448d402785020e4c3034003922601c401280010326220c01385c30b560bb448e84a30422219c047840b0005084617180bd0635064e21c80050502000402c884102da235c0ea855680b300f40308892804f01645614005800a01c42948523004e08d448e4027800a244c03880250002148c01387e30fb611a417187bd0362219a013c02704d9016e0ea82fe804f001403880010a52149c291811d0802009c491842507d219cc33484630ce100d62118556804f00040028401122601c4140802705c6023c433402789ba0e24292838f06a6009a002c07104b2009400085290a4e148c292811d000a00d402d83f30326100410882df0fd619a433387ed04d60fa42d9840f084610943f4849f08ba25ac26f854c8423064c200805b000a034c0388001042220e4293852309a1084606983810a460e3c1a0893f06660a9c3f884630fdd064e02d8005006a034c038802500020e04291838f0422102c1a082b90826064c49f83330fe21f94231861e8327064c53782aa857324e44ae82df06661f92108c05b07e6001401a807104b2009400085290a4e) (q (ReplayFast.packedGroup 6 0x4405140bd802202f2062c0110189048e008812283eb00440fa41d38022074a0ffc01103fd08d6008823483e700440f940138022004a0ddc011037506de00881b6829700440a541878022061a0c9c011032506460088190816f004405b4181802206020bec01102f905ee008817a82c300440b041158022045202ac01100a9008e008802282cf094c525416587161522041c6230106293415989a0823f1c9c4fd89eb02ca263a08ec163141d02fe51489fb02ce27aa010c0bf04ca279c0b689f280231964150801100420f8c1eb811f023a076423e863d05121a92150c1db00410a7e1d9827a804318cc32083e707ae0f8c1ef8021053e02cc31c429f911a223c531427b86321d1a134c39f15f61802125caef0cf10906073835c8023004431940478192011c19f423f868615d2016c217048500a6016802883e30934134419f800220420cdc3ab0991051e1258146830f0eec0cf418383661462096c23f0305048e1de854b033608d2062c3bd046a151a05ec3bd0145029618a83190fc1013619082108033006437d86ff06320eec0268321091e00441cc80a30e0628e444c84d90259028e1208548809b0e6c37c4019873a1bdc1cd80190df1007e57c804d0cf1006624780110732132437f831915f2177c52d83cb0442048437786f30cf21c0c29c8a79098611b40a580a48023148c0088a6303ba042c31e40118022007c051852314c6042c00c81db0c7900662918a6303be0a7c0808187024600640624093915a232c0f8890c8033006404980bd1285031600c811d10c6216413d80c4853f0064419429d876622f214dc2210166280a091c123023a080214cca710ced09a60758268852f0da40e142958c3a2cc2148c24908ca0c4c32942898cba119431f427b90b607c442f40c58cc602cc33a40a58302151202fc4cd06790176062856b078d014e02f84ff00a601744c84015802a002c052426d87760a1c26a426b81d6089c273824d0bd909a61b083b68337066c16a426186c60c541e4425f8be20c04073848510f5093e2b580c4848307cc2a3423d875e070a11ac4f109da0152110c3b30b290876242854484230a1c1c2420d86be0c741e18abd066907fe249848d00a907d60448087004507ce2158a7908aa04520e9c455085a01520e1c39b078906f627e830709ed004e00984ae8377004c0e141b78026125a0a5c0130295067e00982d88327004c52c41918026298205bc013016d061600988f28307004c11e4181802623420bfc013152505f60098a8882f7004c59441738026281a0b0c01306e50456009854e80ab004c1f440238026008a015c42902fe2b32002c02b121e00140b989730a16255a015c02b000b00144ab402b82f6047c0be893500aa243c00088cd02c2215c0b7802b07fa0ffc4b78925022a15fc2dd83f512ad05f6009817b023e14a4293818312c210a41f4817d0301060e140817b0a4e0e24292823b071e060c2ed8222830705ec10e879282f708244878001119a058442b816f047623b4110821f070e24d4556817b0b0d06064878001119a058442b816f04760ff41ff84d312de1eb40f987ce82f71584336895682e7149c292880882c3243c0b089610a26255a0b0c01302e6243c00088cd0a52149c1c0852304760e3c0c3816111da058c332817b12e610941f483fd09a60ffc4b7833903fd05ee11d84dd04421f420b0c9ff036e05820b9c94502e62494154895682e725140b98187007e255c14e8ad7126905ce4b082b512ad05864b489450002233411f839307020bd443c81b905c606843fd4157846e08020a7c1270349050e0268af8827f0c641e4412d8bbe0f2208bc3b10b41036618c80cb84a6074a00dc01b13b1030627186ce817f09940b28173141d02ee0ba81711305029e1cf8afb0049024623388b4811f150c1e4408584aa1592041c9990c450206362830d0d5901fe2e485e480e715cc1e14059897e297a01ac2530ac900ce18783c6803701341e0401380260f741ea826104be111c0c884488027098412f82c70c92004c02c801b052600cc01a405980260a4c1ee83d504c20a5c15782a900b21134520403387ba0f54182401b84c2097c00d8a33056a28ba00dc2a3053a28da009c03504be004c00d818700e5006e01a801304c2006c0bd8a008037098400d89ed002600d450c8187148603fc08089df13ae053c2be80328037004c0c080348027004c00d8293011a00d2039c073146a0a645224073853e0a5451d407182ae189202fc4eb054a0aec1588a3280bb0a5c1518996806b00d4130825f00ba26544ce8295133d0176130825f00ba0a841568a3080bb098412f8a35053628fa02dc3b3049a0cba02cc03504c2097c51782af030e290201ac03504c2097c0298991053a264a029c2a9052e266a01ac2b10069014608c811b0aa501161288736808703dc533403584c2097c15b82a5145d00c61e783d908fd009e266867a804b0924232839f0a65000e221843d0f290006000893700060fc447c850b0a2625042128938800b243c28989608003000c1f88001086210ac2ab40018f26009c00280030002009416285cd12b1009e01380050006103412f80010a520e4c1208389070204742e6892f1206014418b805d12b1009e002800307e2000414080cb0e26173442788711206009c4b18419025a05a44ac842911cd) (ReplayFast.packedGroup 6 0x19201ec04b03ba00e4062848500ca000404b8a910c1e0f8401e8a1b032a072a01ec16901fe00f40a084570586008c533828e80cb0de4033862d07020f1c17885df11f61f32025c1dd00722a4430783e1018a12140dc845b02fe077405f837900ce18b40df8543078d00e61dd80c503ba26ec2a382e5091a08d402581b1034601b40498065089e047c1438038812726ec17280bf00c901b64dd8525017a295c1c18a1c80cb019c1bc83bb0a8e149413b826301fa0194267820680cb01b413e80930485012e0ee804b003a0fec0dc404b812e07740258137026a102c20680f100ca26ec0ee82e504ee05a4080833f02be17fc040415f88060b5c37287a707660bc41e385e10c3a057a025c097037211d44dd81dd05ca012c15b4195958e211410c821705e503160ee8197035e06ac1dd82f7018a2a4424d860f051a10ac0688acb14f1034605f8284818b065c0ee82f7035606bc0d68195046e03140688a5704020d2c07e82b7817e09da068c0c50776151c1dd81dd009603441bc806704ee0adc29b83250c32084401f80031499034608f80bf0202113c06881f484ef0eec1bc826305fa2c0a025c0fd01fe03c4025827700f10bf614384d914910bde56389bb14d90bce5638a3d15b617a454885e685b70eec1ac8355065e0864219839111bd0aa64228ac701ee0aa216bc4030e460bc4370426384c60d740224263803206fc02282d705e21f0c13187ca85af1e3c3cb826388c6098a00cc39d00321e3a167c2cf05920ffc30742c5864e0bf213ec7bf05e21e2a033c0190da500fe3e082f10f19000e00182f1087a1f2201dc03f00760cea031c06300ce2c0a0e9c3bb04ad057e39585b10e3500e61dd826d05fe0b6c01c40f9865205cc07c4113877a057c53e811282eb0b140308a1f05e504760d581b107a209f401e82f705ae0cf205fc0bf023a05ac0b889e682db074c0b4c16902ea263c0b689fa83a702940e984b307010e265068a2502d6293a092ca0d024a289208ec11d13e50e1e1fb862d00ba0c6437f435b87620ecc375428586f20e1a0e9c0a5091e02861c082f10a6a0a12046c3bb04ae2ae426a8a9107c2019c1ad81d3014202321c3c40307020bc43774073876601cc11043818f321e240658794837f1f24178879481f30e3c0df8242805b03e40b9802c86f30c6418787e886e70c643f7436f861a032a02fc3a900bd0dae0728a8480270eac009436386da0da43a8436186da1d620a5c14b02450d761b4807081430284179432586fa0c9c29c832514f10d5e1b6872e86a30c3c178434d84660d0423c84830d7a294a083c1070b310bf616982fd107a07fa1a4c30f06321d8a158c28708960ddc15882ce86830204524428587660a12022c7c50f221fc402287ee867b03c41c2433786d21a8a02ac47708e201520bac17502d1093e12783c8866b12ec19a41f9800207e203cc08100f10cce1e4856b018d01e64d0807913910cbe0c78384851f0a3c1ac432d842203c607a80f0864b11d426b42e5961e2ccc4ee40f181e2008a160c31108f20c6c34b82e514fe1a5c188847905820c6c37182f10e490b960ec82e485db0944059836915390b0617682c1104d06961b584bf0a3901fe03f82e68257118409581a4801304a40958008834f027c23381a686370e743af43178876117c254431185c61dda183c46709490a8e21e82a28067088452d85df07660e7401942ef88121882171c2ef0ee6076434b830707661b8a004c00905c50c1e3ba827b0e210c161cf83c714e20baa181c43f045614720bac1750a5d0b963ba82e50ef10be6124813a85eb1d7c04f871085e30ecc2ad822085df1dd434b87730e4a011437142ed8632207a172c77301b21c92008c01107f10b8e00883cc85c300442f740098022002215fc011057d0b7e04f89ae85b3280c55842d5955e0c9405b42cb8a2a127429641bd91c606f2160c319061e208215dc2470eb904ee57a8a71052d011e09d89c5008d0ae60738ada85630ffc0ff42ab877e0ada13cc48d0189097619083e484b70b4c4e0425989de152a0f4c32703d1095e1d382788023195412b839b0c9a00441b68647073e197c1b2864f073202f431d8a390cc1095e32d8635063200441b6836906ca191c326864f050e0eec58180e701ee18ec02d864282ab0a1c2a0853f090a1374155401182aa193c32a8011073a0e6c1cf864b0c9a197c29182568023195400883b10a42097412d85a9020a18ea008c1550c9e195412e825b0cc20ef431d8105076600444aa85a8802319541cc839f0022197a0aac63b057219541d7810502aa19841588ad482ab0ae432a83af04ba09641e285df0ba6055426e84b4857318d432a865b0632097412c82b902aa17542f183c8857319541cf865f0732138c159866085330e7c14c85b0856f0ea400842b5877e0992159c3bf00210ac612e825b0a420ed41bc411588da045212bc257029909e616985c106420424083817d01ea0a3c581417d82fa008c13c833a84af041c084825704b224a448a828f04f2008a157c275166d0ab60f2859c855716d422542a989ea0d6212fc0ad050e097a153c4e7049a03ac18842a5854a175c33c41699452269c0b48a0e854b0dc41b784e306990a8e2538603164d0a860d0817685130f241e383b107660da43d9426587560042092c16313e1028e22a81248023))) (q (q (ReplayFast.packedGroup 6 0x3fc36f817d032a067419b80d906d21ec207fc6df0dd614940d580ff03a60d8a07fc3bd00060b4c143814106a603fc1c241ab877a099400181a38dd21b540cfc6e700da1a120c1c1830dcd03fe07f84ed05610506292837d072205020cec0190dcd0666012879680e70c540394197873e1ba20cac39b0dc1062e3b683670ead060e36a80250dd105fe18c82f08037154400d417d86d600140e9417b86d2017c3b6417987361db20a0c3bd05a609b4143839715e60b12092c0270e3501561cf802506262bea013c0270dae05040bc80e5007a0e7c33b85df14b604842f185550bc218741b280030e52049438e867b15a612dc097852d0dde116c21f805482f300f4001839f0cee17842e88365076614ac391817d032a03a411681e501a606a40ad82b88283009c36b83b302821c120a8c36506210506394827b0d1504d621f84e70452146a013c6d7004e1caa02ac1e5077e015426e8515096e080c08d81350301009e01380ab02fd009e0138197024b1c94394868b0e5a043e18c801e804f065c0134039823a148c4fb81e515b620bc279815102f22b4c1018115033a05ea013c3b3015600e41e285df14b61c9439481210306043c23c81dd004e051421f8a4e821f047429189f703161a2c39483b3015600e41e285e10b1a1c140ef810f045a069c39081250a760504569410f83ca0ecc0558039078a177c52d810f01ce20bc0c982e8832f065c02f803907660f142ef8a5b0e5a095458c84ad103213740738adb0e39065e1de82650a92121400187290e421c141868467011d06560c1872480730e6c39140278e421c74377830d03ca009c01c872283071c8c0f8871c82ff0da4391417d82761c8a053c3af0e0e1ce439d83650632029a0bac73b0e0e09ec39c416d849201b457a876c829f0d940a740c58d361a7434480c5022d05ae34d869d004a1a220a6c14d094200120b2c3b10916119c590415f86ca0db41f784890ea5023604684a482ab082c0e0414f89c612b209fc13f0f0100e60978201160a034c25b8038829709ac2d2820e801f0e9c0be400b801e002c07d411d87060e2c08e816481bb07ac06e8b0a828b07942698449068e10944e1412581fa04920a0c45b166904de2c985d3038205144178a811385048e091846d08e6052c11a84c503d1048e1d5853d0cae004c2658495024504961d58adb14f211b42398180823b07cc2a3411b832e116202ac9c315b601542a5411581b6038401140f98232046c2d340f1897a091c12540e9863a0cd2068cb070b22053a062ca65004902fe0cc89f6814310142048536812f0c3c182409587621baa049c559160d02461868aaa811b147c1e04087861a024203cc46715e101c6184830f0d6901b618c8071004901ae318815480430e740104065813e1b52030c28700950156217897c809b0df453c404b8796296c1dd83b9103221fc1c68240808b0ea415740438756045201cc3af007100fe1af823c807b000c16040398736083201ac0ad02cd00b600186b680430c14175846906ea261a00dc17b0a6d00561d8801a800f1b24365848b0d75000e0ec802103ba0eec0018845158e03dc5814003800e00840ee8003002a013401a80ff02d100561dd800504ae00b2001c0070042000c02081dd0d66005451c86a0800f000c01083bd03ba0aa429282570d0e00b402680ff000d00b62278081149a282c0b58a208043077401082a9158e03dc563884505b61eac1ac40218072000c0ee8041004200f4143803502d202fc07f808904220d640168a910af220bc0a0403d889e08cc1c44039877a152413c89bb03ba000c01c8687000e021c07f810101122d0c10880f9026a139405f403984660d3409a81250d0d00d614383bb03ba03a4016821106a603dc4f0402d871a112a010c6b10d4e1acc35786a109160da4042401d873a0dba00cc48b0069005635586b10d4e1acc18980ca80070764001400793760b940b4801d023d000e0ee8003002a25d413681d5015a0a1c23c82cf00ee021c50f825b000e0b1c138827907c20e1c05f81b315920df4108804314e9001e5518174800707740038803002a0014001808c800f005423c83bb000a095c00181dd004200340038018804311e41dd800504ae006456380f7108a0b6a00cc3f7089e05b2001c01508f20eec292825707ee152424289bb03ba0b9422780030032200c0c180208033005423c81dd0776149412b8549090a0fdc001854709da124c02a89bb05ca113c0b4811d017d000e052803f008a06fc0018367094e147c1e44015807200641dd801500c207744018287012900660ee802d089e0a1c01c85c5015a005458d83bb0032047c2008449084a0a2c04a402d807202b400a8b1b03ba00640068169033e001e596806b16922114003802d06b100661bc8019014100e600a81dd007229cc2274039802a22fc1c6803d01fe084401c403d802a22fc1c9839506fe2c6c0ee804b036206d453c828501a2211401e404b802a0c041438078807b06c40d68021158e2ad407b8a3c802f02ec4d34015802a0bec0ee800d002e00f440180610d7e287c025860f15461cca025c3bb058e012c54883e104fe0c84026804306a5012e0ee83bb0a8e09e4036840d012500f60ee801505f60b3c2278039810229345108513149100560ee848500722a44307803d036200542f481dd017e) (ReplayFast.packedGroup 6 0x400580df06ca0db418880310db900ee03280e50002002c03b806d0056037c48c876b046e08e4035836506220c840a68031077602a40318567004600ec1bf8517015a0db403783b30ff60c3c02e406f873e1c5a036c0650002002c1b2836d01be0c44018879c80cb002c000815100bf115c0188362809b115c018c3bb011207d414380b70ace1354054402b809a002a000c00100561a1434e80e500820ecc1e285e10c3a00c4344402b800200ac024c3b3005900ae342800180020394005876b047607940d1802b0e021d2c114804906e2100c153805b83a60c42024c74b049a0ecc1e28651153a177c056859f1576126426e821280570ecc072839f078a178430e802b006300c4298402b81ca1dac0f2891903f600ac376400180920ecc00583f7078a177c52d83cb0002016c02f81e5055a0eb43c2405f8e020ecc1fb83c50bc61554328874b04521e0421f8b171575016e18886790f0a1494089805383ca02fc3b5400180920ecc1fb83c50bc218742ef8a5b00160004090831102da0004574823704120fdc1268a9d015a0ecc1e285df0796085438c8101159a21f2000c3b307ee0f142f0861d0bbe014c29884b700b607942bb8203000202fa02dc4bb0e85014e38481e5075a1dac38c8525017d012602486e8809b079457440498daa01b43734031896e2462010c06506161e7a00bc30f0041003e12680eb054e0dc40d4400b801e148c005803101c2042c06281c703f207f400b85cb0a6d00c6081800b001e0124085806f01ea00c4062811f02d204e42278449084a0f640658a7516960132018c52302ba10a453d801703f614e429b83ab0061012629181e5028a042c0a0400b801e148c53f800b01ca02fc0b283690df1002e0078a7f020618b4024800b00be039c0b2805300ce016c04180a10192081c26281b7030e02b4086857b0c620da41b9813080b70a2402d85df0fb2296c40c406780ce0102029c3690f21002e073800b12fe02ac0f3816302ca121425840498206079456980f70192051402982d10bb9003e53f8049001e01d407280e101fa03140e380bb06220d9434c895303f101d60078049020601bc03a83211232133c052811f02d202e4224861906f6109c56740a5864208fc1a3837b0172005a03ac049001e040c03780a502a605a41bb844e80df002c4bf80c503ce01bc07d400f94fe012400780db01ca038407e8165019e02dc05d807501ca04542b380a901960d8a007ca7f0c5a040c07380ff01be246426784c700d6058c07a8153001e075c0ab812d051a051a007c321015a02d405b815f001e020c13a81ec82c7002c07d897f046e059a07fc62d0206039c2478165019e029404183c70bbe178452d861d01fe0da440c87f281070ddc2278082814b032417782068107020c16880a50d55057e24783c70956178430e80fe82a7073c0a940cf82c60c4205dc34306b2114455f83d31209005e05d8017131d02ee05d80cf13d502ee0b780bb13e5054e1dd8343039a063c11f404983ca054c07e80bf15b6087c1c78005042201220a9c1e50aee2b4c1d0800102a6056c4e18a7b12e2254c285890c82a700040f284c700d6054c4fb8185038a07240af415387220e0c05c405380a60b3437a40bf83ca054c05f811482c70d940b1416784361d520b2c62d0df2070c2ef83cb0de627643814163875e123c1e285df0bc2296c30e80ff02421bca05fc109017d057e2188147831e1f5405c414194f605a2015ca2513e205c40b18a4f00562832098c6b313b21aa2049c0930bc9044e3bb81210e95040624a84f113b903fe3ca81990f0d032e13681d112e903160b48617023d01ae26784c7036d00d61cf843f06ca0ebc27382290a36182c30686130b26167c30e85af028e078c1e0849f045e14ca003c03d024a001c37180350e220a7434b4035824a001c371803510420c6c0354035862200d43ba406b82fe1a5a01ac3ab02be0acc3bc8117003218c41cd85af0ed20f2424483130ea50076128869506d206a43378b1901ce137456d868e800f049401a800700d60e741a8869b003a1a7a035c125000e0e7401a8351076601ac00180c50bc2225434d40c58c3a05aa035c3bd0a92151c24284f10d360c3444a85e50ab2129422d801a806b001c092800300d600d434286d50bb21ba2035c6d50dd61b9c1298164806b000c16e83bd055a01aa016c69d03561a52003c0ff024a00d406280070806017c25c4007876604043648007005a1b2c0c680cb02ce097c04040c5824a0314201869302030d2417840c5855a0ef4001806b817a15241be81df0a8e13c427681ff0326123400d81311696081c0808113031100d609280ff035a00d40be83f7018a09441d9869b0f061654102857b00d6062a062c00302fe031434f403581fe04940d6805f006a0e6c02087710f8e1db201ac17b02821db400183b302fe1b4401a86b882f706c40bd82050d3506c60bf81b0806b08cc245818d006a09b20d8c69f06d200620d6c003024a14941de826503a60fdc0ce81ad0d2a05fc3b641ad87660bb40d5c2f90d11067634e817f0f01044612883b302222a742bd839b0c621dc4595876c828309440a0819d0d9a1b44361848b06260a8a0cec3b30b2a296c2ef83c9062a0c6440d4141876609b44ba80ad090a044452d857b0bbe18c41e48b270da20c6441240ff824a)) (q (ReplayFast.packedGroup 6 0x294a008c0010022092436c83b302750046000873a80130d6c0104007802600241cd80070dce0ecc1b48297040a177c394801114fe1e0a008c3cb0cf201843ba400780020024009800705260e6c18c8019076605fc1e385df0bc2178c2c685d10aaa0da425f80750606005400e8a7f00221c944dd8a25044e1c72008c31907660e6c1e385e10ba201d41b4817f048a01ac02c871d01ae0044390853b08e6064200ec0890e5900561e58a5b020a0c64122852104aa1b3c042801510322ac433c80f909be13842438057015e03b42b782bf05c20274095401980260c64000800707360da400c86d7003a0f242f285590071007606c86ea803329fc18c8369097e1bac1d88b150bc6155418181db0da5001e39c839b0db20da4003817f0249001e00381db0de1001e18c83b3078e17942ac8007160e1cc422d853a80271a6c34283b300120e6c1b4801305662c6c1d5848500ca1a4a009c3b3052e177c1e580130d3e19e434b40138bbe018434f400986c600240098b230dba0ecc09d87588027004c004839b062a000400c83b300e605d413483c10e561e042f1843d0aaa069411581db0e0100660cf86e88027002402486848013004c000872f0d220e6c36e8757097e0ecc03f8319078217842e88075001229fc3ad400986320ecc1e085e10b36177c1e58a5b00fe19141228ab110fe2c9c00a80af0162105c26f84870e7e00241d681db03c2017437a40138026020c1cd83150002006408283b300e60f042ef85e10bca296c2e88087048a01341a2808d0a420954558881900a202bc058801d0e5201d400a80ed0ade076c15f86ff0252035c03d8267013a00da00ec31507360ecc1e085df07962c9c43f841714b62ac40588521048a1784082825500a220641a2848707360f042f085d100ea005426f843d01da00742b7846105c1023618a839b0782178c2aa808c809b0c541cd83b30782177c1e58073012219e43ba8725087a076c0264091862a0e6c1d983c10bc61554039808d8f061cb425f843d0a3a08ac044c1db0e05021e18a83b3078217942e385df079601cc39e8739024a19e439a81db00961bc4040c28100ed006636c831507361bac37383b1003210f41e086d70bc615540ed81a504561b4a009c39b0002004c04380bd077a0eac2a3808109ba1a141d983c10bc6155434684bf0a2a10f434d40878736165c1e285e30aaa1a3434f869b003210f434581a503b608ac34340138d2e004c041c2b50681004e342839b00261a7a03fc17f0e3d01f634686d906a21cc203bc07d08820af2036c1750d19015637f870100aa1bd2032c467061a0232027c30f079217942ac85e10b5a027c233809105ce17ac1998317027a01b2014c30f013e119c0488065018e030c095804f005101d625f831f01aa0e92036c0b100510046187809f078a17942b485e10b1a119c00381a7018e030c04d811901620042035c4bf044e052a032c30d00fe225202fc4bf0605017611581f680a703bc06e404d889e293a01fc69f0d361a2434980870d1500b600080a70d19009e3c083190d3900760138b14800f119c1868093078100060f78001000e00b400e81970cee178430e8182804f147c254401d83de0004003836503de00b40008007004e00741cf80411192296c2ef813e803b07bc0008007075e0f142f0861d004e081400e802d009a19ec25b86890a621a72016c0ab003b07bc0008007075e007401686e10daa0be4374402d83de00741fb8001000e0d940f78001004e007400383af040a00b200ec1ef0002001c00e80270dc21b5401f85df0bca0f2c2ac8aed0dd61a14373831900730acc58d83ab090a0c1c36f401d83de0004003834507de009c00e84b900820ad40598110803b07bc0008027000e014c1a283ef04a206a410280e7003a00e434f4053868a0fbc026837107360a9c3a1404d84a206a410280eb0d1d00e601c81de807710fc36940218dd21b9c13d8684802f1ba434286df0042005a007c365001d004e12a814e8003076c000400b8eda09ec3b740018016000400980e51316133423782068027004c005803b04660d9402686968077004c00580010a46014c343803b0d1d004e005801300be0fba015c3690e1d004e02e83b300ca000403185e50ab216242b485df079600ac22b800b0a46014c03b801313b200c453f878302ca1d6c18c843f160e08a41508ac480271d243798319087e2c1c12784a708b6119c056848509221d041dd87a5051a004a032c0010016148c029870f0e120e6c58c8a7f0e310176015800b0002148c0298077032a017403283b10dd612645924065878a179436986db0dce16242ac8229063210fc583817703420cca02ec79b0f422c6418c87a30666048c010402b80160004291805300560ecc031805d0df600ec3a2406387920f1418c817880bb177c52d83cb024219e453f874c807708a4512402b832a00ac37186770bc61b4c37386db0aaa04d2000c03b0002002c031831108ae01741b680310d8d0176005806501ca00ec03183110ed608ec48c84b700ba1a141d98457008214c431285af078e074c018808080c70d94000405d80ca00ec000800b06ca0db406f831100621ad201dc06501ca0004005803b00ba0ecc06f89190ed612dc11d83650622018c018836080c70e7c04b85310c4a16bc1e3831503a600c43a7405d80ca) (ReplayFast.packedGroup 6 0x2f0002076400280030dcd00160048005000e000c36b83190286045a002c00500061baa003c6850007002c3948009000e043c0014007800e002e00182210af618c4005800115da00f2005c00b000a1e0a005c0030442296c2ef831915f20022001c0030d15001e002872c8007010412880030d2e00140a7869e8007000c0004005800a076400040058016001409280070002000c159839900fa0efc2a38b1b0926047400d81af0379002e004800700020ebc00281dd00160acc1df8b1b07320ea42a3848506ca13741e285e10bca178c2e885590aaa003c1a4800d05e200ec253400d8dde0034391805904560cc2007c69500be1a1a006c43f0ddd002e3b1869b0e5200cc3734009807a0002003c00508f2002a002c00100120014092800305320c42002c0090002003c1df839f00060c441d780130dce0a6433b83650db2177c2f085e30b26174c2e8861d0aaa001c370831d15ea001425d8231045a034c00886db09ce083c1a782cb02a9001e37380070db600d40ee86d2800f03940f2867b000e014c1d084b7098e0034034852d03fe06ec0b9845b11ed004e1cf83650409003e00480010d0a0944001831105321a341cf8677001e0d942f0868f153a06a42e881e5015a039c111800702b61a54069800480131cac000800306221e0434e8319001100460f2813702b2121412c400781ca14945698053000e04cc0b98023021227da003c1e501e6088c003821e80131ba40ce82210536100c1fb8a5b0132096c2ef82610eb1001e0f283bf04020e840978181108a028c08d4005874603a2000c0050016002436a83b30022001c38b80010e0e1a24187801480130014005870c800f0014003800b00220ea415986d50e320954004801300e21adc18a87fa802728e40a787108013001400383a90566002c36a83b30e3200441e385df04ba0022008c39d0e19002e002800700021b5438383b3001601bc38b829916621c4431285af078a0db4250870a8017001400386d5074e148c38a868906320acc0e980098e32007c388400580120ecc00980050042001400980090766000414f80110d19001600b8525002614ac0038001000a002c39c4005800a001c1378017002614ac0048001053e1a342c7868701160efc169825b118a0b4411280cd11821b0414180e305a9005e009852b000e0014149800907660cac00080170902007400c80218d36025c3b1401988ca0094528861b079621fc2858a2a802f001c0048013073e14ac00280010942096c46283110132116c01680f1002d004e00c80130d3a008424080a90eca01e416f4021800e00640098027000a128431b83108033001c002800900321e14013801f14720c4200cc00505260024003832b0002006400e80210d360d2451c801f0ee9008600080070656002400282930032007401083190f8e28e400f87350ebe1c9417a846703b6034437d40218002001c1958009000a0a4c00c801d01520ecc0208693007e0c342b380c10d2e0c8419680e3008900761d9869f0e7a1e0c3b388950bc217942c685690ab200a200cc007000a0024000826f0336128412d88c50132116c236801704aa00643ba814f09c60d941528af7050202b416482c70602022c307401984aa0ea41d9801906320b6453480ad090a2abc4bd81610671006612a8041029e1a5a00bc69f0e7a1e0c18c80d105360072008c2bb0d25002e14c805a800b00241d98005003200141cf852b00120ecc0008291002e01b2002c0050012001c00587570d221d641d4801105661d6a008c7c703b61c7a005c0050012001c1b680110d3a009c1e485df14b60884005401186da004434d83150792177c52d822103b61ca2008c3a906da0c4c21e80110791002e0ed872a800b00241d9800b000a00663ab827b0d21005e34d8315002b0f1c14a85e08017001c00080050e5e1bd43ab87590752113c5898b2e800b00241d9800700020014227804706da002c033868700aa1bfc1e28319075210f4008c5e50ab20524254400b824e110c11589e8800b001400483b3000e0cac000873900da1a3418983a906ae013c1e487310bbe0f2c15981d30e7a19e439a40098016001c37480090042005c29283af03a60b8a005c6e7000e0ea415980070d0a000436c852300160a4c19586eb0762005400c86e3002218ac317858d0ad2156401481d30dbd00461d8801080330ec4342831915f2177c1e58010802b001c342831900021b6402383230da5002e00586dd0dd20db40cf400b8016004e155800680171b74373800b06260db41e485df0796025437580118b422a0a005c009000e00041d4844f16261b6459786d2800f002c003870e8017002c00380110e2a00ac1d9839b078a178c2aa8689097e05fc1818a8f0e09004600380010e0d002e36a8007800e1b8400883b30016000400380110a46004c3b68319002a0e6425c80bd0a7229e41f783db08b6010c10e808e802b001c370801102fe29fc3914013800e1b84008877100260e640bc84b906321f1c00f87230ed20b4c1dd8107002a09b401880b704e60dda00ac319003e1da43e3872307661d441b180630bbe179402585c7050201dc0ed86f880271dc43b6831902fe0a2436787230bbe179427185c70ed2076c030804b0df21d441b1808080231a54003c007002200042418369097e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16800 : (runProg 6 (evenMask 217) (s16800,get4 s16800 0) p16800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h96 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s16800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5567 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z7598 u108 108),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2552 113),Z3827⟩,⟨⟨(R Z165 u12 12),(R Z6128 u92 92),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1765,(R Z2784 u120 120),Z4650⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6512 u92 92),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R (R u103 Z2026 103) u104 104),Z3051,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨(R u88 Z1027 88),Z6793,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2316 109),Z3498,(R (R (R Z5188 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5803 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R (R Z7711 u64 64) u92 92) u104 104) u128 128),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u49 Z2591 49),Z3876⟩,⟨⟨Z292,Z6210,Z292,Z292⟩,Z1825,Z2846,(R (R Z4768 u72 72) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2110 109),(R u45 (R u29 Z3121 29) 45),(R (R Z5106 u14 14) u78 78)⟩,⟨⟨Z1114,(R (R (R Z6862 u64 64) u104 104) u128 128),Z1114,Z1114⟩,(R u45 Z2334 45),Z3575,(R (R Z5218 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1498 93),(R Z7770 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2647,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z366,Z6362,Z366,Z366⟩,Z1848,Z2965,(R Z4859 u72 72)⟩,⟨⟨Z933,(R Z6624 u104 104),Z933,Z933⟩,Z2187,(R Z3235 u64 64),(R (R Z5129 u14 14) u78 78)⟩,⟨⟨(R Z1170 u24 24),(R Z7137 u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z2456 u64 64),Z3644,Z5330⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6052,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2747,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨(R u76 Z499 76),(R Z6424 u108 108),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1937,(R u60 Z3004 60),(R (R (R Z5066 u14 14) u78 78) u79 79)⟩,⟨⟨Z989,(R (R Z6672 u64 64) u128 128),Z989,Z989⟩,(R u60 Z2245 60),Z3357,(R (R (R Z5160 u14 14) u78 78) u112 112)⟩,⟨⟨Z1254,(R (R Z7370 u104 104) u108 108),Z1254,Z1254⟩,(R u113 Z2515 113),Z3759,(R Z5378 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5580 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,(R Z7610 u104 104),Z1360,Z1360⟩,(R u113 Z2556 113),Z3854⟩,⟨⟨(R u76 Z182 76),Z6148,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u103 Z1797 103),Z2791,(R (R (R Z4753 u14 14) u72 72) u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6524 u92 92),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2041,(R u60 Z3061 60),(R (R Z5090 u14 14) u78 78)⟩,⟨⟨(R Z1039 u92 92),Z6812,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2320 109),Z3512,(R Z5194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5855 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u60 Z1422 60),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6224,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1829,(R (R Z2866 u24 24) u64 64),(R Z4787 u72 72)⟩,⟨⟨Z900,(R Z6574 u108 108),Z900,Z900⟩,(R u109 Z2122 109),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5111 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z1121 u24 24),(R Z6986 u92 92),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2361 109),Z3591,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6004 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z7802 u64 64) u104 104) u108 108) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u1 Z408 1),Z6378,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1866 u104 104) u108 108),Z2989,(R (R Z4872 u72 72) u120 120)⟩,⟨⟨Z953,(R Z6632 u108 108),Z953,Z953⟩,Z2198,(R (R Z3261 u95 95) u128 128),(R (R (R Z5134 u14 14) u78 78) u120 120)⟩,⟨⟨(R u88 Z1177 88),(R (R (R Z7151 u64 64) u104 104) u128 128),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R (R Z2460 u16 16) u64 64),Z3672,(R Z5336 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6068,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1733,Z2754,Z4280⟩,⟨⟨Z524,Z6440,Z524,Z524⟩,Z1948,Z3012,(R (R (R Z5071 u14 14) u78 78) u79 79)⟩,⟨⟨Z997,(R (R Z6688 u64 64) u128 128),Z997,Z997⟩,(R u60 Z2254 60),Z3395,(R (R Z5172 u14 14) u78 78)⟩,⟨⟨(R u93 Z1287 93),(R Z7516 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2521 113),Z3763,(R Z5386 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5698 u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1380,(R (R Z7626 u64 64) u128 128),Z1380,Z1380⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨(R u65 Z221 65),Z6172,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1815,(R u103 Z2829 103),(R (R (R Z4758 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z748 u16 16),Z6536,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2046,(R u60 Z3068 60),(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R u29 Z1057 29),Z6839,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2324 109),Z3534,(R Z5201 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5956,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1470 29),(R Z7734 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2615 113),Z3885⟩,⟨⟨Z305,Z6242,Z305,Z305⟩,Z1833,(R u113 Z2934 113),(R (R Z4795 u72 72) u120 120)⟩,⟨⟨Z924,Z6588,Z924,Z924⟩,Z2152,(R Z3181 u64 64),(R (R Z5118 u14 14) u78 78)⟩,⟨⟨(R u88 Z1133 88),(R Z7060 u104 104),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u45 Z2385 45),Z3620,(R (R Z5294 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6016,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1567 29),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2680 u120 120) u124 124),(R (R (R Z4169 u14 14) u78 78) u112 112)⟩,⟨⟨Z455,(R Z6406 u92 92),Z455,Z455⟩,(R (R Z1870 u104 104) u108 108),(R Z2993 u124 124),(R Z4888 u72 72)⟩,⟨⟨Z970,(R Z6648 u108 108),Z970,Z970⟩,Z2235,Z3320,(R (R Z5150 u14 14) u78 78)⟩,⟨⟨(R u88 Z1184 88),(R Z7216 u92 92),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u113 Z2507 113),Z3708,Z5353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6084,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1750,Z2770,(R Z4300 u120 120)⟩,⟨⟨(R u76 Z542 76),(R Z6496 u92 92),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1972 u104 104),Z3042,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R Z6710 u64 64) u128 128),Z1004,Z1004⟩,(R u45 Z2298 45),Z3427,(R (R Z5177 u14 14) u78 78)⟩,⟨⟨Z1321,(R (R (R Z7551 u64 64) u108 108) u128 128),Z1321,Z1321⟩,(R u49 Z2527 49),Z3773,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1401,(R (R Z7698 u92 92) u108 108),Z1401,Z1401⟩,(R u49 Z2587 49),Z3868⟩,⟨⟨Z247,(R Z6190 u92 92),Z247,Z247⟩,Z1821,(R u103 Z2833 103),(R (R (R (R Z4763 u14 14) u72 72) u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6546,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2050,(R (R u60 Z3075 60) u64 64),(R (R Z5101 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6847 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2329,Z3542,(R Z5207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1494 93),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2628,(R (R (R Z4122 u14 14) u78 78) u79 79)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6272,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1837,Z2953,(R Z4806 u72 72)⟩,⟨⟨Z929,(R Z6608 u104 104),Z929,Z929⟩,(R Z2183 u108 108),(R (R Z3207 u94 94) u128 128),(R (R (R Z5123 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z1146 u94 94),(R (R Z7106 u64 64) u128 128),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 Z2398 45),Z3637,(R (R Z5305 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6030,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u49 (R u1 Z1675 1) 49),Z2731,(R (R (R Z4174 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z483 u12 12),Z6414,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u109 (R u103 Z1911 103) 109),Z2997,(R (R (R Z5060 u14 14) u78 78) u79 79)⟩,⟨⟨Z984,Z6656,Z984,Z984⟩,(R Z2239 u108 108),Z3335,(R (R Z5155 u14 14) u78 78)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),Z7323,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u113 Z2511 113),Z3733,Z5362⟩⟩,⟨⟨⟨Z148,(R (R Z6100 u64 64) u128 128),Z148,Z148⟩,Z1756,Z2780,Z4490⟩,⟨⟨Z554,(R (R Z6504 u92 92) u104 104),Z554,Z554⟩,(R Z1976 u104 104),(R Z3047 u124 124),(R (R Z5081 u14 14) u78 78)⟩,⟨⟨(R u88 Z1016 88),Z6742,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2312 45),Z3464,(R (R Z5182 u14 14) u78 78)⟩,⟨⟨Z1341,(R Z7582 u92 92),Z1341,Z1341⟩,(R u49 Z2532 49),Z3813,(R Z5411 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5572 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z7605 u104 104) u108 108),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2553 113),Z3829⟩,⟨⟨(R Z166 u12 12),Z6132,(R Z166 u12 12),(R Z166 u12 12)⟩,(R Z1788 u39 39),(R Z2786 u120 120),Z4652⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6516 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R (R u103 Z2027 103) u104 104),(R u60 Z3054 60),(R (R Z5087 u14 14) u78 78)⟩,⟨⟨(R u88 Z1028 88),(R (R Z6805 u64 64) u128 128),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u109 Z2317 109),Z3500,(R (R (R Z5189 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z7712 u92 92) u108 108),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R u113 Z2602 113),Z3877⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6212,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1826,Z2852,(R (R Z4777 u72 72) u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2115 109),(R u109 (R u93 Z3141 93) 109),(R (R Z5108 u14 14) u78 78)⟩,⟨⟨(R Z1117 u24 24),(R Z6863 u108 108),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u45 Z2335 45),Z3577,(R Z5221 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5996,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z7776 u108 108),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,(R u60 Z2648 60),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6366,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1854,Z2978,(R Z4861 u72 72)⟩,⟨⟨Z934,(R (R (R Z6626 u64 64) u104 104) u128 128),Z934,Z934⟩,(R Z2188 u108 108),Z3254,(R (R Z5131 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7145 u104 104) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2457 u16 16),Z3645,Z5331⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6058 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2748,(R Z4202 u79 79)⟩,⟨⟨(R u76 Z500 76),Z6426,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1940,(R u60 Z3005 60),(R (R (R Z5067 u14 14) u78 78) u79 79)⟩,⟨⟨Z991,Z6676,Z991,Z991⟩,Z2247,Z3359,(R (R (R Z5161 u14 14) u78 78) u120 120)⟩,⟨⟨(R u29 Z1255 29),(R Z7371 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2517 113),Z3760,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5643 u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1368,(R (R (R Z7611 u64 64) u104 104) u128 128),Z1368,Z1368⟩,(R u113 Z2557 113),Z3858⟩,⟨⟨(R u76 Z187 76),Z6152,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1800,Z2796,(R (R (R Z4754 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z745 u16 16),(R Z6528 u92 92),(R Z745 u16 16),(R Z745 u16 16)⟩,Z2042,(R u60 Z3062 60),(R (R Z5092 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z6817 u64 64) u128 128),Z1042,Z1042⟩,(R u109 Z2321 109),Z3527,(R Z5195 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5864 u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u60 Z1428 60),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2612 113),Z3882⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z6228,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1830,(R u113 Z2921 113),(R Z4789 u72 72)⟩,⟨⟨Z901,(R Z6576 u108 108),Z901,Z901⟩,Z2136,Z3158,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2363 109),Z3594,(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨Z87,Z6006,Z87,Z87⟩,⟨(R u29 Z1564 29),(R Z7806 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2677 u120 120),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z6398 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1867 u104 104),Z2990,(R Z4875 u72 72)⟩,⟨⟨Z954,(R Z6636 u108 108),Z954,Z954⟩,Z2209,(R Z3263 u95 95),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R u88 Z1178 88),(R (R (R Z7157 u64 64) u108 108) u128 128),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R (R Z2461 u16 16) u64 64),Z3675,Z5338⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6070 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1735,Z2757,Z4292⟩,⟨⟨Z531,Z6444,Z531,Z531⟩,Z1950,Z3018,(R (R (R Z5072 u14 14) u78 78) u79 79)⟩,⟨⟨Z998,Z6696,Z998,Z998⟩,(R u60 Z2256 60),Z3399,(R (R (R Z5173 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2523 49),Z3764,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5700 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1382,(R Z7691 u92 92),Z1382,Z1382⟩,(R u49 Z2578 49),Z3863⟩,⟨⟨(R u65 Z232 65),Z6178,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1818,(R u103 Z2830 103),(R (R (R Z4759 u14 14) u72 72) u78 78)⟩,⟨⟨Z750,(R Z6540 u104 104),Z750,Z750⟩,Z2047,(R u60 Z3072 60),(R (R (R Z5097 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z6840 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2325 109),Z3536,(R (R Z5203 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5958,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1477 29),Z7735,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2616 113),(R (R (R Z3978 u14 14) u72 72) u78 78)⟩,⟨⟨Z308,Z6244,Z308,Z308⟩,Z1834,(R u113 Z2939 113),(R Z4798 u72 72)⟩,⟨⟨Z926,Z6596,Z926,Z926⟩,Z2156,(R Z3182 u64 64),(R (R Z5120 u14 14) u78 78)⟩,⟨⟨(R u88 Z1134 88),(R Z7084 u92 92),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u45 Z2386 45),Z3632,(R Z5297 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1568 29),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2682 49),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩,⟨⟨Z459,(R Z6408 u92 92),Z459,Z459⟩,(R u109 (R u103 Z1899 103) 109),(R Z2994 u124 124),(R (R (R Z5057 u14 14) u78 78) u79 79)⟩,⟨⟨Z979,(R (R (R Z6650 u64 64) u108 108) u128 128),Z979,Z979⟩,(R Z2236 u108 108),Z3325,(R (R Z5151 u14 14) u78 78)⟩,⟨⟨Z1186,(R Z7219 u104 104),Z1186,Z1186⟩,(R u113 Z2508 113),Z3716,Z5354⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6092,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1751,Z2777,Z4308⟩,⟨⟨(R u76 Z546 76),(R Z6498 u92 92),(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1973 u104 104),Z3043,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R Z6712 u64 64) u128 128),Z1005,Z1005⟩,(R u45 Z2299 45),Z3460,(R (R (R Z5178 u14 14) u78 78) u112 112)⟩,⟨⟨Z1322,(R (R Z7556 u64 64) u128 128),Z1322,Z1322⟩,(R u49 Z2528 49),Z3793,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5770 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1402,(R (R (R Z7705 u92 92) u104 104) u108 108),Z1402,Z1402⟩,(R u49 Z2588 49),Z3873⟩,⟨⟨Z250,(R Z6192 u92 92),Z250,Z250⟩,Z1822,(R Z2835 u120 120),(R (R (R (R Z4764 u14 14) u72 72) u78 78) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2053 u39 39),(R (R u60 Z3077 60) u64 64),(R (R Z5102 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R Z6848 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2330 45),Z3564,(R Z5210 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1495 93),(R Z7748 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u60 Z2639 60),(R (R (R Z4123 u14 14) u78 78) u79 79)⟩,⟨⟨Z354,Z6288,Z354,Z354⟩,Z1838,(R u60 Z2958 60),(R Z4817 u72 72)⟩,⟨⟨Z930,(R Z6612 u104 104),Z930,Z930⟩,(R Z2184 u108 108),(R (R Z3208 u94 94) u128 128),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨Z1148,(R (R Z7120 u92 92) u104 104),Z1148,Z1148⟩,(R u109 (R u103 Z2419 103) 109),Z3639,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u49 (R u1 Z1678 1) 49),Z2734,(R (R (R Z4175 u14 14) u78 78) u120 120)⟩,⟨⟨(R u76 Z488 76),Z6416,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u109 (R u103 Z1912 103) 109),(R Z2998 u124 124),(R (R (R Z5061 u14 14) u78 78) u79 79)⟩,⟨⟨Z985,Z6660,Z985,Z985⟩,(R Z2240 u108 108),Z3341,(R (R Z5156 u14 14) u78 78)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R Z7324 u104 104),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2512 113),Z3735,Z5373⟩⟩,⟨⟨⟨Z153,Z6118,Z153,Z153⟩,Z1761,(R Z2781 u120 120),Z4492⟩,⟨⟨(R Z564 u79 79),(R (R Z6506 u92 92) u108 108),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u103 Z2022 103),(R Z3048 u124 124),(R (R Z5082 u14 14) u78 78)⟩,⟨⟨(R u88 Z1021 88),(R (R Z6747 u64 64) u128 128),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u109 Z2313 109),Z3465,(R (R (R (R Z5183 u14 14) u78 78) u112 112) u120 120)⟩,⟨⟨Z1342,(R (R (R Z7587 u64 64) u92 92) u128 128),Z1342,Z1342⟩,(R u113 Z2549 113),Z3816,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5577 u112 112) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7606 u104 104),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R Z167 u12 12),Z6136,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1789,Z2787,(R (R (R (R Z4751 u14 14) u72 72) u78 78) u79 79)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6518 u92 92),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u103 Z2028 103) u104 104),(R u60 Z3056 60),(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z1031,(R Z6807 u92 92),Z1031,Z1031⟩,(R u109 Z2318 109),Z3503,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5849 u120 120),Z35,Z35⟩,⟨Z1415,(R (R (R (R Z7717 u64 64) u92 92) u108 108) u128 128),Z1415,Z1415⟩,(R u113 Z2603 113),Z3878⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6216,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1827,(R (R Z2864 u24 24) u64 64),(R (R Z4783 u72 72) u79 79)⟩,⟨⟨Z883,(R (R Z6568 u64 64) u128 128),Z883,Z883⟩,(R u109 Z2116 109),(R u109 (R u93 Z3147 93) 109),(R (R Z5109 u14 14) u78 78)⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z6868 u64 64) u108 108) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u45 Z2337 45),Z3579,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5998 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1505 29),(R (R Z7797 u104 104) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2651,(R (R Z4149 u14 14) u78 78)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6368,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1860,Z2979,(R (R Z4864 u72 72) u120 120)⟩,⟨⟨Z936,(R (R (R Z6628 u64 64) u104 104) u128 128),Z936,Z936⟩,Z2189,(R (R Z3259 u95 95) u128 128),(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R Z1173 u24 24),(R Z7146 u104 104),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z2458 u16 16) u64 64),Z3649,Z5333⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6060 u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2749,Z4274⟩,⟨⟨(R u76 Z501 76),Z6428,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1943,(R u60 Z3006 60),(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112)⟩,⟨⟨Z992,Z6680,Z992,Z992⟩,(R u60 Z2248 60),Z3392,(R (R Z5163 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),(R Z7493 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2518 113),Z3761,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5645 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,(R (R (R Z7617 u64 64) u108 108) u128 128),Z1369,Z1369⟩,(R u113 Z2558 113),Z3859⟩,⟨⟨(R Z190 u72 72),(R (R Z6166 u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u103 Z1808 103),(R u103 Z2827 103),(R (R (R Z4755 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2044,(R u60 Z3066 60),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z6833 u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2322 109),Z3528,(R Z5198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5868 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1468 29),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨Z300,(R (R Z6230 u64 64) u128 128),Z300,Z300⟩,Z1831,(R u113 Z2928 113),(R Z4790 u72 72)⟩,⟨⟨Z907,Z6580,Z907,Z907⟩,Z2150,(R Z3179 u64 64),(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R u88 Z1124 88),(R (R (R Z7015 u64 64) u104 104) u128 128),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2382,Z3595,(R Z5292 u79 79)⟩⟩,⟨⟨⟨Z88,Z6008,Z88,Z88⟩,⟨(R u29 Z1565 29),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2678 u124 124),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u65 Z446 65),(R (R Z6400 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1868 u108 108),Z2991,(R (R Z4885 u72 72) u120 120)⟩,⟨⟨Z959,(R Z6640 u108 108),Z959,Z959⟩,Z2210,Z3318,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R u88 Z1180 88),(R (R Z7162 u64 64) u128 128),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u49 Z2505 49),Z3691,Z5339⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6072 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1736,Z2768,(R Z4294 u112 112)⟩,⟨⟨(R Z536 u12 12),(R (R Z6448 u64 64) u128 128),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1969,Z3037,(R (R Z5073 u14 14) u78 78)⟩,⟨⟨Z999,Z6704,Z999,Z999⟩,(R u60 Z2259 60),Z3417,(R (R (R Z5174 u14 14) u78 78) u120 120)⟩,⟨⟨Z1304,(R Z7532 u108 108),Z1304,Z1304⟩,(R u49 Z2525 49),Z3765,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5701 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1383,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1383,Z1383⟩,(R u49 Z2579 49),Z3864⟩,⟨⟨(R u65 Z233 65),Z6182,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1819,Z2831,(R (R (R Z4761 u14 14) u72 72) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6542 u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2048,(R (R u60 Z3073 60) u64 64),(R (R (R Z5098 u14 14) u78 78) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z6841 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2326 109),Z3538,(R (R Z5204 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1483 29),(R (R Z7741 u104 104) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2617 113),(R (R (R Z3979 u14 14) u72 72) u78 78)⟩,⟨⟨(R u103 Z342 103),(R Z6250 u92 92),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1835,Z2942,(R Z4803 u72 72)⟩,⟨⟨Z927,(R (R Z6600 u64 64) u128 128),Z927,Z927⟩,Z2159,Z3183,(R (R Z5121 u14 14) u78 78)⟩,⟨⟨(R u88 Z1137 88),Z7089,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u45 Z2394 45),Z3633,(R (R Z5298 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1569 29),(R (R Z7848 u64 64) u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2708 113),(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨Z469,Z6410,Z469,Z469⟩,(R u109 Z1905 109),(R Z2995 u124 124),(R (R (R Z5058 u14 14) u78 78) u79 79)⟩,⟨⟨Z980,(R (R (R Z6651 u64 64) u108 108) u128 128),Z980,Z980⟩,(R Z2237 u108 108),Z3333,(R (R (R Z5152 u14 14) u78 78) u112 112)⟩,⟨⟨Z1193,(R Z7242 u92 92),Z1193,Z1193⟩,(R u113 Z2509 113),Z3719,(R Z5358 u112 112)⟩⟩,⟨⟨⟨Z139,Z6096,Z139,Z139⟩,Z1753,Z2778,Z4370⟩,⟨⟨(R u76 Z547 76),(R Z6500 u92 92),(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1974 u104 104),Z3044,(R (R Z5078 u14 14) u78 78)⟩,⟨⟨Z1009,Z6734,Z1009,Z1009⟩,(R u45 Z2303 45),Z3462,(R (R (R Z5179 u14 14) u78 78) u120 120)⟩,⟨⟨Z1323,(R (R Z7560 u64 64) u128 128),Z1323,Z1323⟩,(R u49 Z2530 49),Z3794,(R (R Z5408 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5798 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1406,(R (R Z7706 u92 92) u104 104),Z1406,Z1406⟩,(R u49 Z2589 49),Z3874⟩,⟨⟨Z259,(R Z6204 u104 104),Z259,Z259⟩,Z1823,Z2841,(R (R (R Z4766 u14 14) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6552,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2084 45),(R (R u60 Z3078 60) u64 64),(R (R Z5103 u14 14) u78 78)⟩,⟨⟨(R u93 Z1088 93),(R Z6849 u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2331 45),Z3566,(R Z5212 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5986 u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1496 93),(R (R Z7758 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u60 Z2645 60),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨Z357,Z6350,Z357,Z357⟩,Z1843,(R u60 Z2959 60),(R Z4831 u72 72)⟩,⟨⟨Z931,(R Z6616 u104 104),Z931,Z931⟩,(R Z2185 u108 108),(R Z3209 u94 94),(R (R Z5126 u14 14) u78 78)⟩,⟨⟨Z1167,(R Z7122 u92 92),Z1167,Z1167⟩,(R u109 Z2420 109),Z3641,Z5317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u49 (R u1 Z1679 1) 49),Z2736,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R u76 Z489 76),(R Z6420 u104 104),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1924,Z2999,(R (R (R Z5063 u14 14) u78 78) u79 79)⟩,⟨⟨Z986,Z6664,Z986,Z986⟩,Z2241,Z3351,(R (R Z5158 u14 14) u78 78)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R (R Z7345 u92 92) u104 104),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2513 113),Z3756,Z5375⟩⟩,⟨⟨⟨Z160,Z6120,Z160,Z160⟩,Z1762,(R Z2782 u120 120),Z4556⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z6508 u92 92) u108 108),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R (R u103 Z2024 103) u104 104),(R Z3049 u124 124),(R (R (R Z5083 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 Z1022 88),Z6766,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z2314 109),Z3488,(R (R (R Z5185 u14 14) u78 78) u112 112)⟩,⟨⟨Z1343,(R Z7589 u104 104),Z1343,Z1343⟩,(R u113 Z2550 113),Z3823,(R Z5516 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5579 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7609 u104 104),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u113 Z2555 113),Z3832⟩,⟨⟨(R u76 Z176 76),(R Z6138 u104 104),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u103 Z1796 103),Z2789,(R (R (R Z4752 u14 14) u72 72) u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6520 u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 Z2029 103),(R u60 Z3060 60),(R (R Z5089 u14 14) u78 78)⟩,⟨⟨(R u88 Z1034 88),Z6809,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z2319 109),Z3505,(R Z5193 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5853 u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u60 Z1417 60),(R Z7719 u92 92),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2604 113),Z3880⟩,⟨⟨(R Z296 u72 72),Z6220,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1828,(R (R Z2865 u24 24) u64 64),(R Z4785 u72 72)⟩,⟨⟨Z894,(R Z6572 u104 104),Z894,Z894⟩,(R u109 Z2121 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5110 u14 14) u78 78) u112 112)⟩,⟨⟨(R Z1119 u24 24),(R (R Z6873 u64 64) u128 128),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2360 109),Z3589,(R Z5235 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6000 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1507 29),(R (R Z7801 u104 104) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6374 u108 108),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R Z1865 u104 104) u108 108),Z2982,(R Z4866 u72 72)⟩,⟨⟨Z941,(R Z6630 u108 108),Z941,Z941⟩,Z2197,(R (R Z3260 u95 95) u128 128),(R (R (R Z5133 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 Z1175 88),(R Z7150 u104 104),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R (R Z2459 u16 16) u64 64),Z3656,(R Z5335 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1727,Z2750,Z4277⟩,⟨⟨Z512,Z6432,Z512,Z512⟩,Z1947,(R u60 Z3009 60),(R (R (R (R Z5069 u14 14) u78 78) u79 79) u120 120)⟩,⟨⟨Z993,(R (R Z6686 u64 64) u128 128),Z993,Z993⟩,Z2253,Z3393,(R (R Z5164 u14 14) u78 78)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2519 113),Z3762,Z5384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5646 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1374,(R (R Z7622 u64 64) u128 128),Z1374,Z1374⟩,Z2575,Z3860⟩,⟨⟨(R u1 Z195 1),(R (R Z6168 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u103 Z1809 103),Z2828,(R (R (R Z4756 u14 14) u72 72) u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6532 u64 64) u92 92) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2045,(R u60 Z3067 60),(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u109 Z2323 109),Z3531,(R Z5199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5954,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1469 29),(R Z7733 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2614 113),Z3884⟩,⟨⟨Z302,Z6238,Z302,Z302⟩,Z1832,(R u113 Z2933 113),(R Z4792 u72 72)⟩,⟨⟨Z920,Z6584,Z920,Z920⟩,Z2151,(R Z3180 u64 64),(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R u88 Z1125 88),(R (R Z7030 u64 64) u128 128),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u45 Z2383 45),Z3613,(R (R Z5293 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1566 29),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u65 Z452 65),(R Z6405 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1869 u104 104) u108 108),Z2992,(R Z4887 u72 72)⟩,⟨⟨Z960,(R Z6644 u108 108),Z960,Z960⟩,Z2212,Z3319,(R (R Z5148 u14 14) u78 78)⟩,⟨⟨(R u88 Z1181 88),(R Z7204 u92 92),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u113 Z2506 113),Z3707,Z5342⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6080,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1749,Z2769,(R Z4296 u112 112)⟩,⟨⟨(R u76 Z541 76),(R Z6494 u92 92),(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1971 u104 104),Z3038,(R (R Z5074 u14 14) u78 78)⟩,⟨⟨Z1003,(R (R Z6708 u64 64) u128 128),Z1003,Z1003⟩,(R u45 Z2297 45),Z3424,(R (R Z5176 u14 14) u78 78)⟩,⟨⟨Z1307,(R (R (R Z7545 u64 64) u104 104) u128 128),Z1307,Z1307⟩,(R u49 Z2526 49),Z3767,(R Z5399 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5757 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1400,(R (R Z7697 u92 92) u104 104),Z1400,Z1400⟩,(R u49 Z2586 49),Z3866⟩,⟨⟨Z244,Z6184,Z244,Z244⟩,Z1820,(R u103 Z2832 103),(R (R (R Z4762 u14 14) u72 72) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6544 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2049,(R (R u60 Z3074 60) u64 64),(R (R Z5100 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6842,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2328 109),Z3540,(R Z5206 u79 79)⟩⟩,⟨⟨⟨Z61,Z5974,Z61,Z61⟩,⟨(R u93 Z1493 93),(R Z7742 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2626,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨(R u103 Z345 103),(R Z6252 u92 92),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1836,Z2946,(R Z4804 u72 72)⟩,⟨⟨Z928,(R (R Z6604 u104 104) u108 108),Z928,Z928⟩,Z2182,(R (R Z3206 u94 94) u128 128),(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨⟨Z1140,(R Z7096 u92 92),Z1140,Z1140⟩,(R u45 Z2395 45),Z3635,(R (R (R Z5303 u79 79) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6028 u64 64) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7851 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2713 113),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨Z479,Z6412,Z479,Z479⟩,(R u109 Z1906 109),(R Z2996 u124 124),(R (R (R Z5059 u14 14) u78 78) u79 79)⟩,⟨⟨Z983,(R (R (R Z6652 u64 64) u108 108) u128 128),Z983,Z983⟩,(R Z2238 u108 108),Z3334,(R (R (R Z5153 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z1200 u95 95),(R Z7258 u108 108),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u113 Z2510 113),Z3722,(R Z5359 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z6098 u64 64) u128 128),Z141,Z141⟩,Z1754,Z2779,Z4444⟩,⟨⟨(R u76 Z548 76),(R (R Z6502 u92 92) u104 104),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1975,(R Z3046 u124 124),(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R Z1015 u24 24),(R Z6737 u92 92),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u45 Z2304 45),Z3463,(R (R Z5181 u14 14) u78 78)⟩,⟨⟨Z1329,(R (R Z7580 u92 92) u104 104),Z1329,Z1329⟩,(R u49 Z2531 49),Z3799,(R Z5410 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5802 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z7710 u92 92) u104 104),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u49 Z2590 49),Z3875⟩,⟨⟨Z263,(R Z6208 u108 108),Z263,Z263⟩,Z1824,Z2843,(R (R (R Z4767 u14 14) u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2090 45),(R u45 (R u29 Z3115 29) 45),(R (R Z5105 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z6856 u104 104) u108 108),Z1095,Z1095⟩,(R u45 Z2332 45),Z3572,(R Z5213 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5988 u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1497 93),(R (R Z7769 u104 104) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u60 Z2646 60),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z360,(R Z6358 u92 92),Z360,Z360⟩,Z1847,(R u60 Z2962 60),(R Z4836 u72 72)⟩,⟨⟨Z932,(R Z6620 u104 104),Z932,Z932⟩,(R Z2186 u108 108),(R Z3234 u64 64),(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z7127 u64 64) u92 92) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3642,Z5327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u113 (R u65 Z1695 65) 113),Z2746,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z495,(R Z6422 u108 108),Z495,Z495⟩,Z1936,(R u60 Z3000 60),(R (R (R Z5064 u14 14) u78 78) u79 79)⟩,⟨⟨Z988,Z6668,Z988,Z988⟩,Z2243,Z3352,(R (R Z5159 u14 14) u78 78)⟩,⟨⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z7363 u108 108),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,(R u113 Z2514 113),Z3758,Z5376⟩⟩,⟨⟨⟨Z164,(R Z6126 u92 92),Z164,Z164⟩,Z1763,(R Z2783 u120 120),(R Z4608 u120 120)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z6510 u92 92),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R (R u103 Z2025 103) u104 104),(R Z3050 u124 124),(R (R (R Z5084 u14 14) u78 78) u120 120)⟩,⟨⟨Z1025,Z6770,Z1025,Z1025⟩,(R u109 Z2315 109),Z3495,(R (R (R Z5186 u14 14) u78 78) u112 112)⟩,⟨⟨Z1353,(R Z7597 u104 104),Z1353,Z1353⟩,(R u113 Z2551 113),Z3826,(R Z5527 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16800 ok16800)
