import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1071984262045827152) (lf 57349)) (node (lf 1384489) (lf 9298059818845317169180) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 117660629778496) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069))) (node (node (lf 11342520453) (lf 3375485) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 131951999451166) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 1130534357481406472) (lf 14832672909) (lf 14832672909)) (node (lf 7315742763) (lf 9002749775282748817420) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 10537312403) (lf 10537312403)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1130531059885998102) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 108862657576996) (lf 16443662515) (lf 16443662515))) (node (node (lf 990878240020267148) (lf 117660831432790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 900815591442022446) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 141303352131776) (lf 1153012775078117412) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 1134992876461064220) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 123158724870216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 129751499767816) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263557) (lf 954870333855924252) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176664260750) (lf 7084333443002902364200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449665551) (lf 1130485979371716622) (lf 7449665551) (lf 7449665551)) (node (lf 15906726061) (lf 130851414065166) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 12348686392) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1335331) (lf 6198817663272125448220) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 11677974574) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 972885282054144068) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1153049059096592422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468516) (lf 7822194193255813709854) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 1080981566769725526) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 828737103596027912) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154370575) (lf 1080953531370700830) (lf 3154370575) (lf 3154370575)) (node (lf 925741) (lf 7379562412976084877352) (lf 925741) (lf 925741)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 8523735143) (lf 8781695092272004923406) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985488007) (lf 1080969474624847936) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 116559775957036) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 16375832692) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805928259798) (lf 118760544075846) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99517413531813) (lf 92369446043676) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1130534361642156102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 7969885260326791331908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 7315234859) (lf 9297978755151535980574) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 738675560167014408) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 8560262102494514708488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435924489) (lf 864785690750451747) (lf 5435924489) (lf 5435924489)) (node (lf 31339638579221) (lf 9298113868637915480104) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 1130522263658627092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695761) (lf 108861718052886) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118759605059732) (lf 1135017070347386952) (lf 118759605059732) (lf 118759605059732)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1130534359360454692) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 134154915053656) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811084653856798556166) (lf 6715425576528734748700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 8855401025763917086774) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 1130534362850115672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1062958370958999622) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1099008059235991632) (lf 1106053)) (node (lf 57727112241189) (lf 9298113862040845713436) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1008911878103760960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 7969633025762309292040) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 1134993975972691998) (lf 7449468943) (lf 7449468943)) (node (lf 120959836651660) (lf 10403020812) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943787) (lf 140746884251660) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 783720901618548780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130537656955863062) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 134151425392676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 7084306415907579953182) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 13422805064) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 17180983304) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246859) (lf 13087506460) (lf 10537246859) (lf 10537246859)) (node (lf 4362461229) (lf 8855220874082240544808) (lf 4362461229) (lf 4362461229)) (node (lf 12322920488879407022094) (lf 1130493675953225742) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980517101) (lf 8781388847497343172622) (lf 16980517101) (lf 16980517101))) (node (node (lf 10671546515) (lf 900819985864613942) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669463) (lf 7896071249239915102252) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 2056272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 135252279214136) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 417827) (lf 7379409283991684235292) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1130533261996294212) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 891813886658396216) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962452104) (lf 7084333437505344225310) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 138553498501216) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 882780299124572168) (lf 16577847527) (lf 16577847527))) (node (node (lf 86871016292486) (lf 1134993975838007326) (lf 86871016292486) (lf 86871016292486)) (node (lf 925761) (lf 9298023796645367906344) (lf 925761) (lf 925761)) (node (lf 14430134419) (lf 1107970730014720014) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268774) (lf 9932767252) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659209) (lf 13087801408) (lf 10134659209) (lf 10134659209)) (node (lf 101717107974313) (lf 8855401020266358947884) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 2097179) (lf 14564384969) (lf 14564384969)) (node (lf 1112522164304265398) (lf 134153707094086) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229469349) (lf 7822194192156302082076) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1135006070600597556) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 140754334302278) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 1044942872669454404) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1130504670667014152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 81373255860236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 900827139401121836) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 963862687690440744) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1130538756333289492) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 134150485868566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 134155988795496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 96218610196615) (lf 7822239228152575868956) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130533264412213352) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 8560262136579375169606) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 9003056061838852423768) (lf 1597573)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 138551351017536) (lf 5839052807) (lf 5839052807)) (node (lf 7852564549) (lf 90169080578056) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 7379472340983537303592) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137633420) (lf 1130512367516958732) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727060930661) (lf 90169483231246) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14295408773) (lf 11677491246) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508519) (lf 7896017206044386557996) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 11141341222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329300565) (lf 11140726822) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 8855446057362144362542) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130534360702631992) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 882796791798988838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 131955623329876) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 774706001822973982) (lf 11610988677) (lf 11610988677)) (node (lf 532527) (lf 7896017203845363302440) (lf 532527) (lf 532527)) (node (lf 7584096337) (lf 882790748645785614) (lf 7584096337) (lf 7584096337)) (node (lf 15906676909) (lf 7969885230639977381902) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282224791) (lf 12214362166) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 9298023798844391161900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 864790092957876276) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 108862053679174) (lf 778271) (lf 778271)) (node (lf 3211543) (lf 1062950674377605176) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 8855220868584682405918) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 16107159664) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 1080956280485314600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 8855337967672552390696) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 16845537300) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436235950) (lf 134150351650836) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14563860617) (lf 963880282359513160) (lf 14563860617) (lf 14563860617)) (node (lf 12416639145) (lf 123156845821996) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 1130494776941264932) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 15570108496) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 774704906270769180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 130852286480464) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 140750642348100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 109961766567966) (lf 130304812884133) (lf 130304812884133)) (node (lf 614411) (lf 1130512367248523272) (lf 614411) (lf 614411)) (node (lf 128108474212521) (lf 9395896332) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7748434236364146507923) (lf 11543085091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 131952670539816) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1130494776001740822) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 8560181045397803286550) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 91269867634726) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 135255768875116) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059360903) (lf 7822284264148849655836) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 9076843028238220197958) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 1008892086894460956) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575462789314) (lf 116561655005256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 108860778528776) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 8855211866882985787432) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436399631) (lf 1130522263121756172) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091627) (lf 9530114062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 107214061682734) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 810742499382820908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 13153894427) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 135251071254566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999886538786652302) (lf 1032259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 131953073193006) (lf 8389107757) (lf 8389107757)) (node (lf 2072797) (lf 891820488761327684) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 1062940778772955174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 6641602572536254922782) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 8855446079352376918102) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 900806791725080606) (lf 3154370575) (lf 3154370575)) (node (lf 368681) (lf 7896026211044618059816) (lf 368681) (lf 368681)) (node (lf 6510223433) (lf 85221681266702) (lf 6510223433) (lf 6510223433)) (node (lf 8523751535) (lf 1062927584633421838) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429905047) (lf 900825483422752832) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 16846258284) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 65427854778423) (lf 134153572876356) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 55528894341157) (lf 7084306414808068325404) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 116560312827956) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1153049060304551992) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 7379508364282998194206) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1130481580922486792) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 1062924286098538504) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 122889) (lf 92369916510248) (lf 122889) (lf 122889)) (node (lf 16308953267) (lf 7896161319033439420456) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1130511268542185492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 828743700665794580) (lf 7584211053) (lf 7584211053))) (node (node (lf 14564139157) (lf 13423108168) (lf 14564139157) (lf 14564139157)) (node (lf 12953526441) (lf 1080958477025542188) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 16509747280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 7895990175650529263644) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 109963377180726) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589652184) (lf 17181925456) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 1153040265016705092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3342711) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 963857190132301854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906463941) (lf 1044920334828765192) (lf 15906463941) (lf 15906463941)) (node (lf 1049465172316979368) (lf 134149814779916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465157) (lf 1135001672419401772) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 1134999473530830888) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1130512368188047382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 9076843001849941131286) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 14362001475) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 7822320302841473335342) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 141304157569248) (lf 17181884534) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8486322024707362447522) (lf 105563585773596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940559313576148996) (lf 116561118134336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 1071975465952673872) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 1099005860212703312) (lf 286725)) (node (lf 2751782949) (lf 8265096193911231774748) (lf 2751782949) (lf 2751782949)) (node (lf 13490495621) (lf 963875881829974080) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 9002641686692668473352) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 9298239963929923944478) (lf 7449468971) (lf 7449468971)) (node (lf 15906414733) (lf 1130537656016338952) (lf 15906414733) (lf 15906414733)) (node (lf 7449960523) (lf 8560036924712169029644) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147925139) (lf 954858784151855150) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1130533258909286422) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 11006509092) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 8855392014166615818286) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1130538757541249062) (lf 6510321693) (lf 6510321693)) (node (lf 1157563658807279808) (lf 8560118002699601379364) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 6346436652957855711262) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 130851011411976) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 963856087936163868) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879407054918) (lf 10403037198) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091621) (lf 134149948997646) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 9297978762848117375020) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 16845946950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 127555697705016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 1135002772065714222) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1130522266879852612) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 7305793459875714990136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 8264916051025648255006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 1080950779504255006) (lf 96217938911371) (lf 96217938911371)) (node (lf 532521) (lf 8265006128515753967656) (lf 532521) (lf 532521)) (node (lf 16309199059) (lf 1130533258372415502) (lf 16309199059) (lf 16309199059)) (node (lf 8523735087) (lf 101165002326036) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532423) (lf 12885426211) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405154423445291048) (lf 9298113870836938735660) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14564384981) (lf 16846323828) (lf 14564384981) (lf 14564384981)) (node (lf 135805928259766) (lf 127556637229126) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 95119098552453) (lf 6420241642551826022428) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 131953475846196) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1130537660177088582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 8560181070686570725444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 7822284265248361283614) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258756) (lf 1130493675550572552) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 9076842994153359736840) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 663565) (lf 864785697394393132) (lf 663565) (lf 663565)) (node (lf 31339638464533) (lf 8265105207707556298792) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 1130531059751780372) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 10066984982) (lf 7584194665) (lf 7584194665))) (node (node (lf 972878684649324680) (lf 109962102554696) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1007679) (lf 7379517380278345973806) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 135254426697816) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 8264952078723155656732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441906360) (lf 117659958689846) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892581) (lf 1130537661385048152) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 1071965570347958342) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1108016358136594512) (lf 1138821)) (node (lf 3825541159) (lf 954848891365916700) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 6420241649148895789096) (lf 61026049777679) (lf 61026049777679)) (node (lf 129755929673868) (lf 1130493675819008012) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224444023324234301610) (lf 8781316789903305113614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147990677) (lf 1080971124630487086) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 6715425585324827770924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1130538756467507222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 135250937036836) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 16107044931) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8855401021365870575662) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 138001057972280) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 8781695104366632828964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 7379454321087469649950) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 8855401042256591503444) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 1134992876326379548) (lf 11610988683) (lf 11610988683)) (node (lf 385069) (lf 95668786282536) (lf 385069) (lf 385069)) (node (lf 6510223433) (lf 747682759824424974) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091565) (lf 8781478919489890746382) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 14496235547) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 17181376568) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 7822131141761518780444) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1130534361507938372) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 8560181064089500958776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7379481342685233922078) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 15033417824) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 1135014319085289502) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124835161132335144) (lf 864783495888109608) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16309182611) (lf 1130538755930636302) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 118757188632596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12416376981) (lf 1135012667535679552) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 117659287601196) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493385) (lf 2097307) (lf 123709622493385) (lf 123709622493385)) (node (lf 1024123) (lf 135253218738246) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 7895981168451274506268) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7822284278442500816950) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490649) (lf 138003205521488) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 1062957271447371844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 9298023791147809767454) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 882790748243132424) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404841) (lf 90169349013516) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 954857684640227372) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 8855446054063609479208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 10403102742) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 135249997512726) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 1080980466318344259) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 135255500439656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005338443943) (lf 100066027552796) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 1008906380545622070) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 8781623065464292442182) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 9076843038133824847960) (lf 1138823)) (node (lf 57728185999399) (lf 963856090620674076) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 12885934144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 91268592222216) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 7822194198753371848744) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436432455) (lf 85221547048972) (lf 5436432455) (lf 5436432455)) (node (lf 68727060930605) (lf 91268994875406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670933) (lf 13087653934) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508503) (lf 8855247897879028072492) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 16845684774) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 127554489745446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014031999119) (lf 16912449603) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 1810645) (lf 1130537659237564472) (lf 1810645) (lf 1810645)) (node (lf 3416479) (lf 891803991053746214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 9297915704756752678942) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 138552693194836) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611119757) (lf 810734798842003486) (lf 11611119757) (lf 11611119757)) (node (lf 7583834159) (lf 8264952085320225423400) (lf 7583834159) (lf 7583834159)) (node (lf 794705) (lf 1130511268139532302) (lf 794705) (lf 794705)) (node (lf 16980484269) (lf 8560181040999756775438) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429708439) (lf 13087719478) (lf 14429708439) (lf 14429708439)) (node (lf 9076626847213796245654) (lf 864785694911365164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 15570526312) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 127556503011396) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 7896107282434980642868) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 138001997496390) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 1071957873766563896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1135039055949430896) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739465) (lf 11275624488) (lf 1006739465) (lf 1006739465)) (node (lf 12148170899) (lf 109962437656616) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130493676355878932) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407344877742) (lf 135249863294996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14564139159) (lf 963880284506996808) (lf 14564139159) (lf 14564139159)) (node (lf 106115288703145) (lf 9298167914032467279916) (lf 106115288703145) (lf 106115288703145)) (node (lf 1008925627905638600) (lf 1130504672546062372) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 15838576720) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 6715398554930970476572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9298023804341949300790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 138004682096720) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9298059819944828796958) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 85221278613512) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 118756651761676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1080956278002286632) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1130504671606538262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541484) (lf 972859988790345750) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269899) (lf 1135023662652096579) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 137999850012710) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 135255903092846) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127005875364007) (lf 7896071240443822080028) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 12214845494) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 1153056757825585222) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 131951865233436) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 117661166649416) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 9127460872) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 1335363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 94569274638376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449747471) (lf 1130534357749841932) (lf 7449747471) (lf 7449747471)) (node (lf 16175177963) (lf 118756785979406) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 864790088998453300) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 7084369473998944649260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 13154607172) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 17181229094) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999903581552459926) (lf 1597566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 9298239972726016966702) (lf 8389107741) (lf 8389107741)) (node (lf 1810589) (lf 1130512371275055172) (lf 1810589) (lf 1810589)) (node (lf 3547567) (lf 1071947978161913894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 6715389548831227346974) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1153012773199069192) (lf 7986798663) (lf 7986798663))) (node (node (lf 253967) (lf 900827138461597726) (lf 253967) (lf 253967)) (node (lf 7583670313) (lf 8855256902879259574312) (lf 7583670313) (lf 7583670313)) (node (lf 7583965257) (lf 137998239399950) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 1107963581578215438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985488019) (lf 954868679756505152) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 900814491930394668) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937160) (lf 15973179502) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13798700558169410289718) (lf 135253084520516) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044227608610) (lf 7822176177757792567324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 123160269340830) (lf 1130531063107223622) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391773) (lf 1153055657374416952) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 98966650126366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 1130485978969063432) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1071931485487497224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435940873) (lf 783720904101576748) (lf 5435940873) (lf 5435940873)) (node (lf 16308920467) (lf 8265096200508301541416) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 1130512368053829652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1098959680724140052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139145) (lf 13422362691) (lf 14564139145) (lf 14564139145)) (node (lf 864792845495992488) (lf 138550008840236) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 1130522264732368932) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 2097232) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 8855220867485170778140) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 116560447045686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1044953871208480856) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 9003056050843736145988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 123155906297886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13624713357) (lf 1130531058946473992) (lf 13624713357) (lf 13624713357)) (node (lf 1080992019110232232) (lf 135249326424076) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46731190509573) (lf 94568939765804) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996881045) (lf 7084333445201925619756) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 85222218137622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 91270471270436) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 14362894422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 7896107279136445759534) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569216) (lf 6789149506826970382372) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 8486285992611741450374) (lf 9298023790048298139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 954868682575216704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1098997064119550032) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 140753058463824) (lf 155655)) (node (lf 31338833174565) (lf 8855392004271011168284) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674949) (lf 8855446067257749012544) (lf 15369674949) (lf 15369674949)) (node (lf 7852597349) (lf 78074452492296) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154436111) (lf 138549069316126) (lf 3154436111) (lf 3154436111)) (node (lf 15906611341) (lf 1130538755527983112) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 8560117989505461846028) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 963865983540813870) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 1071941933532561430) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 116559910174766) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 140754334040102) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 1153022670682914852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 6420223629252828135454) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453701) (lf 1080973870188331080) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888517) (lf 10940022812) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 7895990182247599030312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 16845488142) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16175177957) (lf 135249460641806) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832446984199) (lf 13087703092) (lf 47832446984199) (lf 47832446984199)) (node (lf 101717107859607) (lf 819749698637578284) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 655387) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 129754720993336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 7379517383576880857140) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1044942876092203076) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 882806687403638840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 94568603549726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 14362329174) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 1153022668803866632) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834153) (lf 8855301938875533361192) (lf 7583834153) (lf 7583834153)) (node (lf 14295916691) (lf 1071941932995690510) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 107762072190996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 12886237248) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405158271937314856) (lf 954857687458938924) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 123709622509769) (lf 16510050422) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928128694) (lf 129755660517446) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 125905692598437) (lf 6715389547731715719196) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 1153030369411907652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 8265006123018195828766) (lf 7315234853) (lf 7315234853)) (node (lf 972888033719779464) (lf 747682759421771784) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960348811304) (lf 1153049057083326472) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 663561) (lf 900814494413422636) (lf 663561) (lf 663561)) (node (lf 64325255864357) (lf 8855401018067335692328) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 1130533258775068692) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194641) (lf 118757322850326) (lf 7584194641) (lf 7584194641))) (node (node (lf 118759605059720) (lf 109959619084355) (lf 118759605059720) (lf 118759605059720)) (node (lf 94905178124558540946620442) (lf 7896026214343152943150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130538757407031332) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 17181638744) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 9298122883533751631926) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130538760896692312) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 1107994367903793222) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 140753863868496) (lf 1204357)) (node (lf 2751782921) (lf 8265105201110486532124) (lf 2751782921) (lf 2751782921)) (node (lf 5839069255) (lf 9298239982621621616704) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 82472499068936) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 6641602578033813061672) (lf 96218744414351) (lf 96218744414351)) (node (lf 129757137682572) (lf 1130494775330652172) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941613) (lf 82472901722126) (lf 1941613) (lf 1941613))) (node (node (lf 14295474325) (lf 11677319203) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 17181212708) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777399830) (lf 16107724912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 117659421818926) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 1130522266074546232) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 8264898036627138740254) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 117661971955796) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 7969732104954111623176) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 85770363232284) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686701) (lf 6715425583125804515368) (lf 7583686701) (lf 7583686701)) (node (lf 7583965257) (lf 1130494775464869902) (lf 7583965257) (lf 7583965257)) (node (lf 16175177901) (lf 882783597659455502) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 8855301941074556616748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 14496784472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 108864805060676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 7895918118056491204636) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1130537660042870852) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1153030368606601272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 7895990176750040891422) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 1135030259856408672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 95668115988618) (lf 86869874860062) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466419) (lf 7896107275837910876200) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1130485979774369812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 127553281785876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563860629) (lf 105561572507683) (lf 14563860629) (lf 14563860629)) (node (lf 106115288719529) (lf 963864886713696300) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 2097403) (lf 15101272277) (lf 15101272277)) (node (lf 1040507) (lf 17181491270) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 94568469331996) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474265) (lf 138004279394384) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 1071964470836330564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 864777998329970718) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 1130511267736879112) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108608430249) (lf 101164465455116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 123156577386536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 16845553686) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 17181098006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286299) (lf 14228414548) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 891803996086911014) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 17181769832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707719) (lf 9297978754052024352796) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 131953610063926) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1130537662458789992) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 1153040265150922822) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1153055659521900632) (lf 1204359)) (node (lf 57727112241161) (lf 8855446047466539712540) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 1135012667670364224) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 101164197019656) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 7895981175048344272936) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747531) (lf 137998105182220) (lf 7449747531) (lf 7449747531)) (node (lf 13429788193594314408036) (lf 107761669537806) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 99516339626117) (lf 1135002771931029550) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258007) (lf 98967589650476) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881943) (lf 12349300792) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 130853024677926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 122606218043535) (lf 16913031292) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107765) (lf 9298167915131978907694) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130538758749208632) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 972868784883367974) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 756691607272882206) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 14228111444) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 747672310303211528) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 819741998096760862) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925743) (lf 98967321215016) (lf 925743) (lf 925743)) (node (lf 925777) (lf 891797947900542990) (lf 925777) (lf 925777)) (node (lf 9298240007368016167084) (lf 972855590743834638) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 16846225512) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975162455) (lf 129755526299716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29140078370853) (lf 711654511487467548) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 972886381565771846) (lf 15101321431) (lf 15101321431)) (node (lf 3293463) (lf 1098979471933440056) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 783713205037154334) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 16912466044) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 972852292208951304) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 13087604776) (lf 122893) (lf 122893)) (node (lf 16308936883) (lf 9298059825442386935848) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1130494775867523092) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 17181081620) (lf 1974385) (lf 1974385))) (node (node (lf 12416360585) (lf 1080973872671359048) (lf 12416360585) (lf 12416360585)) (node (lf 12953526453) (lf 131952938975276) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1130511269615927332) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 15972810832) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 7084333436405832597532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744825) (lf 864791192469504054) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668572) (lf 138005084799056) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 8781623064364780814404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 116558836432926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 137997836746760) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 127552744914956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 138549740404776) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 1130511268676403222) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541480) (lf 1107967979624726550) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 9298023799943902789678) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130522264866586662) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 135256305746036) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338427527) (lf 8265006121918684200988) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 1135007170112225334) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130538762373087342) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 1044953867785797712) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 138548935098396) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 9298122893429356281928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 118756383326216) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 878288799225069596) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 6641611585233067819048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449698375) (lf 1130537656284774412) (lf 7449698375) (lf 7449698375)) (node (lf 132507057873069) (lf 127552879132686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327059) (lf 900818886352986164) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 16845930564) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 107764488110136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999903581552459918) (lf 138546921832515) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 1080959576537169966) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 107762542051396) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 140748629082150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 7084324430306089467934) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 1008923972731666518) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 7231952413996934955016) (lf 7986798631) (lf 7986798631))) (node (node (lf 385039) (lf 954849988058832926) (lf 385039) (lf 385039)) (node (lf 532525) (lf 100066832859176) (lf 532525) (lf 532525)) (node (lf 7584096337) (lf 972862741193359374) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 140747018469390) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 963875879145439267) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 7896161321232462676012) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346960968) (lf 16846274670) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 135805995245751) (lf 17181474884) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274378863047984037892) (lf 8264898035527627112476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 8855401024664405458996) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 1153056756886061112) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3260777) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 10402988040) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1098953083654373384) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 663567) (lf 810742501865848876) (lf 663567) (lf 663567)) (node (lf 8929043885775664726162) (lf 8855392010868080934952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 85222083919892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 9003056024455457079316) (lf 7584211049) (lf 7584211049))) (node (node (lf 101165137297544) (lf 13423370312) (lf 101165137297544) (lf 101165137297544)) (node (lf 516157) (lf 11543756844) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1044925283906158628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 127557845188696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88858040197222780681601030) (lf 95667980976156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 9298113876334496874550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 1130531064315183192) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 972886377069412422) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 8707709974640019669132) (lf 9298167906335885885470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463885) (lf 1130533257969762312) (lf 15906463885) (lf 15906463885)) (node (lf 1080992018976014504) (lf 6789140486433576091660) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 7379481350381815316524) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834291348) (lf 137998776270870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 1135024762163740739) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 8855337970971087274030) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 141304157438144) (lf 7969741127546529169444) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8486322021408760414342) (lf 864776898818342940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940565910645915652) (lf 8265105220901695832128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 76974940848136) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 1108004263508508752) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1071986461069115472) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 116558702215196) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295801989) (lf 123158187999296) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 7305550239107557474312) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490266249) (lf 3441021) (lf 13490266249) (lf 13490266249)) (node (lf 7449468967) (lf 10604232734) (lf 7449468967) (lf 7449468967)) (node (lf 129757137682628) (lf 140747891343368) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726091) (lf 1098955282677628940) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 95669054717996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 1130534358420930582) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 129753378816036) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 954858786970566702) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1130511270958104632) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 8560262117887677497380) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 6715371534432717832222) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964805) (lf 138551887888456) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485289) (lf 8264925063722461151272) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879407054862) (lf 738675560569667598) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057823917) (lf 17181032462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256777044238822162438) (lf 864791188308672547) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1269840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 134152767569976) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 7084261378811794538524) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 7896026217641687826484) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1130531062973005892) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 1153029269094957112) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 774706005782396958) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 131956428636256) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 925737) (lf 105564391079976) (lf 925737) (lf 925737)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 108861583835156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 8265105209906579554348) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 16846340214) (lf 15101272279) (lf 15101272279)) (node (lf 135805122822326) (lf 130855172161606) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99517145063557) (lf 7084324429206577840156) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 12080627764) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 1130538759688732742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 972885277557784644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 8855301933377975222302) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 1130494775062216712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960214593576) (lf 78074720927756) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1225023080049508360) (lf 900814488306475052) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64325255864341) (lf 117659019165736) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007239381) (lf 1130537656821645332) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 127553416003606) (lf 7584161873) (lf 7584161873))) (node (node (lf 118759605043336) (lf 109964250038344) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564861) (lf 8855256906177794457646) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 140748495478820) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 130857453863016) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 7084369465202851627036) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 963870384271835190) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 140754334449752) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 140750776565830) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8781695132953935151192) (lf 1335429)) (node (lf 7046766631) (lf 8855401011470265925660) (lf 7046766631) (lf 7046766631)) (node (lf 6912925767) (lf 1080969472141819968) (lf 6912925767) (lf 6912925767)) (node (lf 7315693605) (lf 8559964864919107715080) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 7084324435803647606824) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970471896088716) (lf 1130511268005314572) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930667) (lf 675618014800035854) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 16845668388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 101166210285606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 1135039058432458864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 963865986225324078) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1130531062167699512) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 1153022670817132582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 8855193846986918133790) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 123159530176596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 8560027915313891016712) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246853) (lf 107212853723164) (lf 10537246853) (lf 10537246853)) (node (lf 385065) (lf 7379508369780556333096) (lf 385065) (lf 385065)) (node (lf 663625) (lf 1130504671069667342) (lf 663625) (lf 663625)) (node (lf 16980484325) (lf 891790796914212878) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 14496522328) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 13153992772) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 8264852999531353325596) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 9298023803242437673012) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 1130538759554515012) (lf 1040479) (lf 1040479)) (node (lf 3162391) (lf 1044936275599687736) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8264925058224903012382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 138554572243056) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 891787498379329544) (lf 16577781959) (lf 16577781959))) (node (node (lf 95668115988614) (lf 1008898686447255592) (lf 95668115988614) (lf 95668115988614)) (node (lf 3691421747) (lf 8265042157312772997160) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 10403086356) (lf 1744981) (lf 1744981)) (node (lf 131957436268718) (lf 129752305074196) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12416376969) (lf 107215269642304) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 8855446056262632734764) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 747687708499165220) (lf 14564368585) (lf 14564368585)) (node (lf 2072827) (lf 14496235600) (lf 2072827) (lf 2072827))) (node (node (lf 6641602578041397330052) (lf 9297933718055750565916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 8855301946572114755638) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 138004547862608) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 1098986069003206724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 7822320294045380313118) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 891797947497889800) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 108861046964236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9298167911833444024360) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130493676490096662) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 891795194960723990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 14227767363) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130512369261789222) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 134156257230956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875314855) (lf 819740902544556060) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 1080963974583681078) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1130538761970434152) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 8781695123058330501190) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1153055660595642472) (lf 1335431)) (node (lf 3825541157) (lf 123155772080156) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497927) (lf 7896161336625625464904) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 107761266884616) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 8264916056523206393896) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747527) (lf 972862741059141644) (lf 7449747527) (lf 7449747527)) (node (lf 13429734148749317144620) (lf 108861181181966) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136348821) (lf 95668451393582) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 16845832248) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 134151559610406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 855771350710796430) (lf 1335422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 1008901982499110958) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 140754334187576) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1044926379995037734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 6420241643651337650206) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 1135023662786642004) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 7969741112153366380552) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 864777994370547742) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 7379517376979811090472) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192777) (lf 1130512367651176462) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1044913185855504398) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 100064014393398) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 8855337969871575646252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 15838961772) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975031351) (lf 130855037943876) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078338053) (lf 6346436651858344083484) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 900818889976905780) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1130522267014070342) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 140749837041720) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 7084360459103108497438) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 1130480481410842632) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227529) (lf 1044909887320621064) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435940877) (lf 1134999476013858856) (lf 5435940877) (lf 5435940877)) (node (lf 12282388627) (lf 900812292907139112) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563844233) (lf 1080973874818842696) (lf 14563844233) (lf 14563844233)) (node (lf 12416622761) (lf 9298239971626505338924) (lf 12416622761) (lf 12416622761)) (node (lf 761939) (lf 891802896575283236) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 16375513168) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 7822203199355556839452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8855337975369133785142) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668568) (lf 138005219033168) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 9002983993249698086980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 117658348077086) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 1130522262853320712) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461608) (lf 129751768203276) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 11275321384) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 891797948437413910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663525096) (lf 8560262110191096102934) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10478020865789331144716) (lf 14362632278) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 864786794422992942) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 17181868148) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6715398561535624495238) (lf 8855301932278463594524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565910847266882) (lf 109964048269376) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925315) (lf 1108019656671526939) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 1062968266563715152) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 10470015004) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 963880279876485192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 127552476479496) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946263563) (lf 900827138327379996) (lf 1946263563) (lf 1946263563)) (node (lf 1071952929991475342) (lf 6715398561528040243240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698319) (lf 698140415144149006) (lf 7449698319) (lf 7449698319)) (node (lf 16980484331) (lf 129751902421006) (lf 16980484331) (lf 16980484331))) (node (node (lf 47830836371475) (lf 12080021539) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957911) (lf 8855256905078282829868) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 13288128539) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 108863999754296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 138551552360572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 138550143057966) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 138001863278660) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8560262118987189125158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 7379472335485979164702) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 131955757547606) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 7305739390291907379208) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 963857187447791646) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583834157) (lf 819747499614322728) (lf 7583834157) (lf 7583834157)) (node (lf 5839167571) (lf 1130522263255973902) (lf 5839167571) (lf 5839167571)) (node (lf 8523735147) (lf 8560262105793049591822) (lf 8523735147) (lf 8523735147))) (node (node (lf 118209782145171) (lf 1008911880586788928) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 8855392013067104190508) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 16375513115) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805189939383) (lf 13288210502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414891845003001860) (lf 8855193845887406506012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1071965573368102982) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 891820483728162884) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 3020251149) (lf 100066161770526) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 16845438984) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 140746615816200) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 106505) (lf 810742495423397932) (lf 106505) (lf 106505)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 137998642053140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211025) (lf 101165136543766) (lf 7584211025) (lf 7584211025))) (node (node (lf 118757323341960) (lf 1135017065582231619) (lf 118757323341960) (lf 118757323341960)) (node (lf 499763) (lf 1135001672554086444) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1130531060825522212) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 130856380121176) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88859811120685952419553314) (lf 9297942725255005323292) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922748) (lf 8265105215404137693238) (lf 140750441922748) (lf 140750441922748)) (node (lf 942183) (lf 1130533263338471512) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 1044943972181082182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 1008893186406088734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611397) (lf 1071941932593037320) (lf 15906611397) (lf 15906611397)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 900815593925050414) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322458773) (lf 7822203208151649861676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1130522263792844822) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 846763051944411276) (lf 117656200593475) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 1157563658807279808) (lf 8560036937906308562980) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295834821) (lf 8855401031261475225664) (lf 14295834821) (lf 14295834821)) (node (lf 8929278100447367282850) (lf 6124949611188743929864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 140751984590928) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p32715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46368b1805710be462e03d87a3908a1e8a19ac64f00d2107a199c33306e20cd28c4c6190cf1442e0d1910aa2ff06948bf5187834a0c4410981e3225a19928c2c519083d460e0d2821103c2460689b807aa2ff18cc02e81e288330fbc20c517d834a03a418781e322f7049c3ee87b390d61eca185c06f08390c1e1858369060d45e62c591778b6a1742854c075215145d609985b90a4d45ce086859709ed45c628b8418975f45bc5d78399161945be1c7838907162c5a8b6d16d22de3c1410e8f22a2df08841148efca2db387c70a821f1c213b567bb8f0d05d23b528b5c713140d1cbe2a585d08e531cbc2f38728a2d3163c8b3c7710ba945963bd85d6a2c718c433151618c52075a8afc0910169457637e8726a2b71bf43128726a2b30f2c19651578bc617943655155822e0c128a9c091018d1d1e3a7877c8e8b1d142f78746a18306b40ffc65103fd17661e390c08baf17642af85d6a2a322643fcc365100a1fe28a7c31b10f7224c3f5c87b0fd545363a18741065614920c2c16d0309452e2db85d0a293130c384486f90fe21ba8a3c091019145160d782530045450e18881e2a2830f1c1ec513f802e17fa89ec3e700c2104a438c86b10e144ee1688384a27306b432685fea26f1b443cf51358462193403381fa8f9f1f3c899c87f0f4144c6330912f83c244b636888588fcb21f43f2512b81c639e2894c80f10fa1e7a893c01500360322892c449085e31c2891c251053544866c982e319cd447e26c8887104721ec411511d87da117488dc04108111c0e2ff87510e0615ea441c6410ced1e4e4418793223321242e143f987ca0fe288bc87d101d445688a8f1304063c1288ac21b041e3bea889c311156d06f60d181bca2230a6c366510f8c8219d237fc7510dfd44361f2860708760fe237fc6ff0af5442e1718609006a06fa884c607087e198a3f6c3430fb221f43f65107a20e038c06a8e98a20f399c06e8e70a20b1c843b15103826616e40cf5051879a4142880c59307fe122287fc16b077e03040c750fd8e3a1c5c2ff50fb90962134400419b82de066a3b2c5990ec943e63a787630eca1bf430f85fe87c706ac01f862705f208dc0ea43e187c60d9c1f040218992008400a85270a4a193c20e4789803600542dc80c88f0f001c3c48786884301cc21050f78b8a1db487ac88d108d10861f785210c9e1082879c1ad064a08cc0fe50f18dba18b433250ef8c1206f2277c4e509de15ea876c64703f943ae16c8384a1d3164c24650e785a20cba3f7d0e10fdd1fc643587f0a1cb0fb40d5804d0045438e260857aa1bf437c29d47ab88a21f5a002c00500021eaa662ccc7198a15ea405c84510151eae07f87ab0a75438643f87ce8faf191486d47918f221f5a04dc1730135437e42e883590d620d286ec2e71771106e1f7841aa1b70fbc20e50d98c96194c14e50cf87de433a86bc1c300451e6e3e585c50f36213a86ac36b0541431e00d81468f83431c3e050d38d6e0a82825c4a50f2e1f1a40ed04b1039434634286c8a19f194c20e50cd8ca207f2865c1ad03fd408e2c89022a1930eac0c150c7911e211a862c1050222008a861c5f50e4d430612882a08307165c0c150bf8b2613d285ec64f21770fbc21050b9905e171285bc35920f942d61f786530841428e0b690a2a16706b432981fea1630e8c1ef50a186b22bda43ac16d2141206644788188f5b21ac3d6486590ea2192857c6fd0e4942662c684888f5742643d550ad8e9e1d92855c87f101142a632981fca14f211c413c88f104d42963dd88488f2f1e5c40e482fa07a2122415c84d105d1e563ca882aa12305b484850a38b3642861d08184a13f202c42287d4a13b0e7c83a509b9012426643f8832a04b166c812509782660592848c59d21214256404887f10b5424e0b78173019142461d78184a11f1a1435a47e98fd221ec443508d84a20a72845c6430ce919f62f187428cf719ec2f1867ca11317bc2fa86c8a10f178c2f286c8a10b1e644445083813a1a3483a50818c921d0a830c39720c141fe3a685af0d721da283ec39f07b141ee1ac83d8a0f30d548155077835e06c41c2507584a209ea839c74f075a1acc3b350558e964152838c0630112002c064506fa0b20f4a836c7ff0f7722143dd506b83820e9413a419d818a0672834c7ff0fcf22143f3506787e20fcc2bd450f897e143a832c0b1039609f2831c0f30e1613da830c5890d261d6282fc2d120bb09441d28384a0b705a42c48178a0b340f43ff5057874e042c80e50558b121d5a829c11302cd41460b781310335413e30c8674a09b189420450358f9a1b4643e87d88d9f1b3c2f686d0819f02ec81a40cd819a004c06748038f36200a825c86d112941261a8807d026a0592823cbd906762ed2822c0eb0045410e04b827aa08305bc0ce503f898213da81ec885110540ee03180c8a06b1d3481a50398ffa40de44787c0a06b16c40b586b907861db40c79033912e1f2642687c8911b223c4465031813a09ea817c3d906d20cba3cec88d112a1e743cb8881103a1d642ac84a6a05b0d4c815c39d07b140a61d28276a04f223444787fca04b05b40599023875606123ccc7990f794086258901f8b4617120c1c16d021a060a80ec16d0305406e0b48583071a05e280cc16b0b4e0edc0c645c9810e059a2e3c473090d15562e485550b8d) (ReplayFast.packedGroup 6 0x489632091b4a44711d404d4d579aae35642bd522186f20cda90fca5f067a296a90ec78d0fbd486e2b58488a43342548fd5217a25a47ea90ac6050cbd484e02d82850c6607828fdc6070cc14796325841e9f171b9c36f8f8a85c346948d5425f84be0b841b251e38c0a199a7c4c6e70dca3e228eed18f0cf54706376867aa343421c8875197a11247fa8c7c77707c146362db9040a18f431c05a51878b2206027bfc22504163dfa8c1c64d03f545ee3d68006a29b194c20f51318c8a107a3cec74b0f39133683384cca25f19448a651058c66461a877c055230543b621b918ca0c318cc898488f8c06478a442c633225d21f631991fa90ef19248d0486d80c245ea435c43323c9215e18890ec90ab1b648ee485387da465a426c0612381212e1f3918e906301844184845834643ba421c74f220905e60b48178831f05ac0c7475b8e961d6a0ddc1a3037506fe0d181be82f705a40bd417782d205da1fbc3e507ed0ff61f283fc832305ac0c8418d82d606320c5c16b031507960d281e483bb06940ee441387ce104a0f0c1a503c1077e0d281de833b0f3c0ce476f8e9a1dba3b5c74d0ed51da63a68768900b1d2c83047578e961d5a3acc74b0eb11db63a6876c8f9720143e547bf900a1efa3f1c84d0fc51fee426884a849f1fec127478f8ff61e3a3d2c7fb0f491e36422878c9027211440947b5908a1ed23d3c86d0f4d1e2e442878a86cb22141b247f5911e1fd2420c86b10ed1e1643e87848bc3215c2f0483f90aa178241ec8530bc11576421855c907720f42ae4839907e15723fac8390ab91f8e420855c8f1720ec2ae43658fea0d92127c7e3049d001e3c580068f0b1e14003478d8f1a001a3c7c78f000d48462fa86b4a3a705b48e9520f8c9610628bcc53f22f146ae03091aa866b0fbc19a51bd886a46f2185c3ef061545860d59160a2931d448a4510382de440a3b2c74f0ec948362d890fea217087c885507d878e41f2811c16d204503c60b880f08e131d44384425b835e096a0fdc1ad03f507e60d681f882ff05b40bf418182da06020c3c16d030d075e0d581d683ab06ac0ea41d1835607420e9c1ab03a507de0d681f68d171d4c34547638e9e1d8a3b0c74f0ec1107e1f7841e85bb06c416e41cf8356073a0ccc16f0331067e0b7819e832f05bc0cb47678e9e1d9a82ac39b20a9433603890cca3c3193c8f050f380e243ca859c075216541ce2cc9072a4170de41b9832ea3f31304291517f8252008a13fc43f22fd078e31981a523f2078a13cc27906d609fa84dc45321b514f688d909b0a79482603490baa40f193c86d5135803602d2898c20f2261417e03487f78c96436a3dec45707de145c19a42958796417a147c7bd06ca21343fb41fd8462019c0d691350c9a0a3c14a81fca40b193437586c8a407019c11891b08fc31fec3f051e3844a478a8e5c2132395480623a848c83fb07f418ec31d070944be10781a521e20a1c89747b78df6142418b87b6a3ff19243a05131834a0a1c36e9130a3fb44b433051958132032a8bfc037221242548ca4879842645fa3dbc1270e7621e43db51fb8426450c8fcd12d0cc543360d6832b219947de2b8852ca36306b48d851718c9e45c28fac4d923d72124410c885104146561f2860723291bfe1f391ea899b1bfc2bd80ef099942d603a90b4a34346843a051f3834a0a2c0f043fb87ca0fea8f8c6050cc547be0d281e2a397069431991ca83ff01c40d6832b03fd47b6014807aa3d7140c209519d834a46728f4c06f2175479e303862d0dba19828f2c60522c546c632891b0a3c71b8c3304809901201ea8c2c073230947861f780730a42107a8bec05d22f9477e2c984f6a1ef191420ec3ef00d21072876c21100aa18f4876487f8b4a43da431c87f10c54776133860d238d476e00d80d0a2f70c5c284917b235546a630d91a890e71f8438a87fb10e546a627591a88fe7223c3f98364a3b31bf43a04831861e46aa407c80f10fa20c429d51d787de191422c841ca15306b485450eda2861bec39d88790fc113f60d690ec89f313e42b084fca39301848e4483781d2134c093853b0f6e1fec41b51d58c321bb4441440987da10228e9c59703011f9632186768fb31f943ec51d186d60a6a8e7c3c5065a0da41ec51cd8c8e08d48dac45f23691ebe01b84d301d20fec093880710fa1eba8e5c30f03c5472631d91a5228706948a151c78cfe1a5a8c2c64507de11548c251c58be217cc011431f863e0e128e1c281019547061f38317231e46ac8d2d1a5102546fe240847b0af546f602b863a90f31fec43c485190fe21442f051bb8d7a31428dcc1ad03f946de3228451236b186c33c51b3834a01548a1c63d228546c619381fc8d9b1ba432086cca35f1ba486851a987da46a2899c7bb0f8520268998808a35b05f408c51a9809646a28d5c1a50c7e078a879c64721e546a622d84088c770f9c31d85010825218643087e0a2ff0c3c17387ed22fd469e00480190c4a13a420451a5908a1f7a8d1c56b090d46862fa86ca8a2b19243a485f50da5144e28a85130af5467e88b8858a33b0a1c0f0511b87ca184426883fa8a570fbc229911a8a5314a42b4852aa19f01d4867519b8a8646662608526a32f1bf431285fea32b134c1fd51938c4a13a488e504d87da41328c8c31722fd21863fd88610cbd463e31d85090825)) (q (ReplayFast.packedGroup 6 0x4f162b8856b0a4d4f0e0c793c18f82170a9dfc397014605ea536c5a50b4e29b29decfc91cae10ac7ef53bb884a10f471f53b983ce0a7a9dbc1ed06654ed61d78762a73716749cd53b38c4e075a9cec59d27390a8e1a881ed047d0a7e1518373053d4ec608691d2a7030e9c9c053af8d52121a9d6c1e706654eae08684f4a7530f2c9d3c1e7274b482c14e53a3826e05929d0c61d03ad4e7e2c89056a73b042c9cdc3af20394e662da85470ba14e5e1e3829ca72b19440fc5393899203c29c8c3c720f54e3e1d09266a71b00f4044479d8b660f0c05d84b50f394e2e1d1877526014e261d190aca70f0e8c3ba83dea6f316cc1e1873726f14e161ce835507b94d9e8f0914d065d221e9b38886a7070f0c2d9876c8f3b1ae43ce9348a703042c0bf537f8c46074a18cc0f306314df61e39078a6f71c14076537982461dbc8198190a1a702dc8695377873a4c02989c58b26254dd60f3829ca6e70e841ee53718ee60f829b7c6270c461d9a9b6c88d26914dae1d7818285db1c4c176536981e6136a9b3c82309b94d960f891588d3b1a9c34e85fea6c70ee43b553498b5e4d22933c3c524cd4d861ca87130ead4d7e1a683d8a6630eb4998535d8b1a17429adc5b107864d229acc6470ce94d5e35d876ca6ab0b4418253538ad612329a8c62108111fae2c89023203a010c053810100450bb61ca82ed0ead1f163f587c4a69f151c2eb53318b1e4cc29a6c88d0ed94d2e26280f0904b1efc41253318ee24cc29a4c6b90ed94d1e1ac807d02c94d161cd85890d1a1d629a1c10b06091d760e093410eba09da9a0c1c106054cfe1cf931ea67b130429243198e160c120edc1db06314cee2da85470ba54ce6333848ca66f044c182533580da008a999c07d04914cc635590aca65f22243fd85bea65b16dc82851518e9a1cdc1679150a6570f0c3b59329a066063a993c64f08314c96361876ca64716c4091840d209606423f4c737187d0bb63f482ec894f1db440e84a68fc71f8c44b5321904613628a8d1510edd4c7e1e383dea63b0f1c15044e389c615ea98dc59124794c6639b876aa62f15a427953138b6a4c4a98ac35907c14c4e29f85d2905720ac44b53118c9e1072987c7310ed5074631381d0a61b01240e7530b82361cc4198530983ce0a6a983c79709494c162c88184a60701cc20d5301878a0d3c1ee52ff8f4e1f1a894c055086a18fc03d912908254af630a92bca5fb085c88d52fb807e074a97cc139244f11649134343a58e0b941a1511b80724b1c84f911aa08b01ac82252f78c7e0782076c0ed05b949b6036926ca5eb1b9c33251db80d6476c0a352f38dce1982978c06f0fed4bbe01688092235184626b8610a48f13fc1869246a5db42ac975c02d25a1460e0369182a5d318cc33152e787420f62972c04503a54b8e2278408a5a718a496952cb80924b2a8d6c04323594b86314804d25154b7e038832523714b76024862705fe075296dc8290a154b6601490eca5af182495e4689878a41e212dc68904b517d62fa85e50e554b56304862d0dba4a7c95e52d3809a10223d6c7ad037d4b4630383f8a59f013494644f1809613c2966c61325794a36117928ca33b18e48ce52cb84721874964c2f703a94b1e1728613037d4b1630a83f88d1711cc34547ef85a20cc21a1c7ef06851eb63d680fe88b7186c22d8678a587191422a867884df0bd413752c18dce10bc33052bf80c6024493852bd8062098c0de52bb806e0b8c0df52b980ba0c3c8f752b78a3248aa95ac82310754ace31381d4a53b00e4214929d037d4ac616883cb06614abe2af8526a55b178c86d52ab8bc6074a954c3a520e94a9e089903ea54b04b407852a3847600fc033928ca54318740e9512d878e40b2884c20f248a44b4884529fa1c2216c330529da1c2216c8b1529b8b1613d494cc5690ba14a5601c8615252a0b8c94bc80d0f2206fa94ac4d307f54a3e10d843f251d4a4e171910b0fde0d12137c26f039d4a46281842d082548e63209238a51f18540de909f07f54a36323861d251746e40fd81d5052a074a944c62903a94a1e1b9827aa50b18a40e952838dfe140c4075281807e073a93fc06908b2022293ec06923ad1eb63d687d2a4f7010422f808895730ce4199830f157149e608583a70b36407293bc0390c1249d6330927390b642ac1fc52178c66485a8f6c633042a0782248c055042a47b2245c48b0ac61242938c63f00c21b448e181e0a4df1ab4378526d852e49ae32690caa3070a5c8c15219a4324922934c4cb0e0a03c237fc05f0dfd499e1a783d8a4cb170c3c58848a4c70b4418052618ca207ea92fc2590bfd497684a8664a4b703c40115257a4ae3a4292cc6410c2e1ba433b525781ba3c0a92ac6050cb9494e30186e10cb9472e02e91caa4a3192c85d524f8b1613d290bd2130dce485a926c6070cc5492e2c68486a49300cc88646118c220fea923d1ef234a104a922c28503c1490e1b38336a48315ac2ea523f8c8619e291ec3a1203948ee1e48196a33f467c33252398dda19d291bc23500ce022291ac64323b13e0e0d6864d2372008c7bfc2d701e13dee7bf8f83041e3dea919c59b03013bfe78084251dfd48c627a85710911199e2b585d08ccb199c2ed8664a45f16dc0cc522d81d200bc046878689e313c4826522b80d2106a914cc1b02462f62913c0692261) (ReplayFast.packedGroup 6 0x18c92b8ca31b4219040684ca382e605b405a825d06f632e46dc47ad9a6e50f42418dbf18de32d43d68089198a0fbca1b90930482053c6998d11194633ac6968d1b0c6601748844cc59a6e05cc0b680b504ba36fc637837b1b4235b46ae8da51973185469d47ada87a34dc0b9816d016a1a843d6806900ce018c65c4cb59a6e50f43d6817302da02d4358867498ff185401c8cc498df31fc637806908ae50f4a184c938112056c1204c6f80a231746378d211a4e12648498ca298df018c6378db101ba32d2637c06319460dec637806700ca013ca1e8d3702da05cc6498c8901ba120c05a8dbf1b3a097478186071a75324e1f3837b1a6e10a42178d9d1ae233ec310911d0906069490984eb19261f6c9168cdc98df31bc6994dbf82da05cc13980b49b733664a0b8d9c9adb05b40b980b504ba35b43038d3b2126329a6b6d093196134ee01c8d6c997334eca148cb9227e36c2662c61105d24a5a637c05118de118462e4c6f9a6e185c6dc93591b7234dc30b910f18de31fc03180d181a215e42b785670aea37446df8499198903461bf8375053a0342658cd9d01ba32c2653cf0301ba329a63fc05118b931ce01c8615037931be0288c8918e600ec6374c739a6e36e430b91c50ce931be6378c7f18e51eb60b681730f5936e669b86ef1a9503460b780cd285232e42508db080a303440288d209a770dfc1ba911081a303440378db880a30144644840b1a7642e465c9429227f12846e850b982de371603691469a770dfc1ba816f053a03342058d3a9b730394a05405180a246bc69b4db5803244fa6b6c3f9213e06f267bccf723161f5269dc0d9197133de30a92ba80a334dc64480511a6611242218cf6901b06ac022802280a334cc072805101a201bca0540d181ca424ca054051991234dc69d8051005a120c68d405186f634dc0b6817300a2039405a80d104ba09cc4068db51e0503469688cf680a334dc1bd800900a242ac96880e519ed014602887a100f501460b9816f00ae01540288d6d01a232d26dac791108934ee64480e51a7637426b3c009212534ee69b8cf706f600b48f38d158c0e49ca67bc4831b39321e85c875886f734dc1008c8706f633dc11382191ab90dee1bd8c5c9a0b17443bc4c87990e080467bcc89193f011464f4c8786f60804630864719ee333c6434cf786f6318410082190c8e359c667c617283d33266dc842b1b4932f609c8160993f188c13981d286f7327c688806706f6080464493f72839327e1bd820b1a2920de32191b486f708042b7857502aa056c0a7837b193e06b48d894190a4e32f441b914d1b4233ac6908d2d199e346c6a2805f281d20de0d69419029e056c0aa817102e6108c04191c5004646e41f7830d19d63484667805f1a3634b42818836997b0dfc1ba816f0c8e07ec92c8c89228e0a8264fc37b0402509c64f8083238a185c0b681732876322264fd43d01110dee0a7815b040201fc031806700d2509c2b785750a4a0dfc1ba837b0c2e496491f82a5066e327c6888cbd196a37146df8db505160c5c2828b64997b34ec2508cbd1992140c18b8b650d862f9a64fcc9f19ee128468253f784e64fdaa1ec03b191150ee33b87ad8d5a02d2309c61305d21eb2961c239258550e601d8088a86f05c40b981ad00ea008aa1ac2f709ed50ce2a88547083150c68e290daa85f16cc0c7542d8c060854330542b8b120e6c3ac5039a0720f4aa14ccb9093612646df4cb98af215bc2b385751972331424b8cb4a84f34cc1078d109aef08341138d76a84b0a14545517ba2f603faa11d09523e150866358c78a57b140c8944ddb80721854a1092bc9b4336846ed8429087e36d26d0cd991b4a10cc6d04ddb9bb636e29fed3fd1a35376e2138ddaa843427c1fc529fa5ae182494f53f7807e4fdaa0fc6ef0ced507668682171a29506e22992f08d9b1a14366541982e205cc1f680410045505e24c8cb09913349c0718c88a82b0b9454651af8c8246baa09c357047d31fe24b8c7ea823191c33b540f89a6203a861d0c30d6940d681a919ca81b19043644c6b98de10a4635540b81b232e2a04c64b0d910c961928248a5af086c96b540780ae104aa02c6852271500e3178662a803015c10e807aa38b05c40b991c4955b0b8c1888aac8daf1b5c32f53ff85c62a329fecd21085234ca433c6e31a65034614b80d09017202c43353fb8b4e4f0a6bec64703f532ae6558289050a35f2655c5790ade159c2ba8cab27f30a1c66253f782e205cc0e981ab0bd2008a9fac38d1a9f0edc1e94c6198c2080c10c8c6498c3353c1068c608bbb177432f480b90160fe29f9c21b253e21129f8d0e110b6197a421c5950752210a407c501101e18ea970c65300ea4b829f7c1e706a2091a34dc69b0d4a17fa9f6c3f307de14929f5c1af035a0a6a9f4d09100864e6a0a1c13d0286008a9e5c6a90b3213042a083ff279613cc2e390fca7cf16943a681690b061e2a351c3ed07e2121a34cc6a30d3217fa9f2c7190e3e17fa9f1c3cd0b7205140cd53e18bde178c39553df88da119432290baa7bb160c9df53db879a04c40cb41998b7204cc0cc53d9894a20b63cb882ca7af16e4099819aa7ab1aa424753d38b064efc85285c2a7a312cc2d193cf8b064efc85285c4a79b02ec259818f0f8215529e5c669082a118a9e4c62509e210249e3c0af030d))) (q (q (ReplayFast.packedGroup 6 0x538e634822518f5536ea6d8b92a9c31c9418154df856a0abc57554dd8cd617faa6dc2af15d9536604783a507b2301aa6bc6430e854c3e2d683c3235e048c98754d5a9aa08741088efaa9ab384c1028e10a9a7534c10982111c3d534e78982291c25534617883849f033e3c71d821d1f01533e3cc8d5ca99b023c60354cb807609d2a61c2510536423405b86b7298650baa64c06724c1531e03391b8a4d7019c93554c58d7645fca61d033270553062d59356839b1a9c0e654bf816609d2a5dc0f3297d52ce1c78756a9531df479554418e8e3532999c22d0535241e12883a90d561d9c17c8276811f023c50a42558e6247f2047c2c3011e0d5c576408f811e0954359944084ab023c1d48d2d0d560ac41d4907329520704a5d94b504ee0c04a5980b1015606bc12a8103120e4f94011866b266552fe04e8176a97b1e041d48d2ca9771aac6b854b982260c1aa5bc7310d6e1dbaa5ac1c104f132f61a58cbca9670944a58c3a90eb943e683390f8a95f071c18054ad838e0c1aa55c721288d023e0478c488ecb1aa43b2408f811e0d5ca54c2c315d94c962d79324a94f018c035815ea94b054c0cd54a3a06e0edca2454a1a8622262a4cc137082e14a2a4bd1fd261f40cc0c6530ba3fa4c2c0c6513fa5a628b62b08571091d023e0478a15857a2d42047d497011e44fc128838f1429023e625913f0586525c04742cd87720b32047c3b9074a0e3c04782d1145a07040f391b10602052411f4a2d87960b4412889bd293222443e1930f145a434e9c190d3285d4c3e1e58131261d023e36a8251074a023ca4fc1c1290f1ab413b408f87720a041c789bd011e521c1e9530f866216bc987549d9a96353414a4a15859250fca208a1520d61a342c4809d0eb2526e8428d5ca93340f43dd85891aba1d6404e868d25514d4e2af9352a92f0e940859492a8af15f482b517f8b66515a89fc2b117250b36440888b049f44fca18412f825e45fa047c589074a09743ff82cd0f7640f46ae90550eb2023c305824ea92b018c0445493816605faa48c1292695523e257840d094952360b3816100ca0222434c543098245ca340c5890eb1093e340824f10d21a5a166c7ff0ffa1d2c0b48319059a1fca82ec17105a64172a45c589073652240bc5475818a51d29e3c115278d52268429054a90f2bb419f8be8a90b41040489452a9071c941824107820e045401154818b26512aa1dc673287545561d39154a8ff050c0cd547d88ea514aa3dc2b105922e42a3cc09d1ab951de1bc836b06fe497aa3ac0c3004551ce0e48087049151c60818022a8df0c0c182946d8092074aa35c3a520ba41dc16a85fea8d3164c1ff940b09e5519e1cc8589280242143ac546581320244244546385860af454b545d853a5174150546184ae0a9292fd07724be0e1252ec3b707662972581c2b1057a2c0aa2fc04522bd517603691b8a8b70b541c2545987da0fbc23154578172063aa2ac8650fa151161d29444a8a7066c820945180d6032aa27c2c305622a9a904c46d2412118aa26c06703ed512e1ff8486a89302ec2d8818ea88f0ffc2a784f8a88b09dca21c2ef070951061d282b1059250fc5c881c127a950fe16182c915d550ee0f38087048d50de12a868aa863200c1e953ab8a9e4eaaa16c5ad031d50a61db818ea83f0eac059827aa83b0f341c25417838235c4180540f824616b40c6540b8ae2121aa00c589277d4fde4028589210a4efa9ecc1c90bfd21463868850839b0e940e693d584a209da9e6c6c50d8e17fa991c3bb264521fe3a6887ea79318cca1653b58b464f329b0c43528014a3e01c928ea53b185494e52c18c624b0290cc43b2431485e21d9216a6af0f049ab450f8b42143a9acc60528050a8e03e82a298df16649ea4c6b98de31aa995c5b326554d0e1d39342a6830e949a044918896124296ac21b25a94a4602f9290a48b016c922424f834e093a8fec5b323f946be1de91ae9abb0e6c6ae52c580724b1297bc06125ed4cd62c293608c2300dc308426f808a09ba909c20f242545c61f791709097017c4255319879246320cec16f03394c261d0818299f7188c67d52d187de50da942c04d25094aee2ce93b4a29b01d48a65161809a458294bd35b21ea4082939c3c927ad48b62db854d0ba547f61e1876a86330e6c2c487bb207a05e418c9054a3db0ea40898721060946c60f39158a35f16ac98c518b8b364f228bdc587277d44fe2d99037111a0634189876aa21f16942e147eb87561faa884c1eb0d8e423264cc5a10b06170a64bcc99192e15ea85cc36704ed424e1d381829ba30234017917a9b7f1dcc8584db98b6e1ddc2ea4db18b86369687a876a8a1f14c42874d9d87964c226ccc131079a0cb26b8c37906d2070413b4d6d853a0a8404893349abb16240bd4d3b86e60d9c69bc6ad04f534b635987649a231cdc60d4cfb808a09cc0eb447f88f211fc2bd4ceb805a181c8764cdd8b5212fc9ec850c998b00ac30490ec996b01548f642718c4609c40e94cb188be43da653caab05622b1a406c17102e62032651c5170e8931be21b84431b31078e8fe81e081a30c3c0f1405180a2034462e47ad9a3634b42138d2081a31eb4644816f228e3224a1e8d371b7e0344211848302e605b405a825d06f632c465c8ca68f5b01fc068cc89287a31bc69b8dbf09061eb48e2806900ce) (ReplayFast.packedGroup 6 0x1c0e3278702ab9f4c54603547d8ad651f2ae6c35926e1572e869888097d70eec1e18beaab9309341c88364a83f1ab4a0f475b872a1d6aa4bc3cb03ce0f0c2d991b1292e0cbaaccd08f0d0a5662adcc1c32b7154ae00e80172a55571e2a785c8ab8b0eb41c24d9983ce0d446cc555faac21f0a82dd55f20b5570e0a8819aab83189439554dd8cde5372063c01d002e031aadfc01b002a032aaded0bf22b613daaddc68d04f156e605882748e0f1c1c26482dcab6f0eb435994df20e5563e603958f17d156d616c832eab67079c1e594c285d70b3c17555b183ce0f2c846552f877254ba384c4cb0e1156be73680e31e4156b69eb8744ab570f3c2f985f90d9254b2a66d4cd17d156a62f985f90d91434e81b888d21a5569e1cf9390ab4b1adc3b4535f878a4d7a2f6c5ab0bd934b61d68d2cab4755748429334ab430e6c44888992b3f5584a18559d835606b4120559b838602c413c55998bc61b2a83dc39f079241eaacbc2d7066156561e49593873e0f7aac8c6a90ec1563e19d8bc0a43b0f9c90e558d896a128aac4d037111a50bc9c180b72b11562e1b58dc4aaf30904abc8246ab131adc15255878dfa1d0aac2c6450bfd560e33983ff0a9e11b2ab3c70b2acd46b61b48330828b0f340a25135808644d48d655818dfa4f843a1521d80c2487497b53a58796079c1a695810f92225c8fe93830e621adc9d25581869a0f0c2d9942f031a02dc08d957daafa3672abfc29d06a255f61bc91b0aac30e6cab0429185ae46c212dc29104b555ee05b8d9caaf300fc9d955778086457a8a7c3bd0e6e453c8d7557581ea03e43c750c38c3e430aab9c1f1053555c6128907504ee0114ab7c61d03a955b681b942eaad740dc446930b06f2434aab4c251210622443e190d2aacf06cc17555658d1a122aab1d5350ae24402ab0c7bb207a416c1739054aabf0ba482a555d8726161c07e8178aab7162407e82ecaab31ffc1d9c3b307a5420e1cd85890f7640f484150d38786434aa07c3bb281d555e2f18726a10735748418758aaab0ef49a452898f7605e23e2c04d25110c6e09185ad06361f140c655538c321c9aaa8c24b0fe5553e1e383da8f7f16241cd87bf1ab9537e13d8277172301149594aa7a9be2e44553554daa261e02aa5c04500860c02aa4c3a90ec9545e5f4950d9896533639b8c3aa70b54343fe475d878e36fa047d4cd0eba023ca8b83c7270a1dcc1d49391152d55161dc9348aa77451c037806308cd51be1d4946f0ecd37161508dc505393ef63a28fbca9ff007c00880b4a9ef16cc1e1818ca87f0ea439085950ecd50be1e1942e811f53fcaa28355011d4e062c9848f0ae213ea047c08f299940ae1d39380811f545c04783cf20552caea94803f0601023e624875d2a9250fc04783492a75023eaa4943f011e2994047951707960b443ae8c09165627d41d3938103ce53da595c08f18121d74595951707960b44a00930b0f715526344943ea703042c9729380aa8f17bc33b5545857a301aaa1c39d228150fe93c875d287e41e4a8b875d078e50fe0478b2b179a29944fa943f280138ee1098e3aaa831054235553f84ae02a4911553d8c3a1864183553ba8c62b0e5618b2aaa731adc05b829eaa6f1504260953587fe42faa99c61f0d692b0e15c8ac2aa6301c414f552fa9421db2a96c1af035a0a72994d383078616cc994552b81924faaa94c301283a074aa93c063228d549631186b48edf07ac14f45ed8e6e1dba18ac5ed0d69050644681410d6e4e0a0a0c74d077605ac81b888d285e0c5405b87f304960a8209dc1410276008aa91d52100e20a6aa2dc3bb28910c561de85b323fa0c540c64b4f8ea2516a575c043008a0c1a54bcb4f152e0b045754b4f85720b1c5a7552185420a6c32691b8a1c7164c871551f9c3e384c1048e10aa3b0024065425b812e096a9e3c59b074e4f1aa8dc7bb277d52be264857a822b0e9c08a94aea5cb50749728300aa1f543c5cb55178eba2e4c1558b50a61716cc1e19037111a4c2aa0ec3010c4e0c129ecc2d128392c0e581951716dd455608b9155060e0b549ec546f8606188ca3750cb8482092403390caaa3302e499555138b32544aa8bc2b12a2b0aac59555138d521d9aa88c5990ecd543e0678a4eaa1b22348fe54ad821e52b2a85c64721955426023915eaa0f454c004915ea0b3416482a55058b26121a0a2c5b9028a067aa81c64f0e8554063288742a9135224a0054ff8eba2d42445c3c920f11efe3df888aa9a7534c70a8f0f042a3c8aa7ed06d07a550fe1dd94f4980b50fc56182c7180953ee33486f0894f16bc25354eb9c2a039479054db80c6019c14d475d8eba53329b2c13526c9527e1bc82f304ed513ea278ac3055e2dba3aec3a5293e536c1a983d906a60e941b883730eba0f82a22c74f074a511413b856705f21d9aa6dc35529b50bbe1d282ef29d5536e83e94daa9f317c42fb86c8a9ef16cc1e182d1065e53b4a4bc7310236525aa6cc7730ec92e4615782c71721527e04794d9293e0f1c60354f58f7240dca24409b8ad6029c04d54f38d863a82a78c39b20b5527e0478c0706aa53c4a6c8373074a527ca6d54f18ef20f82a77c4291c9d530e1e194c2a9db0b4419654d9811e536460354cf813a533a445c88b0eb553ae1368384a9b30d54a6c54e9910222348d754e78ad2066aa72c2871ee5)) (q (ReplayFast.packedGroup 6 0x5a6e8f8969b1b9637943739104ad37464c6fc91052d331b9c6ea56979b6e47c48c98dc2ad2b43c497a8dd2ad2735d49098cbead23181c3028dacacf30e8cb3c568f80ce08c4044568d841e01840f1568b84ca06f2b44c05b041e0a140f1568780ce00fc1168088a27b181c21491629fff191433c41e38c66078a77dd51f0442085477d4fed8d7621fa7ecc3990d26321a7e2c0bb1f0312ccaf94b918b6e0f240cd47cf84ca08643e7483385f22e422efd2830a06177c29d871510de20ca718c5df0e291fb63f691aa840b3e0410882051c611f667ec8fe71f8a10e47f642cb8fb20b2a7ecd13d1fb210947ff513d881610b4b4348558c7e44f2405c03310162152b43cfd1084e3f9ab42c2e51f9d3ed67818fb51db30ba476c56839dfa3c3c1038e14ad0314c464c55ffabfe4d8ab3fc36706d247848a6832cacfb15c42b184f2acf700549c65439802650e26d2c5a51b49427e2c984f2a01b3c0c80682e51f6d07ee03381fa8a7b134429e43fda13e0ff2a3fc3c928fd59e63ba8762a07f162c29f903e905f16242df882f20a9559604e9564a66f0b441a59336acef0e7c93354d987465362b3ac64508311c7634f868a8d5f1abc38e8766910f4cd43898886ace70e4c0bc419187860642a55c11329554eae2cb93aaa8770d44a1d4cc5844233129b0c02b26c1485e1079216ac970e34b25429186a20a42a56c357295952460829490a64b0f04992522d8b1648b2384c2db0e1159c61bf80510d1a0db413d566f80563c0a6b6d52d1ad945461de91509573046c55c47b780c21eda3d7c3e50f5d321e2c08c86a6cf01cc9b354fd871a53f29a6c5a5269a170ab36c5192cb558ce1f781ad2c65392e725843b1cc159ae18184f1060159a61cc8756accf0e5c0bd56658f7658f2b31c5a50b4e28d2b25c3972c9534466888bd8a9fb53f40bd42d382060b4ab20c61b2c8159862d285a70b4229e2af4c0b92bd140c618c8d5d06f240c26d8c5a7078636c2b2fd6150cf1597642485c4acb701cc20f40138026002405a56598ca617fab0cc5a70f721eec81b88492bfb063c06e85c4a19b43342914e05ac3238140728e98abdf08841038f969c1357f4af780e51c1157beafe8eb49f3f3f0472595ef1cc138de7cf8e61041e38daaffd5ff112d36966d285c4a69b4d34423565785562cca584c2b1057a2c22b2ac37106ce0c0ab29c203043238d2b1dc1ab2c7559462ce8766ac9f0ee443f4a018b02160c500564d86f20b44a2e564b87362cc296ac44925a95926262814689cf0b54273564788863f1a9ecc16f27b15916355943ea9c7538c11182271b1d041e083901cac871e6ca175641808e1022b1fc3f30bf617c43a1852cac7b0e340bd4fc19f823f4c2158fe8ac7706bc13b55ef885239427e0c43708863f02511d5ef0586288ab1cc68d00a158de68a91fa85a713241695635ac6a271c15889c2ac6b0af44eac2ab13a958ce329869aac6304e4a76562f9e423d441148e1aac5b186430e83029f3f08341138f9eac57186c20456298e6e3002b13c38d07162732859c3c5078e42cab12ca750a6229daa4fc3a5293d588e622853118694f961d493e50ecd58862d28db0ac3f0c4455e4f7d8b32121a716cf7d1c6e080c7164f7d843208347be561d8b36121aae3c3570226571ab0ac1ab2c29586e2d3879b03154bee15e82b111b54a9631192fa85a70b4c952561981b2037470d56178e460c0a273c71b2291138e27384e2941316042c1857f141151c60219470ac2b06b411f56139fba3fd421b8e54867f29a419f8a309bfb0e341c5838f139d03860708dfd2c2639c292dc155029e496ab09c0d31c3537f606b80db1bf95846034960f807e0222070ce991cce038470253c18b4e4f040c65443807e525217ac2f52885583658d93d313cd0bde0af82f702c9582e02e80d0abf757d4afd5609ac1239c406f8e1aac13038c0728dfcabcf579c60056078dde119ab02c2d3020603c2b01c1330a921492b00c06b00da53b2511c2bd144557e61558b6cabcb5794afc4f1585120a1478a55ff8ff61712afec0d901ba3952afdca3d05562922afcd5f9055e0aac54755f995f60ae455055f78bde178c39254e1835606c4a7054138382504a512d5f705620b0c51255f794920abc51454e18bfa17aca7055f5857a0ac451b55f38b4e0edcaf8c5c50f82063aaf7ca29057228f2af6c20f25ed57ae5fc853717ed0cfe19f8a5eabd30efc9fd55e78a622fe29e1c5a7076e4f0aa41d41d2905579615e82b105862a2aaf1c5a10a15005600a8009023156ee2fd85e90e5529fe1dc83b714fd1a061cd87bb207a3574340809d2b75578609a81f1066544de65a913709215476313872699ef00b467b47cf80f61f3c0de417fa2c2075c3118486821302b4084817e8017002ca8e55df829e066aaeec00b00120322aedc241047e021c33a431b87760cf4167831a90f70d5c0e38081047d17b616783bb0635076e1de87370bda21ec0ed5579a46a55e2aecc16902d626ba0c0c59b02120602148c12b0521573e091914ea8ff16e4a3f54938756524aab4c39f078e55a2602c341180d2a5e54b95cf18092a9e1e094c514f52a5e54b933f2b9e2a9a104c2091cad575e1de85eca2ff0f048bf55d58b72466254bd5cf152d55ae1e5956aab9f573c1648c46830302bc0c055d3871e1d62ae8c4c70af5) (q (ReplayFast.packedGroup 6 0x341a4a9c3110a122f8a39dc38106ee0a741be832d1ad233cc6c48d91062e14246a1470f83560df41bb832d03be091c30e85150ea61d4492685ff048e0fbc1be8377065a1cec387895316c632146e3842b1b5d2d8e4998311062e33ca4a9cc671ade10ac6b5473b87de0df41bb832d0402108c339873b10e636146fd892b862224ca439c36f06ee1d3c420c3d90ef51cee6b48cf31b1221346ca470f8ada15cc1f7852d06fa0ddc196892b12a6259c39b8d951b060c3c68545218a4231dc6db842b1b4514862908c6d086a366a290c427088231c228ac75129ad077e100822d046e1454211852103be1c3c988873a8fbb417c6d1843b1b951cee39d837d06ee0cb42b685730f7b14943a247b79b1a10cc6c4473b88461ef439d92d306fa0ddc19685430e891cee1be8377065a1cec2148cf51ad6361c1878d6b07021d441bb9081053a44146d5473bad420df41bb832d1b1235bc67c8d9b2396181c36888590e76197a276c4ed0e491cee3a886dd21023702387c1df0a4214542118237045a08045b18b831a0615b42b9852d25a6464c26784eb0e1e36546c18d0b19d221e46fc470f86de0df418296a106ee0cb43878d6919e6362466b8d9301d21eda387d6a10e1e33c46b78cd51b020c4c28482e7174d1c3e188870f1a12333467c860505ce1bec43991aa8e1f472c3ee88410e1e14246e1887919b51c3e188874f22fa2f945d3873b0e1e339a5c1c56d0ae614b41be8377065a2e0c6db8d891ade33e46e3830f0a0a2f8a5b1c1df0a2a108c2b6857316c6149c9154d43850e2d925b3cd31088a34a25b1c1df0a42145411b822d040234a468b8d4719da344c21d86e70c5e472c68e86d12326216490a8d4283bf14542118b6303be146628c930283bf14542118b6323c201942908237045a08048f18b670daa417c6ba86330fee077a82fc43f1a392d9e211905f087e1fdc5b3505f86fa0ddc19784231aea36346f2831117da1b7482f8de096cf0e041bb829d06fa0cbc6d78d6b1b0e36ac18886dd050e2d9a0efcd751b1a37946f08da306220a1c303886103bd478e1be8377045a08dc28a842316c647841978381249a192c14e91e31aea36346f291431bc1478e1168b63249a192c28a8423046e4784290844507020ddc14e837d065e375c6b98d8b1ba6450e1889105850e2da25b1c51516c61482681cd03085e10ec6cd4d039b6610a46cf4d01885e372a5b1c15116c533fe67f84290866368a67fcdb7087e366a5b1cb63170710cc6984b639b6e11146d9487d8c0a3752290c23b1a69145611b822d047608041bb837d2d3a1b442908d8f1af221f468085151b762e0c3de84571bde0cbc5b1966c8a2b148411d82012d3a1b441168d79222e018497b91ab10aa4674140830d228613fc28a8dea970708ec11682370a4244141f782012d3a1b446c78d7910fa34043a983810aee0e0c2b683770aca06ac95b829d1bd618e414381df17060c443818dee970737ac6d38ddd0aca15cc31186271bd237b427984d10db21bc45c1487d8ea6017495c830f233a18ac0ee91e31bd51486b4e91170da208dc11682010ea60ddc1be887d10b642ac290832d2d5e18cc90996a92d461d442b6857319e6328467f80632d5a342c6818cf90a4a01843a4919d0c92341a681c7530aee0e0c2b6856503560fbc3278703249a188c3138cf51a06479c68456ad99fe15b42b987310622472429381df19f20a1c9288d06ad53484c31996a919e63284b568d0b062246ac0ef8cf9050e115c9788d06ad5b1ef467c806125ee21548ce828109fe145468356a98c661d4cb51c05d257246440f0919d1b22365414094088a430804116823710fa216c85585210c5618ccb5496a08a430804b4e86d10ea25a8cb5791ef061a450cb56864f0a421d22b56d11704021b448ce91ef061a078414087450ea613fc20996aca28708dc68b82012d3a1b448a18d46ad5f08b468956a9845a0fbc3a98751035649342ff8d6b0c4e3604308814919a95a8eb5184212d515ab6a048dc0ad5308b469180611a255a8e11682372d465aa468952b786ee08dc95b83ef04761d4c3a8836f0ada15940d5864b0d9217fc31186f707b25aae2e88746ad53345c1888d46ad4f192c36956a3810e08b411b837d06ee0cbc5ec52b788ae4adab4ec23b045a080411b885910fa34d2b4bc5e30e81502632486d2a49b1d4c3a881ab07da18a42ff51e78c1613441fb51e385021b4a5b1cd7906220e041bb864b053a37ac143808716c544161f78d791b1e1d4c1c085770ea20e0c2b683770aca0df40d5862908a61c0c2ff8def065e192c188829d1bd60a1c5b1487d8ea61d440d5887d07de441431485ff0c965a52882c753220a35a46c3863323ce47ec6c886d5281144161f787530ea206ac88285ff0c56192c92690f11b5544163118627220a18cc6bd8d810dc6478a882c88f23e237ca43ed6952d2e5a84b4f82812d465a7443e8d9b23f61b9c6d9487d8ea20184af687df1026215427f887d2d4a44148ff8daead4b1b9c6cf487d80c2181c8fd92c110fa1b548cb8dd6ad4736246c386072582362ab50c6310c6635bab4fc6650daa1b3ab4ecd6f227a35aab4bc7530ea206ac1f686290bfe18ac32496970cca1b9c6b95697ad2e5a7433286e71bae47246d9569d8cca5a6e3738d8aad2f5a5c030969b1b1a36548c993591b25) (ReplayFast.packedGroup 6 0x372a32cc439084e36ca32bcd9b1b3e10b46d1404f8846013c32b81df2c21146e10782871551013e02784910a35013e02784230892112c32c82270356367c314924d1096192c6b98dd3249a18ac5f1805510b21b4420589188cb3013c1f784230ea615dc1c1856d0aca06ac300865910961c0c6b98d9f03be0ddc1be87c525a621f417c84e9065e3634b0f8de48caf013c24881df18f631b494286db0cb2180c32b8c7d0d5a2bc236dc1ab009e31b4314884b18ce49343258c810ada0fbc2b287530aee0e0c3818c85092231ec63a842325a6133c926862b03be1f1416f84450db631dc2748c830df61c54437885b041e197a027c8510886013c211843f08761c3c63a43db9902319c1c08377053a083c1ed470f83561d443a983ef0bfe18ac4258dcb02a2055c0ad922b1ae633f466f8d8b09fe083c8be41e582b60c12027c851087e110c21186270c46178c30383e506164ab4027807300ea01a462d8c6718ee31f46418c590c661c3c640867f051607943368c8483cb069437d83170bc21f840f2488faaea1782431c2891609214669a8491835618745c143db850e2a7a0efc3db03be108c867886283bf218c24881df07b608bc10081ab0ca6212c3118d35111e1b543a98850911f2e9c33248518dc61b743648df08923347424883db03562142431c4911a4521463148d2310971d4c3a883ef2cb1077e0ef8c5e8d2b218c42886948f4b19343a984990da60a5c62c449183be317c24883db045e34d2248c3db04021d4c3a8843709220fb431491392d2a0f6c248924d0ca21d4c3a8862907da44e4100843710b2445c42f87a3102a1e948de8d46902b125c69e47a580ae01ec01487a51a62053466f47a599fa212c6eb4491886e18c41ed822b040212446c38ba72d3647ea248c437040212440168d15227912465f38dad086e18c402b82010f4a1244a0347a5902a204c3d2885f00f6037c4478029191e36a466c82ff19f5124627f83db086e18c402b820117ca33d43a48daf237a368c06f8c8f0922217c3d1807b0052053466c44918ea61d3c44786651b521b5424847498ea21944195874897cb13fc3a8884b17ca36ba5f3cd1d04022f9c21b92ea999b1d445f24be7886e18c4a114be58ca21d02336c7510cd90f6e1ed8d1292a71d44a8143db83be0f6c62f490b98ea111463b466d8c9e145c3a0449184e654921edc3db0cda12443688859121610dc4a9866d0402458c33286052d31242e24886d110b219b431983db0402254c5f2924d17ce180c3028df301be242a5f3cbe708924bca5f3cdb30c962f8c6e94be587b6254c24886d110b21f6c855866d04025a445f284490886367a5f2c6330cc24bacb524be38dba197a248c0550cda08042488423089210dc48c4b6380aa2466909919d1ba636cc9788cba89230f6c3a8874f123219b42488b6317c60154100866d0922037c42c919d242632d41408dab1966323c0488be5232233d40358be724e2366a5f3c7532d4d2f966d58753281236ba5f1c66d09222d8c5d3d2ed10b52d8eb48820125d1254e3a8874f1231240603780ca89230154100919d092203946e944918cda493410083db0ea21d3c32480df16c61244480935912a62e9c67d951d19392e9e3a8874f2a3a37ca4a9c2f91be6242e2418c9c892319b410083db0c6601548f7924d0c92242c65a828112a62d8c8c8830d10b2445c42a849109fe19b41ed8be3174e054cb494be381ca33f25d3c1df0ada0ddc8ed94852c112d8e0728dd692a71e8c42f969e92174934325890a92330be4a8e44918c661bfc24891bd1a16052c67449018dc64f22387c75307020ddc32592f105361b4a336c3db047234d228dc0e51b990f6e1ed81df048d0f6e4a989010e1e0dbc2b6837706fa15cc0d5861d1706146c33586430cda1904197891916c6148c43983db12561d441b7874f06fa150c0a6948296c721cc5ec8c2918361cdc6fd492ba08e2fda48cc37d06ee0cbc0d5861d170624645b18dc6923310c44398dd88a3706ac30e8b8312a6240438781df0ea61d4492685ff0a36242e0728db28a37146c2158be312160df41bb832f12562e9c4398d8492170e041bb8d8312ba19cca7c829d1bea0a1c48c86b912152f8e3a8874102721d0a170c2e110a9146e10087511ad618fc5f18daf0e821d0c27f851b061a14848d591a5280d2f8e5f18d6a92a7254c480870f03be06ac63d861d17ce49345f24be798ce0e041bb837d0c8619041978c85053a450c6404be5970631c463387530ea217fc5f28c8517ce148428d874097cf18fc03082010ea21d04923874297cb319c5f1c37706fa1cc4188832f12652e0e3a9875107de56125c0c861236524064808d87249a254c6c7866b10e6365a480c1df048e077c6348b831b1210ac6b4838106ee06ac30e89010cd619b4320829d1b220a1c5becb810d722df2480cd690ea60e043a883770bfe2f8c14e8d91050e24025f1d4f9174f19cc4ae49019232240435c867313192e0e3a9875103560fbc4a98d8f0c3a56124a9c1df0caa091a39dc4e90e491b5e30186d68e1f0df41bb832d03be0e042b68573048e1454387866b0c82191414e852d0e7636546c18d0b1bea0c3c882473b86ee0df4196873b12a62d8e1c08377053a35bc8a18dc092a70e041bb829d12a633c46bf83130a122da45f386bb17c1254e1888953220a))))) (q (q (q (ReplayFast.packedGroup 6 0xffc60d465d873641bca154491892213fc525865c8923077c0028b650922377c66f86e715ba2bc46f086eb1bcd2d96152851b0fc218a40ef85650ae60f8c67e4add89fe292c32e84971b6d292e28d87e110a3114c915465d9a4614046a342a5800a195428d81df0fc24a14926862907da1d4c3a8856d0ae614ac88e865d22721944373926f0a462144572884d092e0a940718c9090a315b43f086290a3614ac88e8573249a19743288523000a1d4c1f6875122721b9c0ef92850caa49bc61f8225109a125c6c48db71b8e14140a78cf8909b37046fa85011bc119763f080050caa077c942865d0dce49bc57887e1000a1974314851b0a56083c3018d6e8cbb1f84314851b223a001424881df250a19746ef8d750d5a1b9c1078af08cbb15b43f086290a3614ac88e8573249a192429180050922077c942837706fa1974428884d13020cbc3738ba715e22b9c55e8af70d5a1cdc7b8465d8ada1f84314851b0a5644742b9924d0c92148c00284910c56077c942804f0ea21d3c392865c90a315b43f086290a3614ac88e85730a46001424881df250a1d443a784d50e4a2142426ccdb19ca33a44268cd490a3370c6f98df91b02213635686e70a02083c572465d8cba37cc356884c8cbb1814373884d0cba1ab442c8dbd1af63dc488b80610c7521363738add1856083c5b28d6e800b146c3f0800508be34d2002c51b10a212443f0924d03be1f14942804f06ee0df4969884d000a36f46dd8d890d5a190432186471b82371c1978d6f0dbe0c445eb40058226133c16f836f0ada0df42b983052326292c321867b0a461ab45f28ce5000a377a525cd8f19c637745258d790ca200146f74a4b8416472424b8def0c9237aa426c7e125a6146c0ef86290ae60f8c4c0815b23bd0f6e642831107b5212e3738ad08dc31cdc57b4603892e35fa28dc0e50922077c63e8c9f01c6315a248c7e1249a18a40ef81ab0d1a03942488a4b18f61b8428d860318e1146e63d838106ee212c3258c670de2320414e851a8c07077c3f092850d1a0e041b7827b009e0fb4314924d01ca12445258c7b0dc2180c5f38091081632846338d0b041e5a343248281190a2134a288c5a9943039452587e10c520fb43a987512272341a5f3cc7b0ea61d4462c968918ce194c89c8cc718e1292e24881df0fc24a14346838106de09ec926804f1a6234543268a4b184a1b545f38cb71b7635bc301968897cf34540ef87e1250a1a341c0836f04f6292c61286d5249a192432684910c56013c24c8cad199633045f380610c061984426885919421b4488b81510c765a4a68ac1df0fc24a14346838106de09ec68a8cc71497077c3f087c5009a0fb41be85730356292a68acd311a2a3702698c1df0fc2114cb084d158d1a077c3f0928507020dbc13d82a58fc20a9422981df0f8a01341f6837d0ae606ac24d8cb71497018c048914721ca04bca3880f0854b077cb0882a48923077c3f080e5249a12443208d0b08be510c5258cc78932125c6634d0b98e2341e24b8c8099ff26048ef4cfd930213da67acdbb092e37aa678c06b228d337e1128d8c99b3479c855885b24a5292e1528dc0944f36241bb837d0c86191c6e38a271add0a9601f86b7009e077c1c0856d06ee5a1ca4a80891ade32dc15280650516067c05d8a4a997f0a1c65a4c8f841e344a62fc753281930963a9838106ee1b24367864d05352f9e660820f19592f8e886909517c52f966f492351ee12f8e31886e123f5203e01983f8800b1404002880e974f083c1128d6896cb14046c14a9f893a1fd2193c7510ca20c9c3a14a27865e0844889498180924b224bac9750d72260232bc5730aca13cc2b6840b0a4637cc6d48ddf0cae3dc243ec21123651c3e35e86c318491c0e1438aa28caf13442808c2c809f1c0c32b804f0846077c1c0856d06ee21f492686470c8219ec387829d290a0334691891918ea126462c4919886234a243ec657009e348c437cc5f085634723f0c1df0aee15942448c9f090d1ede38a8c711b66111c6db47158e2a31d42168c768e2b10c421a8dca8e1f077c2bb85650e1e4a14244470f87020dbc69b47039a6a013c32b86fba24a31d421b8db28caf013c0ef803f0cae55bc3e286fb1a0636ea37dc1df0cae1f1401f956f009e196668186fa8caf013c3818d030cae0ddc32c806300321d441b7874f06fa34d40ad81570c3a0f6418287250a9a1d1c6e4886f19491c0e32c806707ea077c2118629249a1c3c38a92d300c601943db87028e2b35cc2168d7502b61c52381c42306ee0e0414d837d194232ec216842f197e34d40ad923f0a86190419687028f6f1c3c0ef8659249a0fd41bb806300ce15b4032837d093233f42508dd30c8234d43f087b68e1f013c32c924d00c636cc65b870f1b76190424d8dc090df1d4c3a881ab1a6a18742ff8641094234f2387c65900ca013c67c80671ade018c65b81df0ada0ddc1be87e11b12056c38747e1833e0ce4109830f065a02ec513471586de0df46ba8d6b02ae1c523dbc36f06fa1c3c0ad81571b0e1c568c983048e1f013c21185650ae633fc3db92d307c650d2381c70f195a32bc3818cca8e1f1c3c6b48d831afe1424189828916c91c3e2508d911bea1c0e105850915711bee6d384251b991b6e2bb8565091106960d2921c8cb3108c0ef960e8caf195c32c8db7084a) (ReplayFast.packedGroup 6 0x13ea7eac34707b93f0e002928a9f830fbc2dc813327c658fa7cdc3af0ec936462cc8d90904b557441284dc9b770fc41f686ad1b753b2e6158eca9e6f16543b986ab27113bfe35593d49dcb1dcc4214ec5875e1c9a70ec3af030d165e2cb84fa9bbb0e746ee4e1587520c126fdcf1f1c2a10dc7914df58856387a6f7c781152d37ae1aa83e09bcf16e4b014d719ae24d026f2d06d02f1377616883470609376685592c49b935354b414dbb8b3602cc2474db5909240f499a4daf8b4a4d8a6cbd0f50b7d36461f883ed275d23a647485d70ee2346e2e6899499e7163c3a783f107e6346a4a7c0bb1d4123a66c881bd07de0fb435186b3131a253c23282c111d1253e2fb85f11b221b2435183ed0b1e0fc4244801f00221acc05a8db519e608d411e8201131a0fcc3a7816d0af616d42fd87410bae1dd40de83ef096a253c6d78d969b6b33cc2f885e90ced36be7f18ff9201647247cd4d979f66253e35c894e8f5b1eb44ca4d91931a17344cf858d2296033c4654d85810e19da679d45919e5346e0b78d1a929f0b244a74d3998b63b92698c5b50a4933ce0de895c97c70f2488149678daa19d23ecc3c7224506f63ec8be3085a34c40de896697c70fb469883ef1e5925d6307968a92cf0fbc1f689671f8611147df4967886610b47e447d987de0fb46798d3917c61f647e389750dda125c4b34d3999e610947a74d2184ca31ca68dc5b70af5342e1e793d690c321840f04cf98abe40725f1cbe31b5e3d725f1ccf307da2f8a679c3ef1e812f8e2148f3092eb25d47e384291fe925d621784251fa5259e7fc84251fa9255e7e08435089611047e1489f884e10cc7264815887e394a3f0cf311e8210ac70e47ad89c622a2324c3cf208117362c684e30b9a19243d685510c9220542fb85f122961b2444f87e09177125c7b947e18bee17c436483ef1e8e126c3f08e96913f126424b87e11d4120562fb85f107de36147a78f3f0ba21b242da8f551a163d6428089748fc3006400f80c88f5b172c2fb85f1113e255c2c889670fc21eb436486b91ea91f864b389570bee17c41f786c90d723d1a3d6c5cb12ce255c1f883f30fc21eb42bd47e18b6e2052324c4e30c92164445446498fc2175c7ad83ef1e9a192427185cb0b9a0fc41f9857b0b6e154440ac9671176126424b93288fc3172c4ae84e30b9a192467983ef07da118c37787e111511a8e2c686a28fc30fc41f6961c8f7f16348a546498b960fbc1f687e11a3a35346918d0f1a52205401c86ed0dd634d43248be31a711eb62fb85f10d921ae469e45cd82da22a22e5c3ef07da172a271c3ef07da1efc27185cb99f217342e587ad1a4210946c245cd87de348c2148425037a34d22e5cd1b19f20fc41f98d310b9617342bd4d3187de36ec0de8bd69a3733e41f78f4d1b6a109c6c28f6499f334c41f783ed1a3a3cf47968d1b085a33cc79844e387da365c79787bf1b2e06f4271882f88523d42271c7bf07de365c0de8f43087e3d0469183ed27fa1d542f483f10bf633e4385872509c6167c417898699f31efc1f78d97037a3d0c21f89870aaa21243dd8cf91aba25c404e8d90837b0fbc79f8f5b1a6210ac21185f10bd219e433a923904021bbc7aa8e1b1ea608f411d82350c1a3c847818f110072018481a81bc9b2f1efc21185f10bd237046cb86789b7710e42128f409b2f1efc6e08db507de0fb46dd86d50dda1bbc6e4843d084a3d1470c8f470c1a08f411d8f1f1dfe00e41328d97037937261f783ed1e5a125c79b4dc187de0fb46e08f2d085e3cca6e0c42508763d0a6ddcdaf0f7d36d61f783ed1e7a10947a64daf8846369e2f885e90ce9365ea2a91c69b27110ca774d9187e20fb41f9859309f6123c079868d19fb33f4a784d8f869658c26c3c1a703520d926c2cd271a5233cc7ad4d83817650ba6a1c3cf033534de04384689a630fb47974d0b8be217ec3a047bf8f7e2572679c5cd0b96419a3dfcd0b109233cc3df852f0b12261c2d185c28f7f33cc3df4d1587720f4a3dfc7bf130d33ce2c68cf29a170fb468547bf87da168c3df88491a171eec81e8d5d2aca50aa3dfcd0b1a2a1efc4b84d15ad0225ea685c5890b860fb41f784650eaa17a42fd87bf19e6157c9f6872512e20fb40a48c2a99fb4214a154cf98f7640f4a7884d720a933ce1f883ed0d4612243468ce3813a337ea4d942a8f7f0fc41f683f30b2613cca8284890e161a3404e87be8f9f36d406543218c1e1f3a18ec321063933563048660998f0e8498f4ca18e424cda648d32d2b593216020904c901f18344074bd797ae3d747a7842f1e812f965f28a3098b7316c77085051e95316e28185011dd530ae6158ec509a23b42615c4d509a63ce25f3c4991d492f9632d8a8097af2f5c7a884331e7d2f5e222842d1e852d962c585d095bb0f841ec83a30ef1292e10d82171e45212e10b8fae8c93086c69a451b8c12086c960449195da311c32d8c2087f700e41fd42a58b1e59e20dec265042e06f20f2c04d000a4b4497041df90924082027c6ff19e5001669487e103be1f141b7837d0a360a94002919309d60792002c0050fc249345b284910ca22e9c0ef804f0fc20a94248924d0c92001432a928507fe49bc42544918fc249340ef804f0ada15cc2488a4b15ce2b4c20a85229497124415287e1000a2d94926804f0ada15cc5d386530a46)) (q (ReplayFast.packedGroup 6 0x1bbc14e82770b9a180c6b945cd8b9a17a42f882871546103455245f1800a35841328df08bd3001410182a71ab63c0c6b28501085a2dea2e6c0050b9a080c6ad8d611aca14041438b008b9b2a442068a948a2b1bbc68243298dda5032170c56d0ae614542e683290a4a348c00885cd09fe145418686430ea61d4417085f10bf646ac3ed90e10bd208f41a6886f0e8e186c29f85ff001e10222f4cccf0cf6116c37685e90ec610946908dce8ec7367c24b8daa8bf735cc218842518ce35ac11e88368be3080422d85e9040635cc2128d6a8bd3001478184251aa90b860028d0f1a26080c17045cd8ea2172e321874089db00143a8836f0e9e0df430c84ed2aa516ee259901e8b2f0edc1c685832c3205ea271c01104f609dc04890d6893b00441e5825105a20a5482e81732ce2552c01196012ae50fce3a7877a87e3120cae0876687df00444068c8886bb0d7470f820d1e250d76113820f1c25007e9929033241900661a592b08023007c00c801101923f420dec5091e8100461ae8011130e15344744011933612743a7816f06ba165483385b907e2165c2c183ef09c617c400c80110bf60ee48878dc1037a5884423884906721d042a78933111a1eec99283cd0262406c48980f3274e0fca24ec49d0f59165e454849d8b2e0d721f7c52f037b06f41f882c3059223544c6895d0ce620ba1aec35d13350fb61e6813106961fba1aec3ed0b96261c4508fc1093a0fbc1e690510262157c454898711420fbc1f889250be217ec3a0835d1b820ce419887ef06d256ec3b187670d521e0224ec3ed0f590fce044815c87df0fc41dc89250f9d0fb61f685cb130e3f041f783f3124a3d021f9cfc112f6172c4c383ed12e2168c271857f0a6212fc7af8d2f1a56127493243ed8b963f042a985bb2736055c1d7859d273a172c1f783ed2b764aec3b3960707e516ee2e58fc106ba17c42f485fb0e821df43928f791eee24cc2dd82d106964d0a2e5ca9f0b9a33cc2e589609d8b20849b4939a953f15444744597a12617a42fd81831d8a165a1b0c5ab0e9a12fc2bf85bf108e2234413876b0ed2142c1b08a9e913b3d5444e8f3e9fdb1cc42874f8d8d6650fa7bdc7811a5937062c1910f21f6361225bc5a5096e365c9ab4d85871a345267bc057043a33da68dc219190125262de878087e70d743c043f192920d761ae8d1b0966261a1aec99b07e640946c28d1b130e16941f883ed0f5a22a42cc86b30b06123c2e2809d10921ae43dd887f06ba05ea6c2cd8513190d1e1e283469b770f047f64da7878e42326c2c3f31b76369a1a3c3470fdd34dea8d8848932b3dec10b821b04063e32492c9710a6225ea465c0c9053d20be1f783ed1a6d1f3e49996208bef056c0a785288b772654492871312e10fce41783f31a3617dc2f885e907de17ec1f6801f119637042cd83a1208e40746c28549029a055c233867727221f3c91d85ba9197232c6d3d4d90f59232e4178da71a36261c2f480110b36415c0eb84b31195369e1f783ed0ce6021c233489d89423a62417c95d113a369c41750f5a35a499a44ed0f512ba00441f883ed003e02d4244848b0abe06f468d89870032007c25c889d220e032c06483c72b8543d64ae83f107da58741d0859b037a346c4c3901d02ae12ac44ec3ef07da43d4377889c90171834405519187821b0c05e84a6a2fb00146ad8d5509a2358a32cc62d19910fce27183ef07e6374c6d98659094232ea32cc3f307de36cc2718dd30c6e0fb46cf80051e061d3c2fb85e90aca0fc424386b50daa0dbc2f885fb003e1f3c98f86ef1b9a196466443f38e9e17dc2f4856507da0fc424386b51a36261c25583f307da0fc42b284870daa0dbc1bb83df0dde0fbc1f68d351a3a348c3188cc8a24b1e4c3ac43f3800a15b42b284e307de0fc41f98d61092e355a802c00504ca3c0a68dd0050eea346a84ac381224940162c685d50b6a346c9c585f10bf61d044998f789fcf0d3c8c74fd19fa2138c1f78f3f1d2e126c7a34fd189c63f4424c84971d413f4674c84e309423d527cec15907c124ce499899b0e6e25ea351d6531e05138e27189870b9a265427189870d4653e471cc3af1b231dc43b246a3a9f2138c4c386a30d5a0fb41f8858d29fe122249ac2190406086c71c48f78dda0f7a465c8f71e0522be1a7907c89db13b4180489d9fa23f9c2158e5e8b2f0fb41f9810d0b2d138e25994f90daa17dc2f883ef07e20fb427190950b36587424486eb1fa23f9c80288cb0c62181c6648f03193e080493a802d1cbe08b43698f9d05025a32271d4f91b2212cc35b83f107da22bc2d288a90b06138c43f85c506ba0f0c1de8849113a24d43dd817b013a12242af9050a287099465c4cc98c0e00e410d9274998b3314786486790ce0142635cc6b19914496002827691970fbc1f68fd11fce10a4802489d91962272664ccc92841267e1cb826702f522be4cf84e3115d448e002838106de09da6c2c3ef07da36126e0c5f70bd20fc41f694ff0912122c2cc86b49b0b11942f885e907de0fb46c28462905f37041f783ed1e5e20bc79f48a18b0615fc45048cb89c6232a87ac3ef07da43d49de8429222710dc72450f587de0fb47df8d931fbd42561f883ed0dd25872837d0fb07a541b607e8eca9097086c42548f791aa24940da88f6a0bf1f042e0504782da166c83350358b26) (q (ReplayFast.packedGroup 6 0x1bbc28a473b8ada1594b5542e9800a0ba46a98d6305ce334a174d12105ca0ba466b466d8c2e19b238aca7313522964ad18a6e8db7191c11a94c68cdb1bbc35a465f800a35941718ce88cb313c431283010e4d17ee2918c1a8be31d443a786250e750c9e48584490896372a170cd4d0ea215b41bb85650e9e15cc32c832700820b84310935102aa056c2e884f70e4e41e43a345e98b1253f2170c659064e01042f4968f05c117a62b683772bbd0b8632f82e10cb21c0c336838106ee17a4140829d05361adc05b92f10be21d8c1328de91b7a35ec30486e72d1917c659d9329147d17a61708659064e1c0c406865f0cda17a436d87150be217ec142849915fa1bae1328dbc8bf712646b745f1a1b61bac32586f10be217ec6bf46db998232b436d87ef198232b465d8cc3196e1824373826500c2078c59d801f147d203632f82e1064e1c0c0338063194a037438a47ef8436080c6bc47159b9a373c6b986090dc65a2232fc2e10cb20c9c381866d070215b41bb865f00ce01a403280630f4a067c14d8715050a1fbc3b18265093236f23f7c0bb146d1c563d68cc08cbf35341708659064e197c38a47ad997610bc65b47a59af235bc2178d728e2b056c5eb465f8e0619b41c0875106de15b41bb85650ae6053c0ad85d11a6a1c543d2865f053617c48f285272102499c3a347a59ae611146ba47158ada15cc901852722991bae6e68de90dca09946bc838106ee330414d8285160a1fdc37846db8fee17c637886db0dd61c3c58285f104ca126c661470f8aee15b42b28573050a4fe2375c7631ba6218c65d465f87020ddc978829d0bd317a432f46db8dce1b8c6e745e98ada0ddc2f443278cb219b41708d4d000a0c9c38a86eb0db63c0c7c48d5f18c635642248b37044e2a44378824309321c3c65446db800a1b6c37d821b1522090c3d6885b21c221140158c7518e2125c3d28c808f5b086c3d68dcf1b661b8c3eec63119a91eb610d92f48dd71c5433687530e9e188424186b50dd61eb467a8dcc8f5b00443d686d5000a1d4437d821b11ca2cec548869b048618ac0f58cd515fa216c36190e125ae326a3d6c0050fb91c5633680050ea61d3c3d6862109061ad437587150fbb3c0c6ac84971ac11c56131871519291eb63b180e50f9d1c3e3a9864d052e1b4a193c65905c2353438783270f5a1f3e0028c6304ca31f23d6cd4d05c21964387832701ca1d8e8028dce864f1c3c20580050db61d8c7818dcf18ea086c304802b0dc60c9c42247638db60014336870f01ca318c10d86e70ec64bc43788a99219e090a3b1c6db000a19b40728c630436433c62c800507020ddc121829b284a319a32fc5770aca1232193c7cd21c21b4442d8b63064e18bc32f470f8cda00143a987510e9e188424186b50dd658cc12186db0e1e31d406f8c948e1f0e041bb829d0ec6083c3874763800a319c6a88d7f25aa3232387c0050e1e1d8c63180df19151d8e131871581ca315a387ca91151611241438c808db737340728c7a8cdb00141c0836f04ea120c84a465985c234d428a8d4d000a19647818d9f043619b46e9862d0dba33246cf87dd0886056c63a466d9b3e001478187530e9e1bac3368c7508861c3c12e95992a660a046ea92c5100e42ac368885b196a1b6a387c443000a32e478146dba6b20c9a336c6db06ee1d3c367870f0bd64fac84792f104ba340c65c46598a2a35342bb85650dce347421d86590cda1bac4aa84890e1f1c3c612801100760df42b9809124b51c3e0318c248cdb34f4381862d08761b9c66446599a9a0b8428a8d1d08761b9c3a9866d01ca19649028c808cb3001432c8c628e070014687466d800a090c33680e518cd19b621d86e707020ddc1078ad10dd60a74551828701ca32022f4d5df22a514562b28577090d0c9e6eb83271ae50cde2678728862f1b8c306803904ca4fca170c0111a9a1d4c2bb87510aca0b840d68647046617fc667833685c335343a9838106ee0b8418b864525e21bb488843178c8a15dc2b28317236e333c243432987020ddc14e800506de09dc19485150bd219b46e5843d18ed19b6220843918e917a62f4866d04ca180c3818d7a8cdb15cc2b284f3000a35448be828716f117a62b9856509e62a4459a860322f91456002838106de09dc6b08d1b190237846e985f1088e2a4218bc317000a0e041b7856d06ee15943a7823d0a2a0a7413b866d190237846e98df10be2111c37288e50bd22cda336c70f000a3c0c6b98dcf04ca0a1c36c866c8e1f001436f80e518ce318c63e828704ca19b658288db0bd10cde30d8486862f0e041bb866d053a0df41bb9185066e344c38783171a8d1c3e8c28cec862f34f418b91048bd319bc5c143299b3e039463642e19a9a348c17083290cf61bb4377815b000a17a43018d51041a318a301c2030432319a2f4c00507020dbc13b8377053a17a448c8ad71546180c54843298022348c002875307021d441b78377047a0ca437686ef0cd619bc14e82770bfe17a448c896311ca23fc301c6c30be10ca611e8d2318be0ca448c85e99a0e31d2194c38106ee0a742fd8d3c85c335343a983291a9a0b8469185cd047a1d3c1c08377053a17a41ac877a8bf71c3c5be45e9802215cc2b685230ea61d44335866f0e2a17fc4a8896311fe1b0c42645cd8ae615b4291800507020dbc1bb867b0dda) (ReplayFast.packedGroup 6 0x161c07e882480ff020c03f80228f4b08348ce4043a3b606548ca84ee8023024402180108e930c1c94293808e8f163c2db83af203a4c149f4918d03360244008472d84a242e4846471580de106a387cf591d4a036c71347038afe170a37dd4f11ba23572008c01120891bae008947e820f0044083469d80224f9209dc011027504be008812e8d3700448aa4699802251d232fc01128d51966008925e8c770044a3b462f802235b22ffc011280917ee00887ea8be3004434e453980224f320a1c0110285147e00890c48a3b004434c44ed80224f2a23fc0110d350fee0088f8287b700448a24377802244e219bc01121f90c9e00885fe8047004401143178836147c28e847e862301a484d42e18c0a38c48f8428980924a3210cc2191c32109c70b4219888210d4796404f86fa0ddc170804f064e0a241888337062e0862188d1e1065a328a144c289066e0b8410c8327174e013c32a800506de0ddc1be832f0482344c1888157060233446878d17155a351a188c633174e001437d92f1062211246c58f031ba6375c30486dd17010c46002865504820df41bb832f07b631a2144c337064e013c10c865505c200141c0875106ee090414d831107f613b465682891afe47fc28b87a489db1d44142870f23fe145c3d643fb85c208641938ba715550c461c083770536001432a8241174e0c442f88d1315560a14659843b19750c461be8377065e0e0414d80050caa09045d3836f06062aac55a8abd062235a46a882e51b010c46002837d06de0c0c1428caf000a0c446b28df919960b941428a9c87e716042d29124866f0c9c10c865505c2001412082e104321ef4193c219219e0c9c37d83270432195417080050492538c56943279a9a0b840278219000a0dbc2b683770aca1d3c1be832707b21d1c0ab8301203a15342a38151199a066c676833124521c52193d0cf062f348c2178d2885d312fc0f7c585110d013e02782e1000a1d441b7874f06fa19643db8c2903de0c9c10c82e1000a1d441b7856d06ee0df42b98303176a0ba4867912f0a46306c19b8331062d0cde32a814929c50c5e5ec8737067a36520fbd261066207da0f7c327219e07ba13fc02b00a601ea0f7c32704fe07bc2b98577000a15b42b28d57062e1edc19b87310bf50cde19381ef0ae600142b68751225e359218bc00509fe14042818d650e9233ba0f7c01105c20864193804f0f6e06b400287530ea20dbc2b6837d0ae6182418b862509e217fc180862b0ca2198c291885b21c20cdc5578bb7176606fc0f78035174a1cdc67443378022086430482e1064e1edc3a88753035a013c18b86250bfe18ac331885d106a216488b885b21c21d3c002837d06de13c4180872d099e15cc2b686510a461c2c13f833707e618ec2808001159a307c60e8539108a07ac2c0966916f62204446932487e736241718cda866f197c6ca431785c20864304827f0f6e0c5c1f982e90c62458c42c885f222e1e8c37f8d1705ca4d84684814919050c5e002837d06de0b8418187b7176909fe02787b704320b8400285770ada15942b98d5b1b1a182410f862f1b6e458c42d90e1221633842788de309da4b1c0dd8031192e120c13f404f8f6e0c9c10c82e1009e368c86780051ab6363410f86090ea21d3c6db929d22c60b7c276885b215643841fd8c73099e1cb430f827f84ca377a027c7b7064e0864170862f0e06347418b8d89043618c43048ceb22c609fc634885919ae052488b804e862f18243a8856d0ae6087c88d8317066e33ac6e187cf007218243a8874f215643841fd8c73037e133c16f872d0c3e1baa19bc6090e9e31c4641929d22c60b7c42d90ab066e0fea18bc3171a451f3e42d9403225e371a18bc21f252a446c30487510aca1d3c2b98631253a458c16f885b10b242ac88b83fb0dfe133c3e78ce70a2a1cb430f83168f9f0524676462fa19e0c9a18bcce519d218bc18b47b784320c9c3db90cf1a0236da3dbc433088a433c6d9432784321edc19382190caa0b8400287b7048a1ef65d38ad28f6f08645b3837705c2001410c865504822e9c1be87b702920cb455b8ced1a260c3c68b47b785c200141b7837d06022abc29082e88e770cec1d94657a62214922e6c56d0ae6254c3de45218ea215943a785730e4e1ca431284f48a2b1ca48ad84f489db36341728de287e7370c1728d888653525492b42199a6a0b846a680050ea60e042bb875106de15943a783f309da554c19488730dde09dc29082190a2a173417491a9090d1736002838106de09dc5578a8d0ec610f421885cd04ca35548db8d588b9b36a48db8dbc8a430044b0a94dc8a2b08640028c6918c61f3ca0a8c828433001410c8c69042e318a10cc0050432088c6a943298e9e3534170836f06ee1454194866f10810ca63a7875109da554c28a861b0c2e19ec3768521219e0ca2290c00507020dbc13b87510ada15cc2908329225e17346c48db71ab2366c97e8dc28b9b001432b85cd1aa6318c6ad8d631aaa088c02b92ee8b9b099459c4515802200143a987510a2913b600880050ea61d441b7837d060658b427685158a2a2e0c2ff86470b9a08fc33d45cd8c8e190c3db866b0b9a289c63845158be6597a1f9cd351a9a0b841bb836f07b21cec1bb874f1a9a0b841b783d90efa0fcc30d80410a9a10221f9cd4d05c20ddc1b783d907e6)))) (q (q (ReplayFast.packedGroup 6 0x231400b959d124a1bb4aa9900d130612e44ac48c591ae236446785890966593a00bc92103420f442f985eb035a005c2fe81ab0efa1c9c9eb8f0d1e363b5485d814b02aa05647a68eed1c523d9401592bc913706bc0d583ab297d1cbe3978d4e911f0b3c8a746cb859e573a143cf15050d031e2a885d6801f031c4a2800f0d9640944b846cb857a003c1d788f30d5658ea007c0c7001e0a9a134c7bb03bf21242dd401d8f76077a007c89b018e09a40d585f90d96003c00e80b5122612cc73846cb927e0af447645f9875a3bfa134c00f003a223c06386cb04d202f497d88fc84d31b2c2fc85f3002e06ac00e86a901963a7c7488e6704d21b4c47d94f311b51b2e0d781ab075a1aac13e40c7818e1f8408b40c7818e1d3c08b83c71515031e46988c5018d0a1e74982871d41031e46980c707461d3c2fc85f3035a41dc3658cab121d226e44d83af1b222372462c3b1131223144cb94c5121d237646e82c91311237644d8955075e36444a283c713120ad448742a794e60a9a44dc8dd11361dc42c78017003a17542db8a9091bb2374ad48997002e007406488c512a2253a46ec89b0e9e06bc0d8816f147e23741c28193220d23762db801d06ce56aca2948d382de1d3c537489b801e0074447ca7301690a2e74c8f1105163d523f7c14f02b6149a3d6c5b526b906860d087638b1a4e62392c6810f851b9625f87ac8cbb0d2447f41a1914a17cc2fe87410ec6265c1dc89770b561b942d589910b12226c1dc838d03424cb44628d4f114219742bb87eb29fa1ff408d81210c1640dc4468725031e47f49c18921011a1cd4399867f111d1b964c881ad03620ce4199832f02360d9c1e686e5118a2484aaf818c8dcb06c40d586e48ec722944cb81ab132225dc49791af0e6e22444ae87bb280223ca397c7fd206e22342b34725835a06c40d5834b29da0d9c372c3010226538235acb650b164c5a133c9331cee099c1328e6a8cdb098c94745798b0252ca2bbd05907a5159ea179539270513ee2ce8e1c854f25c44a082c111c5045e27d835503560a9c1b384fb03620c0407983030e1617ac2fe85670e4a045c4c8948b1149159e15383c726e2242415a82c111b50a0e44687f305061db227dc2a709f60f2446244fb854e0f1c27d88fb0556245a27dc2a709f60f1c48744fb8ace0a9c1e2892f054e0ec4490816b09f5159e15383b10b661f0c0c783c70bf217cc0d686d31e29159636180c126f113ee3a682cf2b9223ca279c5a721fd0a9e2f585fd0ace1d3c2b2836f0aee0a9c39388f30af20f7c3bc804f0daa19b44b6944b054e159c3a785eb0bfa1c9c479836f07be15e43bc86d50cda25b402783d90aee15942b99101090613ec0ac84f28cdb013c211874f0bf206b40d58d631b02098c1328c9d1be619b42418ded1b5a18cc66445798ace0dbc1ef88f3054e17ac2b3874f0bf21ddc02786b50e5e15e44c786e50ec51cbe2f585fd0e9e1c9c2b685651be61cbc4b645798d262622153d02d0af217cc2f586770ace234c479836f035a06bc153890f11ee0a722bcc7ef0af2159a3f7c3532b3915e646981ad0356323c3f78d5e8acf23741d1856706aa0f622b3c8dd035e06c41d1838529b2159c028868d0ece15e42f985eb0bfa1cac477904f07fe3df2477c8dd035e06c41d1838529b2254c43388ee92a72a9402848dd953e254c55683a1073a055447988dd0be617ac0d685fd0356056c1ac87271546234c4b684f9236a4452551c5eb0bfa1c9c00781ab003a02d45514aad91e623740d781b1070a2a960d582651a19254e4798a9f07b20e8446e8953035606b44ca82010be646d4346800f003a02d4245495391ba0e741d088d30bfa5674aa988a51242003c0d5801d016a2a8c05189529547099c1328e80953f237454f81ab11e609947864a9f91ba06bc0d88a9f070a06ac686826511e52a7e1eb8a9f035606b46e4496d932225b44904a9f87ae585446948dd80a2237483b4a9d9dae083c76e48dd873a237449085f3040217ac0d581ad222a19dc0d788f3036a3c1c37482a7053a243a4b6c71312d9237646983a1073a0d64007801d2b3a02d42fc83e10cda17f40d58e771e4a3c1c499955311ba0b947b74a918192441a545c1af03620e7cb1d9639070929ce35983ad2c7529be1e483a320ed296606480e08fc30e7c356963a843308643f04a3f8b6e005c00e922f03360f3c0654a278b1a4ce24cdcefb2a3e3c4c1038f04931b046c8a748c19a9e0b2446049878f7640f4ab0905b1df925ee19d896292e30af416488ee921323bc155890892c71a04aac49618d5a12324aec5ab26c61a04448495582da1d3c1d7907692a739ac1728e6c92a31ae44c4493384ce098c78349258ce6567248cc3670659244e45280a311e517b619d85ec92171c8495348ff83ce439a2ffc2a10bfe0a6a474c6b30ef1239644f8e4691ab0a84a96869891530f249c348a1a0720632443c22d298d21ce168834b060921be3a585850f15218e1e7918c89531034254471d871a224444b87bb0f9205ec06a942e84b3096438e484d9b0621163e085ba904b0e842c89305104a4072420c5a10e0520be04e80e689271d3424984970f1622443b448259722004498c480d8b4a1e4e2bf8793266913768f584dc8fd70e346f28d848f9f1eec81e94f120c61d5a3ded03724191ede1dc96208f5b) (ReplayFast.packedGroup 6 0x3dac3738f630866053c79482250cca216442e86d10fe20d14578926f0562460caf68f1880870c947a580291ed63d8c2198631125e09fc7858629009a06ac0f28ea51da635146a392d3099e164c22d84f712163ca411292831dd62b4c1168f1900c222147b9825b22c2409403189ff176a03d407c8043050241f40d2892b01160a44011404396fe010c158967717ed096e9698ad300c60b7c0e082fd05e61fb412d8385061a0a64021445b84fe3c2c96984cf064a3d2c0148f6b1ec610cc0f28ea5125e018c314804d1da6131427290e51eea02443028e7b23a6116c11b814f03aa3bac16f85de88b73dac7ba8f29044a0b9c56989ff176a07040518b38864b24bc13f8f0b0c52079475280291ed6506c229852b06223dcc3298f19041e3d641928f63088a48ac7b184cf09fe437c87843258c521ba4295431788923d6213fc1e51d4a00a47b58ed3006a116c13f8f71062e216c87092d7090639ea18bcf6b062e3d2c28d8f58862f076478c8f6b0436194c3d583170ca60a5c34286d284ff389c0ec8f191ed6086c01a81b30dc625d43ea90e10f46216c3048f4b0ca61eac66a827f0c5a3bac7b99183064a49b23d5c4230615182621b87dc88b73dac22d90e110b6076478c821b0c123d649608f4b0ca60c4222dc21b128107960f280d91c4e114c22d43179ee618b436e8cd483cb079478580291ed63b4c01a81d91e32035473d83170f3f433c7a543178c62086c30484831ee21b8c9f8897483cb18a40268d4501b2389c18b822d00ce07947e18f4b0c9a12847b9431781b2389c0148f6b1e32484c368885908b600a47b58f19041e35146a3831100d2114c3258f730f3e1eac36b83171ee11eae7948f1900523dac7698eeb10f23dd48c981608f3f08dcb08445b9e96065624c8f58805300a475281951e9632c406c8e26832b3d645f380298052018c49740298fb63c2c014823b125d00a60148f630f563d2c0ca88bb1eb10656320845a8327056c79440298f563d2c3ed8f0b124a389c6a288ed1e320834769802900aa14bc95e9129086a3bac27f807b0f3e1b443d28f73041a015403d879f0da246ac18692f70502476c0ca81930d9a01344a8823902cd254636892f705024a84ab783a524e252148214925847632c47a58831244a3dca3edcf5903b23c648e680e51c4d1ba622985430e2907663ed8f3b125a389c3748f4b12a23a94a0d8f731eb232c47b5804108a601a40d981d9192624942228f6292a303747ac494f84ca3dc23edcf59129e3a944968e270dd23d2c10187db1ee64bc421184591ed618cc37392768fb724b471386e91e96080c31c86df12a2376c73d803b24ee3dac22c87da92a31ba47a5892d1c4e01a4211843b0fae3daa4a7c92d1c4e1ba47a580691eb2485c8eb8f6a92834b5c4ba893f9cf6120c7b84909887a3d62374c6e91212389c2188f5892131ba448489339e7610947ac49099212186c37484230082102426782031eb210b47b18151232646a47758f751da600d407486128dd324b43748e2692132424497ce27125b03947ac490992121ba63748f5892133dac2178f58900f1b4495f92131d491ba631f820309323a943748f6b0c124b044848859257e39ea374c20309323a9403186e91cf64afc3e68807258a3cec22f848324f63dc411e860f12ea0994794803503763b4c17284f11ee91ba610184971ee618fc03081b3013a376c1318f3b08be24b437487cd0da2078414086cd04f22cdc3768f788dd300c43208975259a3dc47ba86e9209d24b631f89091ed619041018ddb1e76186c4b349098dce2422418c4971eb11f6e10190f70fb601940a880891ec608f40a4892d1e511f6e7a582030fb608f40ad8f630a52316c56647db9dd6080c79488311bb21f6a496d2951da5249603481b303b232c42298f6b011218248308241029e017477549218ad615a488094bb2a69245e1d7965092270d3c3a242f985f24aca487c0e90626049a485c3e3046e33fa484c21b253d23fe13c87c509150ba607e82e891fb151c0ab92690e810fee09583fa9097212c78148fb84524b620bec17d2269034602e80d091ef150c4854289800a0a2244fc435113d23ce21d8d9291df10e48f346d78c5a1b5a31dc6710c7523b600292ce8f4b01543d2474792aa1d1a471c3a919411abe2cc86ae91bb18648ae41918b6606421c0c3730701236e00292a291b31a84a1b48d7800a3542469c00518c5084e3a790f881a3084c06848d18b564542467c1d91571041e1d38106918b0dc4b2642ef800a0bba460c5a9291d18ee1ab947285eb001417a4381870218ea452c3c51b7d1ef60678af68be715fc56f82a70be653643de90c911372b1c3f0c2bd15351ef62c189c08be7160c2f99309138117ce2c185eb219227022f5c5eb158a0af454c45eb958e0afc54d42a78b022bd213ac251283d06be83785c2802f1ef4423400f91e6005c007839f035e06ac13a80b3132206bc0d5839f04ea0274b1d868d19be229200bc017128a0ac448741b18e9e57120d0c3392861005e00b894511e606b46d387e12b51005e47982c307a206c40d5889b002e0a9c452838d03421a043ff85eb0672258c16488c111a2366449645eb859217cc2f581ad0356576c46845fd871a25ea0d0c2c9131d005e0d681af0bfa06ac2fc88a503421ab4396963b20521adc1b389212a56)) (q (ReplayFast.packedGroup 6 0xc2c7b98653197e3c6202ac0271e7600ac713802919d63daa021c0271e7600a47b5860722c6198c7a580291ed618cc021402b805601ec569402b80f601547a5802b1e3208b478580291ed6009c79d913d1bb2216a03dc0291ed601ec045c21b1e1501ee02a80291ed6009c112808b1e523d8c1f1814f02aa316c27c8c2b0a52305a02bc0291ed6009c79d803b007a00fc73d8ed31e16134c33640558056010a029c2d7272500ae0148f6b041e00aa018ccd91ec500ae0158f4b1eb200b60148f6b0c66009c79d860725821b9c42c9219100e39ea015c02d00563a92016c0271e7600a47b592171eb100ae0148f6b0c66009c79d860725e23dcc83086dd000249d2014c0291e3208ac0168e2700623d8c0ad802d1c4e00c47b181511dd6118401580291e323ca4199830f17b100c67ac802b004e3cec0298ed3006e00c47ba84b30a7900c67ac802d1c4e00c493e8f4b092e3dcc8ea8f7880a700a478c802d1c4e00c493e8f4b0c7e00ac0138f3b25ba3dd4268928301e900ae0158031805a389c01480d11e3100ae211802b1e1618740188fff1e9500c60138932805b00a478c80271e76014c794802d085611047a58f6303b23c2c30e92c2805b00a478c822b00a63ca40148f1900aa009c79d802d259608e4769820d00f61e8485586111eea20cc018405380523c6402a80271e7600b410880572302014a02bc02712123cea029c0291e32084402a80271e7600b440480291e32084402a80271e7600b402b85db0c1a07840298f7080af009c1fc8f3a80a70a040148f190d9a5392015c1e5005300a411a892e805324bc014802b1d4a39ec06b8f588057019c8c18f731eb2125c06d4029804e3cec6a288db1e1618540338d7d0c8e531c1e5830d00523b4c01d802b23060a34317927f246e3d2c211846102563d8c775805f00ad00ae75280671eb2014c01580dba3ae3d2a015ceeb00b2009c79d8d4511b63c2c30a8647298e0c340148ed30816109402b8f6302b600aa02bcc5b0f5d00ae6a288db1e1600a476986471e520584015846123123dd2029c0271e76351446d8f0b0c8e531c0148ed321e63ca497c8f4b084a05447b18217252900ae0138f3b084a085c63f4029805213fc0158e2702ae489c7b1814918b500ae0148f5909fe036c75291831ee6125c85a8f4a805300a449681a4805300a4387802b1eb2460c7b984970f3d00ae0148e271e5206b40138f3b1a8a108c0158f4b08aa01d414482231e161c3c6ed8e7b00220592015c0291c4e015c21180271e763514015806d23060a247b98f0b0c6e104c6ec8810805305240338d7d0c8e531c1e58d4511b63c2c01e8f29035a009c79d833105ae008c014842308b23d647a584991d4a024473d82171bb500a601e9236804f24b471380271ed600a48e68f188053014c01480271ed646a47b1892d1c4e03e40a48c5b0a523bac0ec8f0b25963ca410588ce81f3009c7b5892d1c4e034611d822a804f014c7a58f5901a23c2c013881310be146a013c92d1c4e009c22e8f630846014c7a5863100521bfc07ac1491dd50346013892d1c4e00a40688f75010e4b72068c0270846014c7a58631125a389c22e8f6301a23bac37f881310be3d64373925481a324b471381490051014e4968e271962114c0138f6a8063037c73d402b832a3a92013c029009613c47ba860501f2014c06880311c4e009c785802b258e438442d80f526a23dc436b8f73062e458c7a580750fed03d60138f0b00a600a42788f7501f200c4713802b258e438442d87d310e20b9426784eb05c2112c7b140278062389c06881ad005213c47ba80f90c0a012c96984cf09d6433c7b18f4b089618c494190ed1dd6009c082811300e239ec01180ab22c100c60688029009600c4785862925a608b407a403184623d8c068805301f200a42788f750c0a08dc01484f11eea0b9496381bb006239ec241894e846f438442d886b0f3d08c601484f11eea014c07c8605009613ac96993511e163dc4371826505ca06ec3e890e110ca216c2ee869681a33c6401480d109d64b4c115c1d91e1503467b180d1088a3d62068c0530caa00a42788f191eea03e430280d11dd608ac0a48e2684570ce45698077048d014e07c802909e23dd43028f2900a63c2c0d592d30326133c275823704563d8c7138f1908960154974906110b221747b986d1106a484c06f8ea51cf64bc40088c5b0a75014e79481d91e32096c1188e27005609fc014814b1dd6014c06f8321127d09fe12d81e504620bcc713425b84b6389c0ec8f1904fe0bce21b879e84ff03e4569425b82aa00a20f2c1d91e3103e6014820101f23ca40c98f0b044206960aa8e26832718a44c040f9840200a4025821f1e1618a496980f582260752021d0cf1e3100a60148f6b03ca3a9413f8f0b125e0c947a5804309fe03d47b18f590dce064c07c8f19230622ea07cc433041e03e20c9c433040208b478c80f9a33e215207ac043125e09fc78586290a864472021c3251e9600a47b58f59085e010a045c2250325010e13f8f0b125e010c22e81e51d4a018c026808900523dac497804323263dd4302827f1e16080411b822d1e523c64b0581511dd5010e192892f04fe3c2c314804d03ca3a9401480431eb2021c7b586e71e963d8c219863101163bac948881310be49547ba83e302c1022e0ea82df03a6) (q (ReplayFast.packedGroup 6 0x3f41a346638a5612741f283eb07ce48f41d080f32602136c40f88270c5a142c0b58737116919863a587310bb90d1e1a389228cab1d8c4bc462d87d60fa43a685ab0fe9127624e89988bbb0fac1f385dc893b14ac24e930912dd127624e88a6894f1d8c2d585b3114609b445f449d894e14ac4b788c70a9a0f0c2eb81690eea1ddc4c9898b0b121272253c52b0ec62e44996811b12f224c42d584e10f2a224c8d7447f8e9a16ac28f44618b6211fa1b1c3eb07ce0fa425380bb0b620d8c230449ba706126ca1746158b1e1dd42e9452b8a56251a28fc3eb07ce147a01bc5b5006d18360f08023080e13d2295c62d0b6e18542c6852b22ce264a295c6550c1a26642a689790a5e14ac4b746558a8e183231fc047209914ae29585850bf6229c93c89228c1b11744ad87bf0c1918de26f86318a0a47f2316c45d12b61836257860d118d1856272898a8c23129c464460d876e129a304c5250c9e0c2a303c8031b0917c62c785f08bf70f941f593350e26447a253c0bb094d17c63b885d28bbf1cc428545dd86424b6a2edd39b132514ee186853a8abb1d140004557a56a136a29fc74d07d60fa42d587e3235d12763a683eb07d216bc24e453d8b1e1dea272c9990772139229dc7450e6e000229cc7bb28f113969a4881d09c90c5e1ff83170e1651a4b3e868d19c64402295c58907720af40b4838f0e960fac1f485ab0fea1ee43fe888129e235741e982b10eae574c04e82e712221a3447a92a91245147e19088290a19147638587590d1a51a222ec45d0b6e146e2a8935c8a23233413688ac89db1ddcac944e58b5e0f9c1f486b92b19138e2db85910ba9117622e88c6894f0f9c1f485b12096063a22ec99908ba031c3b883c307d202ec4c586b9096a129a270c3eb07ce1cdc28844df82d60fac1f4855d0f96063224cc38f1a9d11762a8845d0932175c3bb89468933264c22e85510bae4d742b5859f09be138498d810d093113863a5816b07d60fa44c584e509c216243fa888109c5139644a8797096a11fa271d42b0d1a520424c44e1a6b622b226fc55122c912862a887ac893b1f8c9a4445d876e16c422e87c3289112660b583eb07d225bc4a387770b62262c4cc886f11224d6a23fc3e707d202ec2524461a60e20e222ec9930e9615440b583eb07d221bc190896f0b12229c98480db22c9116e990883a88271c2c152440b8b724cf21fcc4df0aae138217ac0bd01762942135c26b05e9067e103819e87ef0a6caf243e39f7239941088fa0868b09441b482d704ee41d40228022866f0f2c0f3829d0e5e0de419c9496864f0b4470a4325852615648c8432187d20fac3c5431d8736321a06dc3ff0a9e164c08693ab01b648c426284c3035602a403f866908d90c5e2c9948b20aa03cc44494cf24610bf678e8f2308523c7a179c06f22610bbe5e08c2f0e263122176c60511f50b861e291b1275a079c1bc87312b4a0a72149c3c109661b0c43f428d8d5a4272144c7831eb509feb32884884e7161419e8271859e0bb2137cf470a023d7a0eec4bd279d0046142805b03b9003e007801080ff003c03f426d801e209212dc00f093908de00784e28463003c3754107801e041a115c00f0d3904ee007813a825f003c0974213801e1a6a103c00f0d310816007821283fb003c2f841e5801e14e20f1c00f2831050e007814283c3003c28f41d9801e14720d6c00f09d906ae007847e834b003c2fd4195801e214a08bc00f066d03e600783268047003c01140f58226153c06dd4810ae254d206bc5992b21022e2c89398801f022c00781168117022c4a240d18b6e15345b2400f84ba003a045c2bd001d01ee1028f8f1f0a081c72240578b0216ea02ac4bd1fb1010e2c0932f266900de260853f0a4d00ce0e293d480634a1402484f8805b42a4866402b8a8a45da014c247007e0902013c073217500060148f6b004e3cec000843b1eb1000e67c819a800324bc7ac80011ee2000c78c81d91e1600fc0d580291ed618cc01880271e761b9c90c802d242e39ec7a58ea5012233ec139806922be1214083400180523dac0018f190c6600c40138f3b0c0e1b8c330968910b63a948558063101e39ec0488f59221a00048e181e2800700c401580291ed6009c79d8d4500ce000c31586311e96115c7ac8f630dce015c0198f7122863c2c1168fc30c4e3dd492e88ee806700a47b58f590dce00c40138f3b0cca216c85592491cf600cc9628f0a806708b464f400380523dac00186e71eb1000e0018031004e3cec01496371ed5000e01880271e7600a47b58607006639ec01c8f0b045a327c7b886e30cc2216c85580371da64b747ba800300560f941fb84d10d2a3d8c33f84571ee63d2c7ac918317cd00c602180311c4d010e01482271ed500c60148f6b011600c47b880551e32019c0218f73040200a47b58d451a8e188c01f92a503aa3f0c138826d044a194c7948f4b05de0c74250944d05263a9202ac029041e3daa021c20100523dac6a28d47044e083c10d82251c4e3c647858f29007e09c40fe4031840200a47b580271e76089c107821b044a389c78c8f0b1e5200c473d80d510163a948c18f7280630f8c7ba802b00523dac0138f3b1a8a351c13781fd1ee618b44188f4b08ae00c47ac402b80523dac0158e27044e010c42c86d100aa3d2c0158e2700523dac06c8ea525e2) (ReplayFast.packedGroup 6 0x204148807d00450956453834709ca13842728363068e104c2728999089a095422e83e507ce4e6c84893e902020c840cc8091004601bc79643218b4a1d34463816b06421f0c6c14255868e104c2728999089a0ebc2ce852f07ca0f9c848939d08b609544638de7098e0fc479642558b4a1d340b583c309be0c8408d889104aa14a222dd39b0202424420b84f0889b25cc2bf853112fa16943a684b31a4a0c8440d845b089a1b0c05d89151a16232222ec3af08ba462c25384fa89e302a4057802289cb104c9b5899289b7169c2c083b72bf9104e4cc83470826136a270c9790a6225ba26dc9790a6a14c427084db0a22147a26dc9790a6214d481284db09ca40941f28d1907fe0af447344e18e9616042d2897909e214d41f284e111720ffc68c84da89e30fac1f4816b0fc613c228fd0a32466043449d4511815202bc297812f12de4c240c1810d12720d9ca73953489e30f0c31b44e1917e14c445e44db8b4a16043a583eb07d21fd4423805688271604209818310d20e1c385875708ff136c44444138b4a0d1c297896f082604cc9eb819906ce0ec41e7847f00de032c04881850ac245d4398876b112e136e3fd805688ff16941f583e707d214a4398876b1122347c4374413a4f211fc2d285810e960fac1f487f5082511fe0b588c68827220499a8922868f0d1c4cc82a5082625e42c087550b4a1d3403b83eb07d211fc46392730a2111fe2c0874d08fd117602584f126a2245a209c8a70bb611744a3834712f226643a682a50b4a03cc453810d24e625bc463816b082511764cc82a507a216943a688a7068e01dc1f583e909c211749cd84db12e615fc288d2650efa352226dd39b00ee150c26d445d8b4a03cc086845d204a139615e88ea88bb0f941f5845c89c30f941f5897d27364dac079845d12d1136e3be8f64894f120c48b44a38d6641d224ec00f033511fe1f583e902d6169c932445b87ce0fa42d184a2889b0f9c1f483f98b4612921a3c8a707f20a942d08347089a05ac23f444d868e06242269309054a252c1db84b30c210d1e22682a5068e23240c1818127620da40549491025e1184259899d064a24521a3c44d21924c2415285a109fe1d2c2c08347116e0af44584347830606049d88367015204bc1a38196889b12742cd844d117a40940c088eb057a24ec91e8875020202a409784610556240a226c2a50b42127425385a10b36409493c818109b616041f283e7089a116c3898d191a56347c69f862525c511361f283eb123648f4079844c89b716042fd82bd11bd129e4648973204a23e425382bd1295129e0c0857f0b360f941f583e707d248f443a80f30152136c09784b3103e48ec40c80b709491276152899302d6168423fc3e907d61d2c2c0926488c30f3c103819688b71d2c1f283eb07d21614389845a87f30f941f583f926124e6c07982a50b4225bc22ec57f089b136c410911888270f941f583e90afe155a1fcc077130a251c272936b0b420f941f583f912d615fc2e18ec510910fe61d783e507d6544c385896f0afe47d42e143638afe25ba1a3c3e507d60f9c1f492651a32347c695844f0e290a964c280778ec601dc4bf82a500ee14fc1a3852b08ba0fa44b288ad0a220e8405d9323260224da152c6550a5601dc15283630b5a0fe40918937078a046c24e858702d214fc1a7930127160da44ce866106610fe624e858702d214ac1f283eb07ce143428f88290e9620844ce841309b10d8e24e845d0a66256a152c45d12b6127403b8533119a0d1c295849d07ce0fa498c8b91016e046c66e40778a5612741f283eb0e9a129c2d582a502d2161c316881f00ee0d8c299847f0bba136c26c811b0e6e03cc07e870b172222d46ee88b286c716ac3a68321105214ac22e88b91722046c270932d125101de25385ab0e9a1274152858702d20c843e1862d0f7214fc295845d00ee503caae892926ee247203bc2a5094e12742c381690c5a207c40b83470a560f941f583e70a66113423f84db00ee046c07980fd02ba0d5449142a5914e163415284a70b5614fc295849d08ba09b41b188b90a66198a1b1c2a5068e05ac1b142a58a5612742c282a50a7e53644559025198e23e41558914854b129c2d583470a560f9c1f482a5103e206425284a3016e1ae498c846111850a96152853f0cd90a9624e85850afa14ac1f28993054a1c2c1fc80f3247a229a253c74d0a7e0d1c295849d0ec60f9433288a3094e1644136923d117e03cc342858512fa0a942eb84610e1614bc40d882107f11a163b1852b04da22fc0b58591247a03cc29f849d07ca0fac1f4883b1046136c336c52f0bad19963a6853f068e14ac24e876307ce0fa40b485870b5e0c8440d84a5094602dc35b86c3120a0f1c86a931e8a7f1d8c4bc8665114e26642d5874d0a561ddc3ba849d02d2161c29f862d064224c444088911326262c9ab8805122222bc47a46658a5605d42c8826d247a03cc4cc86550a56129c24e86650b0a1d2c22e83e507d60fa44ad88c70a6605ac2ab46658cda14aa1a3c52b093a0d1c2c286650cdb1dd44c94665893a0d1c2c2845d0cca12bc4af46658a560e8c22e87650cc90d1e1a3852b0eee1174332c95b095a262a1a3c9990b1a17542db859f0bae14bc295849d07ca0fac1f4874d0caa198c45381691076177428f88230e621cdc08d84db1262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37d2407cf4308863862405cf2d1e6610dc70b480982e252ba403cdfb00820bf23e9c7d30156008a402c5a72be11fde1588b848fe30b241588b988fdb2eb4608871317f1093e1dc8847049e213a358c561255d1a8635886a101f11f4e3e980228fc755bc3e284688d9b1b341f147dd85860abc5bb47db800a53423ead3bd11e6444c7df419f879e067a23bc74f0b721304aea840b0e2e15ec3278743022e051423b890081a7397c75e80d31d111f4e1ed92228f97433c978908c8f8314b4292852f0e621eda39dc3890e751d8609b87608f6755b444040ad814e02b23d7c6ab20e91eae16b81b08f474aec48b86ab0f011e862598f5a827b16e41e79041033604f4103479f8a9252623cdc51d16c11e4609b93468f1f29d43898a5a8ec304b401147478a92008c03f93a28e4b01bc011462d8f221782295c4df1a5a026a28fc5a70f3613ca26fc09b090e1dd461d80ed0a56026c24387751876137c128848720fa0f1c04d80ed074618b4359944489bf026c243877501da30ec3b987751422311426f85830ee6147a316c6b320ea027450885830b7621243dd878d177d03b604d848729b2026c076862d090d1c067ce85d68c5b0e8c980931f0c5903b6243938f01d918be16c85ca81db03b404d84870ee60e8c31693910aad03b6243938f0136121c9f4939b0202167443a877320ae05b41d1874f0c5a0f1c12883850c5e422407646e983ca0a722c7cae305722d1a26fc4b3096a30e224ec1e706a256d2243c09b093a137c374858f26621aa43b88f9b0ec2175c2ea856b26a6121c0099193228e3812374c09b093a163c26f87710b6e1752303c3ff0a961192251c3cf0e8d127661d86070136127460090250dd2184425185831421184683985f90c4e0eb43549075008a09440b785db079e4acc0d891090e020794253c8d901f1128e25385ba815b02b401141b9813a128a0dbc1b703721952295c52b1421001e3d98006893b18447bd809a82131e047ad409b9886026c08486070e4a463c1ac849c8e4b042436bcb4b058230fa34ec359231d181e3038c008d2b0f2c9ba46118f421e7a084c09b02120e7c93387450d2a0f1c9c884ed000218441638ae68d2b026c08486950eee4c5434d4695873e499c316c74500022e3415a861198821fa45f04109a04a3004161810914222b9c53b862d0f8640dc39287fd03821a045df4109813616dc08483cf0336218c061812f09be3004161902514221ab42ed935d2b36153434e45fb8b121c748fe44df8d2a3002149c0cd1d45026e61d809b09be0a4c30883a1272212722abc557152a0b045724557858e0ae45a4429385262d1c1558b8885272e342c082ab0525137e61d90250136155c812809b0f461b5c2c084df0bf631143e4878f112e1a144ec47a3a0f61a6a3c7c5a70b020f0cb0c8d5d01c60354b21469b971a0abc573457d8b46010a04dc09b180215f461d4681871e55846a7457d80ae129e34d8846876716047e2409b8766026c08484a70afa181e15e8b4a8afb2ff459493d113e5129e60082c3094e28345718c3d011e0ee42d78bbb2b421db49b186b72b6254345ef44a784a20f3c50884a70d5a15f4acd8057109240f484186810af20da40e2870b0cc23664a48874511aa45240f2457d95622ba402b8849109e5584303453faac23612253c3a50a7d04262be8c008137026c15e8c008137129c5a583cf04a20eac084800308c2081c097809b2081000e09481010005129e2be84a7204a2ca21d9c78f0f421e7c8128c0105920b0c61c8a0f15ca015c1c78849109e420c4018369074a36645de8be12ac20eca3d0c2bd05822ffa3cfcb2905922d223c7c78f16da0b245c5478f85620ad45ff478d872605ea3c5c5e724211e1e03281468f0b01040b3475b86ce5212330c661177d1cbe337832127dd04261d581088cc7198c8e346118b0216ec42487bb0c222842330c7131859195632a86608e1f166c8518181247a02a4080812f08c11bfe2dd87c128b51bee2a783168dd71eec81846e9971a147462246e3908a13ca36bc0bb017a2932366c2291c751a7656c95a315611a6e81b8a77076e512453b46998ea243aa34bc1c120511a561648c3e8d0f1a5c331c8650cc51a169928a1280ef01dc37d400780ee001a336c0770f1d199603b87848cc701dc41e466180ee20fa2f0c0770bc1195603b878c8c6f01dc3c3462d9b063112308d40116950c7e1e3839f04a20c7c83e45fba85e48345c745dd8b0a1c4c3ad45db879e05bc35683a504a207349548b4f224602c40f2905d11a9039ea1792ff01cd165e103953e8afb0ac45c6429385262d322abc39f142214fe841884900ad14ae9e88b4a8a3f30fc6dd8b8c8a3b12cc19245118a3a1d5a272c5810b8a211c81b8d8289c3165c06a80e32be5137e526829314f1129e15e95f8893b2d2c15c8ae688bb0f3c431819b0252081a1a2c1fd0689116e2c68db8889b4e6c080909127d21184054812e8827079415043f189621ae4b2741d18e16477a0e7c7c329ed00c60e781d100610d261688349292d0fae12883cb052a530c5a7912303e607f21f4c5890f7222044cf942a87cf1ddc66342a588064f7a03bc0771331077e071963c80ef0a9403b858307d60fa49f381de87cb0e3409185ad1141095634390ac80ef01dc12a898486c70f242dc849d17c50d1e2d5952e8643) (ReplayFast.packedGroup 6 0x2aac28f8a30861f11cc36942cb819a021c702428583821ab4814425d8e860084383839f07b20f2417a86d5019a080412e883b09660f141e88f211d323b8c1428f11216649ac3664285850a0c3c16580108e870084383839f07b20dcc1e480cd10761d0c032812d0fa520ee0108707073e0f641e48835819a381217ac0cd09661b3c74c8f5505ea1ae434b47438386532a263c4c70e8500f6020803d09e920c60328069267920be2c08583143904fe3dd8d5d13fd014e09f80529047091c411823e9027091c11f861d24711fde2418f2e8fbb3a8c06c8e248e0f0d6401046cd8966227234bc0bb017a29521f1c7510d42448a10ac3e30d9a391410a8f8e84630f242dc816f033608c404c851284ab15d412a465f84a2536c044803f2995135e7658f6109ae3cc22b9c5a720be13ca14cce01041e37fa144ce35041e395a12ac5730e0e0e120fac395072627ea0e6c44b087e3922010c289039a095401086ad1a9a197c14c81f48cbf0a2412a80210bb615c6259857118250a260e685bd1a5a12cc14441f5819a1fdc75341cd8cbe094401085bd1292073435692a90d2e1e9c81480ab0efa166483989070e320bfc0f288d901f207d4334926e83eb0b4c3b0802302ba07d4a4a829e8cbf16f43be89490d5609542598813096616e412a80210cbe15c43ee8aca802f005c810481f8b2a23da409c0cd1d321fde05d80bd14911e9e1d290648f371584a05465fa96a1a5c1b99484894b0e94a0b42999a9607343798f5b0d8a1b1c06e865f05323a9a12ac2550f361292291c4c10a4601cc8cc479b8b7a0084b2284e18efa1e82252c25500423e3440f432585920ac41618aa884ab008412a8583064a129435692a9013a09a4b1e44a5894a09542c184e10beb0b2454045418ff616ea252c021064a176c084432584aa160c2dd82b110921eecb1e809d00421fc435694b505862aaa12ad02504aa008481283250bb60812192d0250b7a1e046968a0914360fc450f4205943e14744ee41ad93fe14dc5034021804206b410283250b0616ec42487bb094a59ca0d6c205035a0c9423bc5830b7621243dd8834864b40940d689f8840b2eb40d6c4b30042409410281ad0b060c9423b85bb10921eec80d84a581e654da23bc58309c216ec42487bb2aba29d2192c58309c2296a0d6c255136220c416481ad1435095640989b0840b008410285830b7621243dd901b01e654dc10285830b7621243dd963d013a213c401802104aa152409984770f765574619853f18690956192825488ef1acc2cc907327c217d4246848b032a4f12192cbc70f360b243088bc284ab16f43fb42058b7205bc01090250b7a0c942608541094a1d3c1d685950af604cc6f391750c9e08143c086ab0c2211dc3b3420584aa0812252c541098245d439884a50b022872252c82f0b750c9625290250f4e20ec503857f0b76213c401883d064a18444ee483d8e764f8c4f7483ba04a129441487a6905f211c4468daf143d1e9e50485bb109240f450393351439129681289e4804312cc81284a5004227e42c1878f909a304a010c4a5004229a2252d0250f1e0edc9da883b075a20941db85a713fe3f1405d94490ab20b243e382b114361e9c3cb89dd094a1ebc21a882e90772094418c3b314391e3e81280210f1e26c4418838d0b060eb42dd88490f7605ec04e87af150e0c9452948318f1e20a62de8f7a8f1f1e3c2609025004226c441485431e9d20a62c1852f0b7621243dd903d203603cc54281d129651e3e259902500421e3caf58555108e212481b87bb1052360c418478fa04a1e3c41cc813104b160c27048139f8a1f062bf8a068f1f1e3c812802110261aac1d689b10b06407c42487bb2c7a02742cc907320ea4f84066882504f609e4070825325a6189c01f848f03aa15ac158876100fa295486d87c090274094010878f102657ac2aa88490f7627e45d68835aaba2fe2418ca6314ae55744d348139026160c2bf82c91409204e7e288130aaa21243dd89b12c7a027435988309027204c359901f10921eecb1e809d106320c42454813935614dc4d4478f8b7a1ca44099025004228247e28a090f1e2a14205905511121fec80f478f935626a44d989a30a6e15f2205c78f150905162c0858313f5034e2c1857f13e100862598021098204242dc816f009e16f441a8543026618248ba840b028a193c988877d2b0e034a41ac16f0d5616541d687670a8604cc308847681a7427c8df80d2804312cc010482997f62ec4aae89fc8ae30c945b94021a7c6008408490732b024f8430881330d5616e40cc800b0616413429685711ef900862de87290042204e3f6877d1eed0086010852f0aaa21243dd90250266282408485b90d5a204c1e791030f9620a43e08817978e205c61a48298b7213244144813a04a008429788128fef1df47ad40218e5216f401095eb0fda1df480a4021a04a042401087f7102520ce2d295fe90634b4c13c402182661ab42dc83cf220618240108829904a02c40cf4825a27e09e2084c5bd09660422304c1330b7218248ba48238c3a19d240fc4b30b7a0a2240dc66f0de11fde3fb8bb51036306440ed5a3184d206e15889dc902f557450f47f78a6e1fda409c55510921eec81e87f710262f14aae8a1c90270ac499a8b609023212442788030d01203e058959b11fd202e405880f0852)) (q (ReplayFast.packedGroup 6 0x294c5cf85bd16e62e3424f857f11f22e1224fc3b70b4e05ac9e193c102462da44718ba1170a1d349a684bf01f7127c932400787ea294c5cf85a709fe207c4868b73170a2e841db857f2c42170c9e193c1109201643dd939d13ba215480d963d01d2243c07d808d000d1f6e4ee85830fb5224e01086890ca91e5628480008a17224c39b879509250fd61fa850b16c2222c5b9492993ba4f74583492593ba4f4458345ef8bde555a491c7451236000248ecbc712371cdc5d44903a8be5822285c50b120524664248840922b0724b0b4911a5423722485ca8f158a01545644909a4da1bc23a4cc010a6a2fda249c58302d212fc298849306c1142e1fa888b0e91124e249850a920f14c49e949058a62281a429c73713d5208629d8bf08e93147460943638b3648f41b181848d0f40f43dd839b1aba53c43ac809d01e61a343a4460b8c161a1a342cb690a762e8232acba1171a14ec5b443f18b062e8c1f88b9a880b1014a8244d989565972247c89d0d09094e129922287eb0ac45b082b10caa2414295939d13ba160c2dd88490f762084b1e809d0b3241cc359870b0e422e1429884bf09b20fd4247846f27ce2e8232ac2b1173e015c424884f207a200c32a85790d1a1c2c4828ba1071e0f4468a82c310a6329a482c2bd160d240e28e8bc6920314d42c189fe91ff2d0429b8b3891f700ec8af48f987521c84aa688428f83160c3e048f78efa3ef247acc35143e45ec5ae48f396b64f7450e482b80ae2882287c737235e20ac28748ef94424f745af46638cfe198a28fc5430a3d18362c9860c85330a6410682271d0523b6095959691bf073446f48eb86d2490a474c36901e1239e0068009028d08866998c5d044234320e6c8e7039a22d2473c439088a111c72648e59cae584c2198e4e91bf392c72a41f783ee0cb246cc37306f20d441964305860a2242466c7731bd509361c8824d1199235645690da91a30da448c48cf85ae04149a548c3a70a36122ecc3c3206e2234a1794f7016e046c9dc94b70bb112b64678c4a895312b4254487183e647623f3c3d111862f022ecc3cb10e10d961d7859d26de1762151c2a304a61fca182c7e706ca092c18245ff86f20b542ff48cf8e8a533400048cd8d862342464c3570b910bae19d82ea918f0b4481548c3980a2bb2182c3ad06091fce081810f004506a62a191f8834f069c0d487f28397072c01141438b72050a45fc7772b2922f62c584f68ecf1d9ca0748bba246096a1f5c3a507d51f3e1cd87ce916722cc20c48b9a9424d8a36fc6df1ecd22dea4f94de916b3f247fa84411cad22ce38a88ac8f5709441e587aa91633e7c4ab88e4915b192c867829e915703a403b46558b02574a207c40f08221952453c39d1fa91d9e3e488972bad0c1613b95670ecd09ee12b887483870de41b583048277027413d827906f2094c0e1813b0661228e39b9620914358a45e8489da35e4c944e94895911a2dcc9928c12910f46bc52f48858d86294a43ccd370aa90d361648b5485c30d34170435386a6553a3b7c6c70edd09160f3824490eb0f2c89d487183ce48846ce4345800a0d12437c38f071a26ca435ca31036a2912404c809004521a69928a86907b16946cb8768851f05a49df8397051d206e90689b48fb74a5c5d043e587760f92375c6eb10791a9e353881a85f70bec3ed449d87961272420c531108114ee27f853a83eb0e240fa47af875a1eba295c0210a55218e1288d9c8cbb0f2c32e45af8736261a249c5af092515de1c685768c270edc45043618a620d821a1c0350c25087e10f834284b70e9412d485f843e4a4a42ec3ad0d561d9a42dc3b507720edc52a48598b020e3c0d748558b060e340d74853867235c2422c2a916b9050e0a1819a907f365c992483d907a2dc41608afa907b0ad41558b2c8fb30aac59747d5acae2dda3e5c2bd05622c1a375c2c905620af458245d983ae012402284fa8aeb37f40fa8bae868b09441a244c7a07a131a296d5f70dde432a263d3450dd5008601087a0810b02141f1c40308cd0b765cc86c318a1082e2638528817b02f405d8a5283ab19bc07c413f85ca3b62010c021041609441e392730bb20a346e280210416176414680ab01621d841cf82510d5a09dc891809d0ee616f41f1902526fa49cc1e382970dda449c8a394db00de189c0ea87c50bce09aca9d82dd069e534c1539663096617143ea8849027e2b5216ec25121020b7429685750709189e1ac82468bb316f4010820b07c649cc2ec8da700da451c41d909c8bb316f4010820b07c64df49398251073e0a5c3bc883b20e656dc84e82770c4e0d6484491470e5601f4037854310260ffc232452d8a5a149c2a487ca87c70f1c128839f0bb21f6432683e3107a0a3435680ab04ee20fc1a2c1f1068a0fbc1c2483f8c9a221c702483d8bb21f64326937d04a20e7c3bc90871076422483995b7213a09dc3958d9d2b720d640f480ab110e150c0f0876102c520ee35688e8868b0b640f983448e875404296470783e21f6228fc1e102cd097616382af1731082e010820b24e60332105c25d0042147c259820a84d7157c8d1420b873e441c702803b0e0e3c441058f2107aa09aa383d267289909ae6938203041e3c0c7a8861d04d6075228fc4b304ba00845f185f30a3d1b7623584650c36220a33ec5e70cf91b3636e8f548a3f) (q (ReplayFast.packedGroup 6 0x169c50485c3108e40dc03d84e928b60f1c1aa839d0b4e28242e18849207a211c2f993d32cd21c2c4f582d11bba0c0e181800500e117ce59082d126162d72274cb2f098b4f4c4fc43e580f60f760788327a6fa29a203dd27900f5043e16187e080f7043c412807a828f528c3fe410f81e20a9a03dc2c3057a26da006c10f001a0d541a5814700f6207c1938bd107764e740698210864f051c03d881f273a1f047e2810e86131bfc9e889e6821f043c0064147801a0d2c1aa833901e2121c03d83a9273a0f74297832707ca044ca1f87210b2a057c27c84f7250a18842628309028e0dc4a5385fe87cb14c448295e707ca2f6a1eed39d06aa121c2d0834b06720f74274960d0776048c49893c089d316841db885513d6168409196270c250f761aa8a2286ef211c81b940f17a101ee006835501e2251403d432794d20a9e15e8a4484532f2c5ea857f114236c2108c4b30176201209bd45b17a1043e1aa80f11445040e091861280f70a9c5188fc5158d003607885bd042205940b38103021e0c9c03d83dd0e9e0ea4038800d026e22c48dc85e30c8e51b48b6407b864e08440b3810f20a605947b28e291e5601ec274822906ed0c9e1088167021612cc19344e9879604e4453894887bb550c3be43278be624fc80f42f18ee6553a111d6232c4a14c49878bda80e30b449b2827b0fe500360a3800d00e2244210ec06b2a610846078852f0422088c10e83a9273a0c9c2748109078e0f7449d854905e113a6b3184e9127e1c0a178c67b05e10c9e40f8113287e1c840ae830711ce4dfa178c4b32c5d08769be82110a5e03c410e4223842216f41e582d126ca088c3a783a911c609ec3f983270e32057409c8553084641e417844e993764f4c54942f185a24d9413d87f32a520094a0e926307960a042de83ef0cb218ac0f987811c523cac8778f1a84470f2c108852f01e241e410ec5bd0f0638a47958a230446169c2f9890b01b24f0a108c52f01e2550c27482112a920bc40a680f10a5e550c2748211273a252c2a48543026e087407887432a7a1bb433c86471b920a7caee92a08e8745b4a6991b90bc6074c022c04505ff577407042f181e214bcaa184e9042255240ae810f022603c4297954309d208449ce894b0a9208741d482f10dda4a846e48647118a58b433c42f1a2da534c17f946d05e242a4a3785e70ac2157c3a1421d89662502108c5bd0efa38a4795833f043a057408d889b042208a478d837786ee3db244dc2a727820f0c1dd8abe843b043c44d8229043a3db49508f0c89d316f4aa1944101e20b449b284e9075209ec3f9832724c6507438c81e507960fbc32c81f3119509ee0b9827a89d3231c16883cb0a5e03c42de877d1c523cac4aa81130a86153c274815d2cc24d9c79e811b1e9a10ac50085c3108e40dc4a9821104523c6c7b681f32a7a19e24aac5bd0efa38a4463852f01e228242de877d1e56288c11185a70b86211cab58af689d7587413591f6801b45b4a698071028e46e400692aa89d313a4275495394564064560493f90921eec54d93dd138103c693c83cf127e0b4409883ed06964d948ac81f327ae41449ed856901861fcc0ae80f108c200fc8ec830692a32f748d78c36929f15240418162927f24fc1e793d7129724e42434949890e579c2988947857a2d024a2c2b905862cba4a0c9410fc257aa4a0c55510921eec54d93dd057a26e249fc3cf20f124ee26f8939926627ac49bd3d1164124ce29d8b5d27a2287a283c0011dc6142479f40fb82d6170c423903707864d34b10942f29ee141c07d49318b0627e2495c11b1fd92456505930f13d11ce64f3873916351b262e386c8921f0b1c15c8b5491632444a6944eba50a13ac183489fa512212240acf9f1162255c44f8814919b43648f4472388623fa238fc1970336457c9a944fda6a6011c135437780e213f2109c76f074e08ac14d82a10d8a0ddc391821287033bcc2848fdc84b314ec4f6422b86f224541c0421587521aa4a8985990e3e1c640f282590de219ac115407b842a4a8403d4739872e160c0bc464ba16a192c14f420b841614921a9c39d06a5192e14d9089210e192c1c045e1a0aa15e44fe42ad8afe2fe2060c2ad01821ce4466809a855b14ac1fa85c1018229dc61f85e101da283c15689ca905719cc23540c181821704495873907ea0efc93c94d91056160c00f869709662012415c5a721fe40dc3e48847112e4c9441540c187ea170449585bd121e1de406684b301823af2497ca090dc5243e49585c124f2008440f890f002e24b61558b54925717041fa892a8d171a2c07c400f801e0592495c021124b0aac522490d8a3a291a434c5a30b86211c4468868898f0e6c2d393fb2782170c85287da83430e941c78849109e06842634573897215ca422cc350a6e30a239cc90d0e721704295801f1089243e2c1857f003e282a486c7390b82224e00f8c128e730fd453b8a69004257d2336c5830afe26aa2f0c583002d17060038b60881f14dc25c85c081ef14c425f80f70e1a103c33695e30e7217821d9c5811099001e003889324f22492003c00707ea294c1d98b72915720944ee47db80b222ac0bc449f8fe22dca003c3f5000e294c5cf88cd17324e743ed400787ea001c5298b9f093e2e342988b8511c62e849878b68893f2dcc40f8b850afe3f12003c3f5000e) (ReplayFast.packedGroup 6 0xaf459140f580ee04740179309022a01542d3813901ea058e2c08c1081eb03d42e1413980ee0474076802f0226003403d930906ed04760178077001a0d5c2a1816280ef045400680550b4e00bc03b95c7023a1f0c81b87bb0272026c0c382bd0e85061e42385c30a6a23cc59c83e913fd04e600683e500aa01dc15e8718823b571c1db83d106ae169c08985bd203204740c7811b016e05840ae876f0a8601f420f809b0efa1d143ca8f4c80ef015441780770b4e042e25985c480ef01dc00680550b4e211c42490370f7640f409c809b281e04745e8800d06ae015401781130216062c0c3411d86ae04720c3c00d06ae01540178113073a042c47796690e164cdc9ee89ee827321243dd8847206e01dc006835700aa169c0178113030e042c09c818b8b0223ba0c3c3e50a860d5c089816102360634a7b83bb17a904e601784c10a86212481e87bb108e00341ab80550226042c47781d12cd1042e1e3839d111a40dc869856703d6042a03bc0550b4e00bc3a180770b8614bc09c809b0a6a2d6c4e68317167104e602a800d07ca1c6203bc00d06ae01542d38847206e01dc04d84c5023b0b441e581e705224d94196887b0046046c12b957b031501de02a8743001a0b7c01783e516b621243dd8847206e169c2678187077606340c789cd11e2016408e8076826f16045ad407b874e0d5c03d800524c5045602a85bd0ef21e82085c22b0e36070a02ac02f00aa4c24046c5bd11f10156017881f11c60154772894a80ab00bc2d38055103e210c26f84b329561714480855480ab0154006802f06ae1c84a5c8113038647b41b882d50392207c42184df11c650fc2d38847206e503c34f80f903d656245f781dd13dd0156006802f103e210c26f85a700aa211c25985c50b06273202ac02f06ae47b41b887210226070c4719037281e434c592402f81e200bc153805480f70d5c1d382d1052209ec9b28115004501561ee802f811a0034896802f057a0ab2017c05500f60edc017800d225a0d5c09b810b0b7a08543be93c11eca046c2a9808702b901ee017800d225a04dc07685a72bce170c4239037104e503caf3835704520d2403d8bfa826f023415e800d07ca00bca2b912d026e00bca2b884d027104de2d385c3108e40dc09b4187909a2c92046c055001a061c04685a704222d742e1834916b60e3c1278b20830f00348968b2e82c70b4c08583a7278e166c0c380a909e21d840b14215827203c400684870692088a0b1c07d02c504e6297802f021604e442242118a5e00bc08588ff02732324006408d8b0215fc5a14055a73a00be0788211148a084401789cd0fe6015404683190f1d0236108802f11fe01541d4874f05a60234168834b26ca01c413d8139129e008a046c58304222c8410a841320422d52017c327042201544e685a70b06170c427880310921eec423903706320ea40178b2f2032406c9fa8413023603cc19c8353164100be2d385830b8621243dd8847206e0c6427f8b2f2786406480d963d08260164074802f011a13a2193c211139a084402a83a9042a0e342d385830b86213c4018d4f067221243dd901b2c7a00bc9e1808d108e40dc80c80e901e6046c02c841309d213fc1a9832716a913a609387b111e218da209c38d049e2d72193d297164908563b98211842a084402a80f1057a0c645344215842a03c410882bf1501085607883270423084402a821500190d4e16883cb10e60064438832c86330ea41aa82f0842308441a9882504230c64108858326fa4a5c60943e587960f921a9c2bf14350c669be89f885f721243dd903d133e1d62108d37d181506b6043816480ab084418c8a090be6015432c878f01360f1c1f2868680ab17cc1ab831914124f440d68905010e026c16980550ce6091c12481e9038e008c12b84e906ae06b40438673048e07a412483ef0c7614bc1ce83c705f62d3c0b18413023602dc259961a80ab17cc9e883190b7a1de41a98055057a27ea02ac5a700aa0af44fb44e99f8a21344fe431981e22914184d3d113610846504800d06120f1c10885a70b86211c42487bb06324f4c47a88f306920e640a089ea87cb079c6c74319939a282410885a70b862124184839d001a0d5c5ad831905a21c62184c2110b4e1e3c15e84e8842303c42d185ff148901ee168865d125646c2006c00d00f61d3c1d483090422207c421859509be415c49c421180f64e74006807b0e9e0ea418483e50f8208443434805920a28423f9c65916951e3e4e68825165d18ae2aa88490f764efc4d844c5a81e2c82184c2d1069618aa03dc5f3212601ea07ad30901b61d2203dc5f3098a01ec3c783e526fa03d20a2d3d1143903d6089852f01ea32f40a2830881eb1d2460889f928ce1a3407a478f80f61dce9be8b2e8e8716042c189ce8e3320bc34345f3a4f24df42f9421184224f441dd89ea8e074f4448246878dfe2c8232cc531168117ce1f28a0900f61e3a262c5f3212617cc03d80f126fa13122ffd3d31361131e0788a44898b051432c85a70bfe13142d385c3109240f426782df11c2271c263905507761c2cb06834b0d0d196651e89a714da4f4a2f9c07b26fa30441f285a70b02170c4239037001a17cc32c807b026d196608583a705a20d2c59545f387ca169c50485c310921eec2f988f28c5701c459545ff93f64f4c59845f387ca)))) (q (q (ReplayFast.packedGroup 6 0x4140b0418584ca3ec2085c535184503d619e81da80b3016407a810b03a20aac5c2410b81ea30d202cc00300b103d607a8059000e16f42cd818100060fd408581ef09fe16e4939819902664f5c9f195bf06ce0ec40c284f100da018c037877d042214bc10585290bc6190c0eb8f6d1c5233147a642118b7a1df400387290afe084c259821084271694003916f0f6e06bc7bb8e2910ae3c6a0f7c10b00b2000c1fa859b01ea03b429884bf042648f407981ef173e12cc29885a50afe20fa109c1290a6215fc1dc880d269a1b0c5cf42118b4a15fc021883f16e907ae15e8b208217016407a810b01da4e6c080909109e2066403793e324e616e40c080a9025e0ebc00180070dd61aa4a8993e12b02082c3cf91a709d5042e001810b0252536425985310b4a15fc41f817597320b0458341298fb22dca085c7cb0007060400181290b2e04ba001c3cf08c2066c08080030ad223a207ac0f5021649cc609410b81ea01642d19623000e05d45ae82ab174103d6584805907a2001c2de844d0e521df407a810b03bb1c4c7bb41758e1e11345d887931829042e15e8b5e81eb001c15e8b1881834f44597408d800e2c5202cc0590182023493980f502ea07740f540f5811a04cc93980c100b203d40f58583000e0af458784b30b7620cc42787310586200c549873b031a2c72046c0c100b2023407a93d103a1023608580c100b207ac2d180f5079e160c00393d10b762cf4587884710920e4c44687bb235e05e458e80f302620d3c0ae8161034e0b84940852f0e6216bc0468b431b7e2cfa0f5d3d1164d077615e81d18a3a2bfa085c059128d03d69e88b448183281c02cc57f0182042c02c82692ab9016607a85a507ea0f3c0f581dd00b204c40d387310422074404d42118b4a2104853849283d7001c93993d116190166003805927a22c4202cc5a5000e14c49e98059161507760038487120e2c320e8c4df07464c02085c0c102160fd4aae87bb109207262bf85ba821703042bf81c9026203d42d281d12aba1eec424810a83a315fc00382bd096620cc39882c3031a2a320e4c57f01ea072407e87eb067624da0e4c00701ff0af458a40f58afe001c134955d22f62c62060c1c901820fd42bf85a301fe49cc40281d10b86212481e933500ee03d44e741d18182168c2bf81d1100a170c423888d091e22744ec41d19272284a0e4c0c107a258d20c6c35127590306685818d0182121a0c6c0071272061c4fc857f1a16168c1e788050b8604c425f8847104e22340c681a70e621da4af1849706c1069e1a790f4831b15fc68585a3100a170c0c5c8490f76205a0c3c2bd139905d65c38b4505522fea08ed1af204e1cea08ac2a913b903fe4ea89c681eb0aac4ef40f1800e2792060d273142102964298a1e811b12c435c883c80f70d3c56e40778746499a02cc50b235d01560cd84fd0e3d00be091850e801b30549878bd2800f00bc8498055000e00bc16f800d01820fd402c89b10b42061a02ac02f212601542c1800705be00341fa89b080ab00bc390800705be044c00680c107ea0154297853509f20ffc538405985be001c046405585be00341fa811d000f016402a882f000d0156849802e800f0b7c00680c100ee03c402c8007005e13fc02a80a5055201ea052c2a91821015616f800d018201dc29a8059000e0efc0178113099e1684052805480ef00bc849807681e3016401782df001a03c4003405596b627341cd805520a903c698480bf905e1b8a052cb390e16511a03bc059105e045202cc2df001a001c01780c101fe029402c80bf055213fc03b40bf85be0034060802f11c603d459040a585be00bc84980ff001a001c2c189f90552273202cc2df005e424c07f88e3001a001c1df84cf0182168427f93fb0b864f0405f88471092048c81b87bb01e20aa44f387392cce029402c40f1805e424c47180f1138903fe01785bd1dca0d548f6837115b900be16f800d07ea00bc07f9279136103fe16f80ff031600bc00680c102ea04520c5d457141105d627f92791009045616f811481ff0b7c00683f501fe00bc9ce89b081ff00bc16f800d000e05d49ce80ff0afe034c15489c881ff0b7c00680c109fe00bc9ce880501fd05d6006802f273a1f0416f80c1000e0efc0ba83c505a213fc40283550b420fd42e18847206e4c2c40d417589fe20143e093c1024627aa08ec869000d045600680ffabd2001a078c2df001a03c4003402f85be003406085a109fe0fd4017962527a62912017c2df001a001c0608583005e160c0ba87032bd103c62c195e8811b00341fa8a44805f13fc3f995e8801b003401780f1212626c407f808d022a0e342c1802f001a03c40c58a8514ee047417d8c98831702342c1800d005e044c078854309822a142c995370f9e168c26c8a70830f4f4c08ec52f0a6a2a1418b8a70822b00341ee40ff801a131a046c08d005d03d69878b5c811b4df404640559102222481b879900a901ee2978749062e27e203bd4ab0e9101660c7818d00b203a407f87a90cca249c091893c80ab063481b874b02d6063c0d387da801b0154017811500ee047407680f5001a01ec2c08139857a2d6a03dc5a70b8614d415e80db1671003607a83b700ee0474076802f0226003403d811506ae01542d38847109240dc81e940f031e02dc3a284e704260dc49a1870b0af2) (ReplayFast.packedGroup 6 0x66200bc017007a00bc522858301e1005e017808d002e4c244e640a98a9e511ca9a84c30e4d00be9e88017005e02a41cc854f0b0211fc288402fa7a2023400b930913fe02a4017808d002e4c2425c80db143d02a6046801726122874054808d005e005c9848a1b019e287a080d0cf222900be0468017261200f41844017802e2d04017857f002e03c64268b5c80870e4c09b402f807a291400bc017008600bc61983b31869010e02180a9a9b20232021c02f002e30c40678c34805f005c0c7401da7a228244268a0a802f023401e8007002e007401780a9008604542bf8a85109a3152021c3a10afe296c2cd901d0202010c1a786ff175102a605480f1022b11fc99a40f1803a0512054c00727a22792017c01d011a00f4003809b015200bc0d78a5b07662f1a017ca85271e00ba054c01d013602a40d785a10a624f4c07840a98136168429893d31439010e0c090a301521d1a00ec08d29b200f41608a810afe21346284017800e010c00b857f176a309c99a85411111005e01e8043011a0074a6c83a10afe29c4611801716fe4e441144043811a00742bf80070a6e12e408a82230ae615fc2d385bf108e097c1c88043173e0f1c9c78c5502822fc212fcbc501b62f1a111c007022a12e429b803d150a15f452d4115811a007408a857f0a6e0ae42b983a1109a2e849c88af6822b0234a6c808d003a4e6c00383650a6e0e842bf803d14b6023401e8115272219ec5f28a3110d601e47c381571c5d0076046800704be14dc5da822329b2007212fc25f0afe27fc2598878826f15fc07e813684bf00f412f822b097215fc43c8a1e84bf15fc25c862a848b4c349408166801f003c0b3422384462ed2114c2bb15a5088e40e89fe803b15fc4ff801d1845058e4d68531135504de2d3889f0b8504565438a8114a612dc538402f98aa00bc5f840e7950e221c53b40db8b4e1392060c5a50229023601e808d14da030406d84b302c6171206dc847206e304c6c18a68818303040468223026e08a460983c3048a043406d84fb17ee12cc04e80bb289216ec9da80e70f8e156421a879707f109165fc822b8afe2132114c137108e40dc6c1808d1825088e09b808d0423302c105c0cf182507261a88244826f00f4534808d8182072415e803d042229142d3808d0416036c59c84b9026e1712105c1470415023601e80c1057a072452283af0d5e088ca898717011a0e240a382b10586023439d8b5d160e2c8454d81e5066d088e15e834c8417001c8b782c916262d5c39d84db2066082a0e4c2bd042200f40e4834d028e169c04682b10e760b0c5a08b0715362c842bf840f28762ce20e4c1c91481084615e803d108e528c522420b85860b243758a9916b20ab458f41af9b6a210208ac3b9035d04261b3958a818304240608114830f0f0c1df8b76803b0074aae411593f2042608481150b06061c05b8f80821300f4afa8229022a088c01e85a30b06084408487ff10021eec3fd901b2c7a1714079809d041608ac12f420b8f7655740c7c03d14e904ae09588ce82130adc39d803d0b462a1c0848a3114be50ec12f4115830e082c0c7811513a2007c4e1418f816e27342d383b7031e1f2444b90370ffa001c1c582b713ca1cec50f89eb13820ab69c186b7066d084e44887c31092084c2e14187807a061c4fc82ad0b064f444268b32830f00f40c38583057a20940038a47147224341dc8a37096616ec43f884f0d6e288c40193b90e7628ea084c58302d21714424884f0f76200c80d81092c790ab69e88a3c855340dc446849a84d3046c309425f895629c202cc17300b1093e1c6824e8217042c61f424f8c2614144614229807a08a4540422b8a9e558a114c2bf044700f45224215a06e2234109c63129ed040e19d8102842300f40038a5a841700f44d841e1934e557453141a797ca29c20ccca2d217d01662c9857b08ea183201ec059079200f493984df2162026a02cc059007a121c0cc81a70a8613042dc81330a4a164c304806f01960ffca3241a78a8613042dc81330a4a0f3c881860900de030c0f0407b83360b3c19d898c807b016401e818306d252449d88367021a4c240c08003015213c409783f5032e018c0ae81a716ba01ec597811d1641069e0d382ab0d09069e0ae807b86a2579201ec4b3034e160c01e807b0b42016400385c5108e212444687bb207a082c10883932ce61e34079809d16ba46bc109942b0eae1a34590870b069e4e048b085ae842753645ad421180f600f40d3820b29b20f242c185a10b8a212481e8007162e50ac49c868d02620152105c1a70b0616842e2884f1006211c446803d000e2c541c98b5d235e2cbc590883305623454098873105862c1c19c93ad1535069e4e6803da7a212cc108820b00b2164c03d800713ca0e441098581034e27fc2a78511110222244468799235e27ac0989051069e15a401e82ab1251069e1e485a10a6a16fc423888d1032209c8d789eb02624f6c05b840d1182156c2ef81a68427536450e421180f6082ca6c85a100b2287c9e793d3097214bc614831718a9082e25985a1279e0af44fc41ef93f2074608e89ea82130e443a683b904be345201ec165007a074203dc05900f64c2400186ea80f704241e485bd00f607bc499893683df04241e489330b7a01ec4f541e183c254d20edcef51ffa140c7f241d188c2)) (q (ReplayFast.packedGroup 6 0xbdc00e8017066e00841cf85a10a6a20bc0c580c1035e00bcab49083112221248d785c5097a1bec027810b14e22f6435680d2805f309c01787b9111a46bc9338bf0835f0cdc00b839f05ee06ba060c3370a6a005c01080c12c45062e17b8337002e287450f8057073e211c44691af24ce27aa07dc0770b7a1382060cc290df63152052c2c3138101de03b8033066e1684060801d002e1d74128802107461d1407d80a50b061accadb909d20f602743c687b9111a085407340a5866e0bdc052800080ef01dc06040fb85ee00746288a1f0b0612f42e288490f7606e43c640c1818203ec0c58017066e047417b801d03a220941648a5f0c222fb20f0c3bd0e6e12f46d2418b81f6005c19b8021022b06642ae40fb80660cdc00b80fb003a04540f08531104a0b2453a86111861045600b82f7003a078417840fb866e005c01982f7003a078448240c1817e030400e8017150e304c164861118a103064128c12807b0bdc4d84033818200cc00e85bd002e0cdc01e8583193221243dd878d013a045419b803d1932211c44680fb235e21240c595611b822f420c5c337007a3264423888d01f646bc5f840fb807a160c19b8c9910921eec3c6809d002e00742de80fb022b427441d933e81f700f419b8c99109e200c5f9873b182500f619b85a105ee02fc01e833705ee096201ec5810b86211c44691af13d500ce10980c1022a00f419b8c990b06007401983b91b821edc138934d05860ce439886b727522bd2019c03d022a00cc0608583066e326442487bb2ce603cc3c6809d109e200c81e801d002e094409585a50e9a0bdc0fa83cb03160fcc82a868d0e164e0407d840704be081cab987d283170304608403d822a03042d282f7003a00f41dc8a1d105e21643db934d05860ce439886b72752270208ac0c1017e0cdc64c8849002e00746098c551022420c54382c306d2366457b40c181820b5408a801d002e0cdc0f78583193221243dd878d013a062a0f7c01700421d1419b82f710a6000208ac2d50182007400b833703de160c08a41ef866e0bdc0f741e1875a16540f042d5803a005c4578017075a00cc2ca801d03c341cc41486af0e2e079409d40c1817e160c00e8017066e326442487bb0f1a0274060818b8d664272060c01d0b06030208acc9910921eec060c78d013a1ebc41440bf85ee287a019c2f7003a00cc50480c1017e16942e188471092213c44687bb100604541c983370f1a55748d7809d12a2005c1f995610d1a361484e8bca81830bdc0198a09017e16942e188490f760454aae8393003a005c109818b077203049a6827106821adcad88ae083170bdc178411585ee281c01982f7017e203450e40d382de0f2c128839f213a0e1405880ab05ae081c3838022817f00cc17b80bf066e062c64c40bf85ee282c08a8a2080670b54019833709fe0bdc05f4033866e0b54019801705ee1f0400e825107724d3435b95b12b6d00f617b89f8806713fc16a85a505ee00742de8017006634b406985c310921eec01e878d013a1ebc3c0403d85aa169417b801d09fe00cc06985c310921eec00b89f1007a184411581e085ab0cdc17b83090b42170c42487bb05ee205a019c3a3002e094483986b327c2537c01991d9093a1caa109c01d115e005a102c2c9178507f639b8a5e83e714ec52f41cb84a20f2c34c908d03e60d140fe8276828307c4a61413b8d56217412895b129bd007619b801d002e0e7c27f814124ce195200ec21303960bdc00e83f5002e15c41dc811d0d5a04ec1028141003a0fd41708b9e8277005c0a0801d07ea0eb44ee8b690b060f3425985bb1066212439882c30f76329c3c683510275072e00e82f705aa16840a083f5002e20a42b883b90966072c2c1832707e10b560a08b9d05922dda109c1411741072e16489da835f499c05fc53b0e8a000442980bf17b5050628e8141003a005c83d82af15ed02fe175955c803b007405f8a5282c7058c45189a4817f1474543801d803a02fc5d083b3173d02fe17b801d017d010e2d38212803b0bd4021801d29b20b545b9401d802e007417a8f37003e05061588c1280870bec00ec14105ee0cec02181af003a2bfa0d7c1cb0a55010e19b85c1008606ba19dc14105ee24ba19bc52b002d050617a8141002e536429581cb09e640dc423884110722fe2184c5830afe282a0a0c2f50d52536448b870b002e05042958021292603cc18483370a3a2e1219bd6232769072e2e089dd00862e120d7c5c113be06bc4eb4125874a0d2c13d807105a2498c9b281ca81ef168c29884bf01ee1044092850c864f09c42e240438a62010a18cc2c915050c262bf8841097e14c426e42fba192005a17bd025002d0bc623b89f885d71eec48c40ad86a223b40568135276d0b86138805685ab22ac52942d3a10627aa15fc1ab09190ade0528a10855b3aec75a85011d5d0a0e3a6874b18a906660cc8c12832f106c981806f032d09c61c988492b3e213a12fca690a7e2a1212dc3c10e9a0a0a129c34b04b508c617b902881eb0b3c07a405980b21832038c34b00e108a62d484a884470de445b41cd8b0a09c20ccc4ff1141063e58487d4830f0e2417541458a5e07320a0c3b7030d04de1d182f081e30e841b140db82e21eaa054c0ab04a502361188be2807b20a400b402f8a9e0ffcb39878d01e6027405494470c3e) (q (ReplayFast.packedGroup 6 0xb2462741638066128c2fa8389015b16b4056413b814202e40198c1117a2304c25191af14d2225c09187c929ed02b608182c917d9028605c8033265a04ec05687550ef61ca4050816315022a1c53a933511022234aa2416382c607746184163819e077461a40a1817202b41ca932d181629a4609902501422cba09dc3cb265a16449b5810d0a9a060c9d8877b06d6174c2b484f522e6189439390891b8902b60b180b9265a00cc27f818b15022a1484880ad06ca04ec0cf40ada65a2a04056819f858a28c20c5c1630066062c628819f057a2d520cfd5b305862bc20c5c2c902c730446059091204a2cbc1b2813b05762b1a09dc03309fe0a441a884f100fa4d94af0862f039102b61e595b1232e02b205cc0071782001c27f80b9095903d6389858501e904be0038aec81734e3c0038033017209d40974115800e2d4205cc007017200cc0018017003a001c08a812f942a010a094c1e72afd045600385ab09fe0454ac780bf02520e2453f88b88253001c5e686cb14c9045600383ab02da00cc1e582510d3216740d887a31bde1aac2fc813b044607140f240d3800e29ea019c03301a64e7c5b080d3273e00cc81282ab162903d6a748756811f001c0474057800e2f02019c05701a600cc996868480af0ac427f803300ae034c996826d204a1d5416f87450332045407a810d0e521fb45fd8bcb164e37dc12641158066034c1368057266a225444040f58b2216dc8c3875b2039034e0038b930562001c27f80d3000e045202bc057173e00cc094826d00ae03d424f4129800e2e4c02bc2b100ad03d63b884e280af015c019932d09fe1d1413680f4824b0ad46054115a04a545202bc2b100ad042e0038dee80af015c0038c49000e4094a6c951480af001c27f8a9701a61e02019c10b14a600cc53a90c9124900ce0858a870b5600cc02b885b266a220444688850ed9042e02b8033021643243e5410b85622e1406dd3352946220205cc7550f062a5a02bc0b92612015c0858a7480af036c05c83a100ae1ddc980930902162e1461a856517b5042e01980b926120b7c3aa8729019a1c4c05e8ea2817302e453440fb8a9a1644086935d0ad245cc28a80f501ef4ec40c1810d025613c409a815f00ce23aa05cc1290066432416f87550e521fb45b980b9052503d60cc800081b7010c00384ff01a74e3c25640c1800e2e4a05fc0072a2d015e02b8a5300ae2e64812803317420e5458380a18d261e7202bd025007b0ad44964033807a2e7c0198007007a2e4a019ce39006600f45298057019e2e6202bc2c9173900f6158803380ae00f4a6c8b9f0066015c01e94d9074200743bb93010142298436180f50d3a28ca050c3a10eee4c042b28bf0807b028402b803d204a313c1608b5a807b166c01e923c8143409404fc007188e0b045a84077800e30ba02bc057008638e46084057a04a1baa021c007180d00ce0198c550b3648f400b803d8eea1c02019d025031d00860038c08803b001c6244017800e312a006c33d0d95001e00e8017000e00342ed8017000e00f403b83b9004200cc0d08056806701dc16482f71435008601e807707720cdc0218583004246bc39b88911b4a1eec0ef402180ee0b2400b8007003a0944010800d079e00cc5f6404385ee010c50e4077807a0cdc03b8581013e0ef439b84b31b49027e01e8077002e001c00e937d0b020944010800d079e00cc19b85a1179e12f42e28847111a228483f4077807a005c003801d04a2008400683cf00660cdc9be80770b06010c60681e117a501de00b8007003a4df417b85bd297a27ea01ec03d0592314201ec03d0b02005c003801d04a2008400683cf00660cdc2d0937d074a0bdc4fe8c0f129a2f5425e831d0b8a1a34348868f108e21243d388270f7640f4a788d5d0bc20274050809f04fa001482e8207015204bc0cf856b01ee43a45fd403d807a010c1648c528087005c003801d26fa16f4a5e403d802e001c00e937d04a2008400683cf0066045419b4033874a4f64098834b07da3334a76400d802e0cdc003801d074a00cc00680c1008600f48418891110d00f601e8043802e001c00e82f7018200342c08033066e0e9498782d300850036019833700ee003405f81f30183005c003801d26fa16f4a208252817f005c19b8007003a4df498780bf104a2f4205fc3eb0706094a006c017000e00749be85bd001a52f418c8a6a801b005c003801d26fa16f405f8033066e4c3c5f694bd0592003205fc01d002e001c128937d074a16f4017877f1a96353443a40778066005c0038021066e00749be82f700ee02fc4d989a7005e59141dc866d02c502fe00b8007003a0cdc17b930f0d5a448c12989ed1f1a08ac48a4077802e001c00e937d05ee16f403b94bd136501de0198017000e00749be82f70b7a0cdc98794bd0efe52744f64033802e0cdc00e8007074a00cc3aa8077210621240608c9880ef00cc2c08017003a4df417b89b51f8a27f2019c017000e00749be85bd066e168401080bf0b0600cc01794bd1f1a1d143d79623000202742e1827f033100ce05f8017003a4df45448825182900be3a780db0249005e0178017066e00840698017066e01dc0198583003a00bc07d82c309662ad4b2788330d6e56c448d40fb805e2eb2069c39f0066499c4914077805e0bdc4f24033978e00be07d80770066) (ReplayFast.packedGroup 6 0x8d414f43ab8d521d941b3836b05361bdc36d8e0485fb0bf4403904c874f078400e94d907430e440214275ab9a022a126c24d055609d21ccc0c1055604521c8c2b101810436043958281eb043407a438b8b7219221c1c8ad08390d06a088da6867b2334325433b9eaa3d1c2188e22866f0cdc19e833b068239421bfcc510fd22fb20dac1b515e10df61b08af486ef436486d43739e0638442188f0086db179cb4b43658bde47621b1c8d7041a234a1b0cadf0e262ad21a9c5ef231106d65e181b516a90d3631c91f283ab19ac0ea43499f4a3ea42158e4083a307440f483c1004107461dc83b503a103fe3be80fe868b29a44498b7286830cf42178e6084133c0caf782091c690cf619b833b088a10b4729433b8892111c391433791ca584c22584351fbd0c9e22b922a863b158494c43198a02140c77c43158d722e82184caf715ce14ec55e43038ac6490217dc5630ccd0bde358939885eb163490d935c85e30ee445c42ef8b6a151c30a42bb8d7646ea0d2c6bd034906664508199180508a62eb853d0ba106960d2882d04510886168830326a907ae2f1831482db4344364405185de05b41ac834f00a20dfc1e382bb053a517403690a9238a191c1f78c89287a011c178822103d50aee1e3836d07be0bbc0b68359069e014493682bb0dda509c69384af03d50aee33d82bb1a650bbe0b68359069e01441b6820f0cf6219c177926d284e2bc2177c36d02da0d64028820f0cf6219c1bf83c7053a0bbc61142f19b42056c63542ef82da0d64028836d041e19ec1a7817102e601b485480231912011c9fe420f8eee4c7a0b6c3c706da0f62028c36d078e0f641ac835500a21a340b8817300fe0dfc1b6816d1ace008c036806f041e0bbc13b915f19110bbe1ac835502e205cc03f87e30aa204ba107cc612ade35dc63c820f18c90bae1be8005060103c607882d9806603b2149c39f290d04e63be8138800f001c07dc08f0525001e021808f002e001c07d810b06720ac406081312b66034a098c3cb03ce04c46cc957d11b20b6406193750e5e079213ec27d05260f4a170d5f723110b5e22f804108110b567ae85031e8509b6136808a800f001c3f342d3800e163a162c00705dd0aee0038490854f001c54b42a3800e2faa149c0072b1d09fe003944e84fb001c52e4275800e293a139c007172909c60038bcc84bf001c4d7425b800e2eaa12cc00716a509360038a428457001c5594223800e2bba10ac00713e9084e0038a18840f001c4f141f5800e280a0f9c00715b507be00389bc83d7001c56741e9800e2dba0f0c007188d077e0038a7c83bb001c62641d1800e2e5a0e6c67d2115072eafb904e8393044c39084f683830ee42f441bd8ea21d4c07c41b9904619ea0dbc1c1074a41ac151926283630d9c94341af8d5a566a0d2c5a9097e14cc206850c833f0e7c1ac90b72cee4c54ad3837106e6067c0e094b12caa0c0481481130a5a1de20cfc0072b4e41ec0cf8c47000e543c0038aa7002d06868a98e04833f409483d96772b4e0d649b8819f013a001caec8a1718922e4c5e08a7b17d2312c1ca8d5d059e16cc12d87b8833f569c83d80cd220d064600384ac8317001c50b418380de49420c0d5a31681058e62d81bd00010516ad18bda81af1aa406b826b0c7e4d4a0a0c5b1285104ee7128f691ec244dc78b41218b2200cc9cc80ec811700cc076808b024104e600382ef0e523dda090d025023f03ec021410d800e518a081c8df028a040c45a843d1fa5040e224964681ff001c39482ef1f7503ee0038a1481ef001c58140f5800e2b0a073c0071841036e7ab80e51c4902e6003947a814f001c5f44033a4f200cc05c800d014e40941f38b1505822f0a053c00d014e409407f40a7801a2eb2050cf531e6a3d147108f251d9e3c1c2128cf680f716dc22e400d817200cc03d826d07424c249c8931b01e6028406d800d01ce03d4053921f14be073453a40a780f64c2401983a101724e4406d826d0142003498d80f301ce03d41f383c3204a0ae405340f5872a2af407a8ade81cf2fcc61a827315ed00365428af517e2003462a40dba71e01ea053cb5516824cd49b6888081434c6c1e3877526e605642eb407b817200cc05080a701b603dc03d800309fe039c448903d057a4cd452290c914e901ee07d8103150a2fc42db83cf00f5040e2519331054d03ee62a84a3150d03de1c480330b5a040c5f98e3917e203dc5ed90c903d503de99a888105860af481b888d157a2c842b381e90349036e053803301b6000c53440db98264c3c5e840a7806602e4050932d1c7203ec08f80db150e16ac053933501ee29d2053ca8707722204446876d0d6e029c15340db817200cc71c811f01b6043407b85ad057a2d0499a82c31102176454d40db9c72036c07b8c34823f4cb40198a8518aa04e4086c3cb0282069207bc54d021a164407b40fb806602e40508e3901f64cb4534816b18260f0c2d58283128630442c88bf9097e161499a8881206e22343fa876d0ed611bc35b86830e661cd40538b2f030205fc05d849508e206447818121023e06da053c16d0756408c05381ca81ef4d7407b85692b7902b638286c70e81028601980a10276058c00185f5072a02b20b1c13b0eaa1dec05080b917a2304c8d78891112e40f43e4933517f248b4a078a688277028405c813b02c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2012c3cf004a02842c685b7294a452a050c0c5004a0f3c08f95ad000100960618025040a03ea012c3cf0186000c06282cd0b6e16348a5807b0a9a066c2ea81510ee20094b0480b10e525824a2f80db06e60b940d240258b1a16dc2ea877122960f3c0cd81510a9a01ec0628423004a58240238aeb05c20a32012c2df084616342db85d5009e452c1e7819b029a05449eb854d192201ec06282cd02de080443d94ad038e0a5c266824908e61bbc0ea86f9004a5824023800106e6028419d81a30c1e19fc31a862d037d031621183cf0285030e21186d501de03c400e8755018622cc98885b9026649cc047919b01fd030e07380ef059a031421180c3292a49ec01d8206818703bc36d80030daa03c400e8755059a030c0628423079e020411d866f004609f4a488409040e23ec2ed8251052603fa13ec37905b61ba2103c48b0dde081a0a1d3d7116503c62c685b701de0f3cae1914a81df0b3406284230daa03bc07882b325e21f5c18286f481e300743aa960901860f3c078907d008e050c17e40ef8b6e163407785d481e3030c1e7801d2c121d540239509028603c417e40ef859a031421186d5060a1f5c15980ef003a58243aa877d01e241f4a8440ef88460b3406283050fae0acc377804f079e05bc2db858d2296066c8d4827d061e461c8df80ef09e10c3e15995092c110c160628423079e37ec978819706ee1bc42dc836b0d52066c1ec851926ba1df2181c75500390b361e7918d05990bf605f88f6859b0e2c1668487084622cc36a801d0eaa02fc3a2877d081a3fca166d31904090ace1a493bb1c7a10c47d142a788d60cdc046413186a204c2146c46704ff202c046422b902a023210ac0990e49039e78f8f21085e3c8a06bc77101ae45a2046c08d17ee039c1648c2281cf02345fb821513fe0e3461480e704fe29c41588b7f051a2ce499886ad184e16241158d83013a1f0c81b92a90ffa1a045da428d811a0af45fb427f811a2fdc13f82bd167109fe0468bf704fe0ac45bf427f81ce1ab413ec5db101e01ea10ac08b011b039c0468c23042a27fc1f38b7f0556409459c421581ce0234611827d167222fc10a8c27073616243bb822b013a0a342c686ad0dee12343798641061d09f610a8c2707361624073808d1846028c22d822b985229c40bd91331b05085604694d918450236073808d184e1dd469682c116710236614804f0eaa039c1158a7102de16dc1e480f1172227fc9fb8b390b1a4d740468881111a08545bf947d2982144c04d421581ce2e440b7804f18520c7caaa8bd8811b039c1158a710b6e03c44ff935d0b1a4fdc59c8b9102de013ca15868d04fa0c7c84e82150162023213ec0e7045629c42db935d0b1a2e441e4816f009e51f4289932d042908ae0678c2883e708ac0f786e503e509d62818f4884cf4b4cb3542158e8a00046888c28832b41340ca847309dd081e7d68fa7084a3eda094c3cb0251067e08a801f840e4094b3b801f042a023c0698251033e0804adb82670daa1de200fc215002e034c00f80c084e30e7cab892590c2e0d0210ad2730429099e00e80172ad2062a0cfc19f025d0856b3b8190840f0a9c103933f0181081eaca839f2602081c36a801d002e034c8bf95930f8614e469d4207a04a062a102d273032106ceaae90850bb9047608e800d840a003208ec1d10fda0edc08e871301162874a7a955c823b30cc08e82070cc104760e88c33058a30d400687ed023a0af45ed8b41265a102c15881b31709081e3b182c4801b074461982c50eee116c205800d269e1982006c00d140e16243bb82150f861eec1818206842b503c7f38bda840f1e349df809d168216344b04205858a1ddc0e88713040e081450e42078b22003499d8c42840b0b140e887132aba1ee481b845b0816360c62a41d1840e0694102840b03a20852102c207040a1fb2103c2c5178a099c103859100664e643304267858a12d4257814104b62ed2103c1a50816279405d82c517722f1474c91272bba046476484d51e9e151c3308bc708162ee46c180bb0a761f0c74c8ba90f7603348bd88af1629069616285b7178a06941e78d0b0cc2146c5da8197081a12bc79f41a5858a16dc5dc8bc516c2081c98c9273172202dc330811b08b6146c5e181a51769096e3bb80c6840f081c10ac08b13c9081e3f6820705662f0a103c2c50fda074420582bd162a0ac4356880f00f62d820e8c7ed0daa2f145dc87110e1a16141c7891f057a2c540e88ba9178e0b3438e85fb270650ac31a866283a31fb45e282c5265a102c0e882b116c107465e381b3ab660b0c1b041419786313c3898c308043008412d838d040d00861c483930429007601081e1003a05040c3c2c3025d03d6a6c80f529b2184413f4021803a078408b8021079e061c2ae8d0b0041061e9eb80be82835364021411f8e6202fc09985b9294a14a2010c27529b2001c3548599023e0744047839104e2085401081e904b60b3c0b483930e9a0c14992411fa9b203da08bc1e1003a536404586a9074e045c05b811f0e1657740478043028217e40d98057014e061c834873a8283457c9d982670229047e04794d92a260e1c021827d0ffa40dc0a080d2822f53642cc811710ba047a08bd4d9000e1aa41d583af0ede561c0c88e050de2021c1c185f70d8a039c08b82fc875f19cc33792391c0a) (ReplayFast.packedGroup 6 0xd3c0a7815b02aa013c0b9872902d22f6c07e87131db905a61c9816905de0a0c1aa834f077a0b3c0c3856126760f541eb825504961fe444c9554830f056c0a785b5061e14920b9c5b50b16065441884c103c613d20a3c15b029e0214005809705de16d41aa815526360d3c19c8ab513822af457a82cf028e556c988919915bd051e2da933d2ab62b7a099c00b010a025c17785b5005619ec1aa815526360d3c0a7815b06722f0c50d8bed189e0b3c0999311267a556c6184133a636286c578835517860bbc2da834f233214a43948141186242a407e8a9c812f00ac005814f02b648ac489813302c6025a099c00b02b6244c915802b0cf6053c09980850b1a00ac096809b0d66155a04bcc3f060a2b9a015c00b010a056c3bb85d6801702140ad87ad0056025c020808900d2002c042814f02b60554243816326ba15a41a08186812f05540ad8085001600ac94d808b012e17c4998856b287231ba04bc02b012e051c042814f02b605540b9834b03124e640c3418982aa056c0a3809702e60d2c0158085029e06240c3c48724561d140b1402b810a16340aa815b028e025c042800b018e1dc40c3831d249e05cc1a5802b02e31d141848171000105ce394817314e9061e0ad808500160c740638771012e051c0a7815508a60cec24381630e8a16341a58515117a09d204bc08502b61efa005c085029e025c0c3922f001652520c3c097068a051c042814f02b6055402781a71a663b347ae8229032a29dc0c38349066a0002114c1a714ea13542698f69190a3cca0b9cc2b09ad025e04284a1068a051c0458085029e056c0aa8487012e058c229831d000208a42af85b709ea48240b9834b27c226c453a906d14b505ce18481718586066204bc085012e4cb43a24097812e1d1203fc17302e201fa04bc3232406051c042814f02b6055418e831f00fe465c1a680cd012e0a721a6d46114490d16042814f02b619ec22c831d1a62121c0b1836d0fc909d62058f6104ea3ba2154c2a91e863d7414b8f3286830db42eb834b08121dc41b291de85530aa416b82fd1e590aa67a0829b1e610846042815b0f59051e042815b0f5a051a0c4c5610d624c446984147890e051c0c4814f02b648ac83880bb1d363a5c2818e8c840f3a6c74b82971d29051e0458085029e056c0aa83390682121c10880c70ee20c7418f807f068a0d340a38339143a4fd410387fd05523d3a1a6c14705862be20a3c14709310d16243834d0176062499593290e62228435b8163158e0d1485a82b907964234597434d95960ae459980ab0d5a289a108c08b0422286c1a680cf13f90d3604582110592286a108c2110672051c9fa43499eba141477343418942021219dc5b508a60c7429243379fb606ac80842638b6a0c7432b8262863f58147bf835a832b16d40ca933c85ab0b5408182b515410b560818ac48017053c04285b703360f3c005922e830f0b547734085810a0d3c0c3804286330db491f420591864fd409c87310ffe1304102431186a64452042c311025e007c0424311811e0d6a102c6b104090c3e98887ee811b110404643058cb60232181c44301190bf621f808c80f301e404642f7895e0232175c4bb01190b9621e808c85c310ec04642df888e023216ec43701190b6e21a808c85af10cc04642cd8862023215dc42f01190ace216808c854b10ac046429b8852023214bc42701190a4e212808c84fb1124046416f888a023202cc54300b104ce0b78132815f436405742638a8e0bda0dbc357036d08861a58220839316540e4405b80b60d32127c36f05d5086630d82d6840f16ac12742058b121f3a0fac009054907560a888fc838f48acb3a80e6837f152c18e9534832b162c2da8037098240fc32784f521b600240ca41ab887202320d2c5850b1207d20d1d2d30519067613193fe825b137c2439389013501662608523233204b402c41838f021df436a830282df0c6477b85092025058e0b18d38828709441cf83c7070904ce7788fe90a0a3fc2083c1710b1a15ec2db912681670b1479340758ca60c44b04804d25a2194c03a8629000a04cc04880230166517c08391bf0f1242ea083c4c90996060c25340b38266120403a80910166041c8b0413d8ca601d42da90ba8267194c1888e0482070b0c081411f95560ad45784103858e0abc5b840ff86660a1c32a40fb8e8a0dfc00040c597ae0232061c0c5018503d616e82bb062903c623280ef84320232073c10308da0232062c6e70d99030e36f8f50817f2cbc3ba8b5a815f42d48f4829a8143103404640858572045202acc350e262f1a012cb5d0e6e2c82001c6d5013a015434680250b6e00740018cdf0315009602a8485017e452c05f80af014201542418025011a1b541e7819d27be577c04240bf815e0284012808d0daa0f3c2a894a5010902be02a847d090a0094046816f0b7202bc3348415017d02be35280c30355028622d820480ab342c3a280550b6e028202ac055004a02340ce925129f642ea042c01d0eaa031202ac0551a1601ec0c840559a160214012808d079e002420180af007602c49ef826b00aa054c2a7851b01ea039c39482c5040a001c79340e7aa86031600382fc817f009404680bf07c604f205fc03b02790216012808d0ce602fc042813c818706f4ae840bf804a02343398745010e0a9c2a880a1817e)) (q (ReplayFast.packedGroup 6 0x38340498e19009e387c8678e1300ba18cc042854301d23894302804305622182074c5ef0831021616280848127054c70681591c161b541a8801d0eaa023c0498e1f01730aec70d409381d2080411982391c263844436800111ba389405c82c480bf1b5400c8053011e001ca758351003a1d540ac81530402037c072805f012608cc11c96091dc63b2479f8f111e0603a4152886d1e5e000402388dd2c563d5c05cc4cf0685024e0b481730906060c37b40719d2e0b7474e405f81ca014c0278e052c123d4497883030fee1bc2027c6d50032014c047800729d60d4400e87551c0a0bcc2a181388033013c097854700be013c097854701160064029807b2c123814575915f074a05c411080cc80bf0d2c0b8404f825e022c2a3854d0032014c297804f00be01e4712405f956a013c2438adf0dca2702027c0b9009e2b1c16487e126622bc2027c0b905860b1c15c802f965e4cc46054019825e151c243854d00a601ec00c81e32bca05c401782d106964d9402f95f7083e013a02fc2d106964d943a783a904f601c49728a58805f4f8439491890ee236443af86f68033153400c8729266205d412895b680331534029801902ea4cc4afb9189005e0d2c1d282d104ce46240a2402fabee07e41ae8ca68033151c2a6802f2bee00640a9814d049e094c0b8402f805e05c200cc54702e2094c00c87510e81014e0ab815102b6014c02f854d0a8e03dc1278093022e464cafb9189024e0e940a2865f06ea04a20a2c58d02ea1ab493785c70da504a614a8170824f57940b891d90031045e18381c328865a1c08b8367074a0fda08bd35502e103de02f854d00a601ec0498729017203dc8388ea281ef03747ab40b986fa0b0c3f640b39e723d2414d8f688127017c029809302ea4cc4af2409380be022c2a3805300f6024ca1c80a1a0e2441a049c3ad0cbe0f2c0b8405f825e014e0498053000e0282029c543000e014c04780b280a7001c27f820102b605440ab87551dbe3b0c06b80e9061a014c05c873f0a2e1cf478f810b00be07640938f250f621ed487087df23563c3c1168efd006a25d205cc08100fa063419980f7017208b41d686ab07b609da06bc07b00860b2408b40b382b61ca405940a182b6054476f848701ae0cd40508f1e81af0004284922b0126056c0038f1e81270544094854701161534040807d02b6055c03d826d01ae024a027c2f7009d024e8838093090e1ab43e984a50e52092cabe876f04c21d14000870903320adc0a286a70d1505160f281c50289092e35681e91efe1e6c88e85e30bca1b4c3534093813a02d404980251b3a57ecb1a818f04960f0cb25858729ea05ea136c129024a151c0ad81512afa036a130c25704a202d2094c26100f605442a380cd01b604a48cb818c84c301ec0a8815b00fa15342a380cd0192451c12b8261015b04a40c680ad236109860129331050a1ca40988211823a102a098d12b1ead01ee03d8131265a084410a854702a22e440f4424b84960af41588afe84972c9c1558b6a84530d5c0054211842a0844098932d0b6e01ec2a394a5079207a210ac7bf02610846098803d231e0844996807b03d108462a3909683d31d1432a80010562066201ec07b007a04963f8812516e506be2c584c1267a08542bd4175864a0b5201ec07b035e00f40ba41af82622e4408d88a924e6026c1e4888b265a01ec83d839f07b20ce40d7811f058e2e620d7c2af056a2f0c55d888f15e5065e32a8001055e069a05cc0b903c20ad40f4413180f604c400f83a082630e6403dc13100f603f60f082c1059203f203dc3cf27ae065c03d907b265a04c406dc74500020664164837e80f701ec0cb8081079e4f5c99685b704da04c436b821120f24e1c1ac939106d61d1419e8001056e146c0d7854d0e52036c0a081d105822d043898188835f1d1400086d702ce06bc1bf811123420b0413786d9168206240d98b1484230f3c9eb932d0049065e1e793d7265a065c0b841e3921e17aa0d7c2a900961e120cbc5b70a360f3c9eb85b70262065c33d819520fa002ca5282a6832b243c54d82c115e104c61e78131265a4f5c0ca81af04b6463c3bb90790eba244c005922d0e52026c00081a700f2003471241af832a04c41e793d7265a05c20d3c6e11579065609883cf27ae01ec996869d035e00920a2c189123a17f40a2418990423152012c4870e8a00040cc82bd0049061e130828e82ab1024154413182aa04c4097417382e63ccc1528f4282e70b741818f2c82d339bc16e8e7482ab342c0c84147858e28a2097c12f05860ae407ec19f008503b62da8830812f16d4871400980121022015cf5b1e7a0b84149802b1ed900ce2c88032810b1ca4712403380664cec076404f81423cfa015d6751e99002e0a7808500160d3c5c883550056096c108804f178630fc5408af117da0dfc18d404f810a00ac063821100160d54042814f17220d3c26f82c70672428455a8a310d962af2015c00b010a00ac33d80970266051c18282ef06aa05540ad814f02e61ca498d818702d2013c50f8055186a03f476e41878e5207447b4404f82b6053c177828306aa05540b9872926362e441a78169072a013c4d88a0713d645ac0b583c3266a0b3c80b818711020f541eb955104a905a60b48a1c82e7162c81f84c10a2a00da0b4cc3301fa3b32027c2ef06aa) (q (ReplayFast.packedGroup 6 0x41f48c7801d270e41e41e8801900f605840b3811b00fa020400b85ef2766561c000802105824e641bf4021939a02fc58a8b5d148a16bc0e74017a07e592445e4015800e0f1c00f83d906d641f48c7801d270e41e400c8729002e00542e4816700fa0204010802d05d63d5c0188e6d1ce639a426a90dc8063457c98e88d52342421c0aa402d8e5205045e18f271da239e4171915f26663c22010d18f00420b040518a1a804341f41f083d1139a02fc0c08b14802b0f1c83c83d920fa01ec0be801501020bfa00ac019000e0f1c83e83d9070e0dac079907902fa00749c38729004201ec205918f02820b044e68031002a046407581ad005900c60bb87b921a62d72016c3c701aa449c1bb931d040e421c204402180f639e406a80df1d46389404091270231005e00383c7270e41e4394801f07b20dac83e918f003a00640128017004205f473c80df1c4a1284b3d40219e4e0914784821702c2059ca9188fb1da2067473c401f803a001c1e3938720f20a0400c83590016007c1cf825109da09c401285b504aa0084394803102be00b41ae837d02763b42018c39f04a20f1c12a835902960054293952126f6173402881428043007c00383c7270e0d642768042803f0d640058007078e4e1c83c80190042057c00f8031006e14842f7958725be01142da8058808b001c9c390790bde561c0008359013600940d3825b062100de2c5903f117a00942b487770ba5007e01083590016001c1e3938720f21ca400f801900f638943ee80df294e451c73c402186b2002c00e8007078e4e1c83c814b008a00843948e250fba037cabb8e788043052c1ac800b000e0f1c9c39079003204140888021004a16d401b867d0b9a45746a081af0fb901161ac8007078e4e1c00c801f0042010e8bc802581361d1402f800080430f1c9c38777041e4c4c1b5809b0e8a02bc0b1401f86b2001c9c3907900f60df420582c7023a050200ec121000d005e1be82c70281001e07e812f000e007c08a8007004203041e3835925ce062c36a8017003a0094a0087b9206e0a8ca2440178042009400380c1025e4e9400b402580f6034a010c2ab033e001e02183910216022c00c807b0daa009400e8755000e023c01081910086062c06980170b6609a41024025808a001c03d808f003204ac097904906a2079ca5480250d52013c1b5825724165444190851f2af1013e6ce91472b5d0116021808f025e011406b87550271011616481e1057a023c00c9049052204e408a802584a2218c1d686ab046d006600c80238aa2152416c818b003215440478057003215442a785490046121c1d0852f00860b240f0812f00ee50ec17480d6804700642a8801f0732009400c8551003e008c08a4025803215442a4801f013e026c1698359026d008e15c80190a920b6403d8551011e153c00f809f0a5e008ca1d88a504460d840f940238daa014c00e40198032008c00f809f004a150c011808f0032007c03d8045069e4e3c45282c500ba045415582b901825224027405d84b20aac15c8273026e077c0ee93a50445013e0f7825f274a084a022c0250a86008c00c8045009d014e0d2874b011e062c08a807700ae034c05381b305460b3c0c3404f811e1b5400e8755058a007c03d80d3002e0e641e3914125ce0e1c1b581a52b961d5a022c02300320d64097402580460064012834f03210096012801905b2008c00f807b0322499c1e28369065e0cc40a880b9025d00960118191004600642a982d9011e007c93383a32cfe00941b68365247e01140ab8151239e19443a084c3299207c481a84070111009600c926706d60da41f0802503ce46c434a81511025009600c80230e62007c03d824d002e54640604023803215342a38025231e0f843ba8023009e0db43a290af21164d7c344805d06d259fc0a8911d236202cc43b80c30281013e0118019004a151c16c807b0002013c9af83c52cee014c1b4832f046a02e60f38092809f008c00c802507c21dd48c785470a9a0dfc15a865520fa4e44896804f02ae05f4b04404f809e44b4042c655056a0dfa027c72906fe0b041758f571e423b241738b1480470064012918f0a8e008c8ee804f0002014c02fc1a7058e0dfa029c2d924ce0f141b4839f065e0cc48a681510089013e00c8025231e151c3a29267073e0652022d6091c0a542414640258a8e00642a6815b06aa0d641a7802300f6244c0008197034e0f1c1638079270e1ca471282110281008e26f809b07c24e1c1ac83c70d350066011805f009e151c2a6801900a6011403d96091c0a20d46788e050116582403d802504a257748a3962b050a01b400a86ad0056057437682390e590116011805f009e151c2a6801900a6011445981e880e33d441818f2e808b09fc9698243008a037c06c816900e2120c48440459c3e02e470c4023809e151c2a6801900a60d4402e804f00a6006402f808500f620d433783510a8e153405681e7052204d411f92d3008a075c0118863013302640489098810b19ac1a88547011601ec0428093015a19740f3814d23b208fc0e189031b39024eb0495071c090216337866b037a504c12981b703da068202fc01900a6049402f835103ce4fbc0dc86430c824ea202fc04f0a8e036a02ec247049245340d1404f82160064047820100a61b5400394eb06a2054c00e875500be) (ReplayFast.packedGroup 6 0x1b439694a72596003a056c0950159039614f810904c2191c13b822f0cf10376075809501de0b64a8480ad9c12039406e82b31c0d025607582d9012a004c20d409581d6483cb3a926e809f0e6c05d85850e9605ac1e18d8326521f0c36086bf0f7640f46c387570e1a00b201cc04f0071000e0318002810302e4059836d223a1d1406d815102b60b6401186ef0632190c05680cd0916020403e810f0fa602520a3c4c30dfa477a0a1c143059a09f47a14037864e00da00ec01d1f6905167708ee705763b8a036c06d019103b607681451f5209f47d5414585ba0b347d74045abba451c06493510089050e70f82bb1c3103b67208e3f0576390a027c04f05ca0a4c70c4009816602e4076841b0bc6002209fc16f05be398a09ec6ef0215023e046848b09121bbc2b5808e809758ac10c804b02cd04ee06680f5017a3a2c7558ea910be3b0209cc1110235007609f801c806b00d410f4089808201a42298088812b02d404a811a80b71a8c02d8e2c81ab337ca1580d50f65017602e833702de0b847eb4137848e01d412440df826e3a1c06f8e5c826f03940718e0281d70234075407b80f63cc47a082931e9d026607a8099026e3fe416b8fe2826f05bc15d8fea8133403c7f782b32001001e04c8006826b17c4003412f9fce001a022c045000d00be01780068253096c0034097812e001a093c13d000d04960df8006824336440034107820e001a08fc263000d046e9258006822f0bd40034115863a001a088c2fb000d031e063800681a30344003410f83aa001a085ca27000d041635a800681fb40fc00340f7a632001a076d433000d03ae9cc800681d3459400340dba65a001a06cd22f000d035e8c7800681a7452c00340c1a132001a05fc5b5000d02e62a680068167151c00340a78a8a001a051c771000d02862db8006813f1dd400340938bae001a048c5d1000d023e2e78006811b16340034085a6ba001a03dc07b1e7e0a5c797407b856606ac7964077800e1634320816c80e3315439b8bf080df01a4928406b88d208aa032c607000d01861e2902e809308fc12380492741017e55a8af51382568c56f405da0063f3c17e8ffa80b70b7c0d58e2b040638ca02cc3510015004633d80112115015eaed80110481014e8e08011247101162c69200807b19ec33a801180a6186c3388011219e08d401cc0571e5d004630e80531e06004430d86170c3219bc33885e3040200f47d88fcb20123e6401c92c70f9a1b4402c841d06163ae4843804480b300440298617007a3ec430c90090c3a3c0c100861b1f9600e496387cd0da23e643378fe100c24bdc8ce8058808b016c72d8fb310fa023480591711ff100f630e80531e06004430d86170c3219bc33885e30c0208fc20e9087008a0a04145803d019901161008265008a1f4443287cd0da2017497b8fe30db2471a02ecf911f260a5c00c8f94808b01140dd96851f4901661409157200d011601c8c73030a4b1c13290088023006430e8053047a186c0228f030466185c30c86710bce1804100805f00b2004472c8e5512ea13441fe401180be01740468f951fee25d43e686d10f4a3fe49788eb500224914186863d21023ff202fc05d1f9639247c889750f9a1b443d28fcd25e20364756405d80ba3f1c72482db1f7d017602e808d054a3f7202ece4f052e395202cce5d011a3fea02bce1b054a3cfa029c67105ed013e70b82cd1e5900de01b804f1c2e0b8470f404f84fa013a028cec91d9a09f4705404f9e660b9403840459e0659bc01c8e4880871d14000899b034e2b9a01bc0711c3500ce01980371e660a4c7a1403785c20aec79640339e7e3cbc14d8f508063180c1b1402da0aa50aca00860a80530d9c8e84025821e2b1c15c8b2e803f076c1c085050a023bba00ec2e31db5005e0b880170942001a001c0910196000c0644017803a005c03d80a0803b582400bc01700f6577400b8019003a003c00b807b003200748a3806f019a0034045915f04a20a9c035867b06b61ab4118401d8076525200bc09d000e0034045801900f6381401d94390112007400b9331003e0b0c010c0bb14d1007e05d8a29134228d4519833f0381007600e82f71d690076034801d00ca0bdc7478eaf052e140c756848701da086200ec01d003e3adc1598eb2803f05bc16b8eae803b3ad475882bb1d7d005e00e82c90586005a00ec0bb028e299a00bc0bb145d005683c839d06e25954180811303950036003801900f60054006869d06b2005c00080850b6a007c00e90cb049209042f186530102021c0d48154803b01ec00a80cd000e0054006869d00f63814116801c803f001c00a800d0d3a01ec00c80170002021434e87912a16007606686cf017a0a1c75083151731005e34e80170596073200bc3590e8a1e44860867d048e00a404380170812481c154400d802a0074003801f002a01ec8c7877706aa002c01980cd01264cc40069313032e026a006c729001a1f7200fc015000e01ec9ca801f231e1ddc12d8355001600cc066809326621d1433e9313247e45741ae837d0fb9007e00a801d84ba047a00bd1790e89005600383c7270e007c8c780150b16005c9cc8024802f005400383c7003e41f48c7801d270e01ec00b80f322f2026c3a2818900020adc1bf8cfd05821b645908b5d0ece291200bc007002a162c1e3801f07c2)))) (q (q (ReplayFast.packedGroup 6 0xec046856b02fe000c36783d10292007c321813a803f008400580eb00361d141958149003a005405080cd220e00ec046856b02fe000c36783d10e82015c015813a8037008400580a1003a0334883803b01d60b6405a801b002a02342b5817f00061b3c1e8801f02921e1c0308127004e07ec014c087046a0312013c0030c8e04ea00fc02100160f84050801d019a441c01d80eb05b202d400d8013002a137c04f816102c6046442890bb0bde041200ec02100160f8407584df013e000c1e3907d07b20dac057801f02161e2c0f5874102c6008400583e1013e41f40019543003e042c861856b01820f1c1ec836b0c42423c9cb91cd0f1603ac0f587410ad215b4883810722c2007405081490f0e477c9d480271f1605040984027818606d200fc01d01d60f1c010800b07b20dac057907d2a860f84050856b011a137c16c8003007623ec08480b502fe00a492b91970036058c3c381e7096a06d200ec0eb078e008400583d906d602bc83e954307c202842b5808d09be027c16c8003004e00ec47d8109016a05fc0149257232e193484390890036007c0b6872702921e1c8e6801d03ce212c55a402781d60f1c010800b07b20dac057907d2a860f84050856d0ad615a426f809f00060304085910722c2188484790c30f1607ac0838f03272e1d048e6801f109605243c3801d27522ad2010c021006e00bc01380eb0072189c3e28042807303ac01390b5054d00861aa8020806f009c075834f02ca0a9c21090b500c100be01380e68057179caa3402781d6000c013802b001a0f141a788ed02ce0b6434480610c8e00f403281f5023100ae07587450c8603ac001834f24ce059c0b2839f065600ac1b6867680571a2402440278c8a03ac015802702c900ae01b845106b204440498645199e046a005c3590015009607a8ea08043550c00ac021002a000c36780f7017a3a82010c00301e9002608981250011005644580cc8013008408980b9005600941148009000603ac915801501d244b43678098805702e408a81c8804b044c05c816706aa000c0744015802a000c1ab867a802b008408980b90006414c004823b060e1c8400a80e8804302e40898115217d000e0128051000604a404580230daa29a460989f9078600ac608839b0b1200840bc817b01e60274ab1804f17f10086001812900a229a402587b9206e0084a16402b800604a4025808b13f2014453480230daa04d40178021072e50b43e187bb124245ec5fc4025800600e402880030252012c04580230586009451880870ce600ac03680e7026e0ce402e40258006008c0238339004a021c339805500550096023833900b20092023c059008e01b402f834b004b0094029405f8586000c094804700da0164045805e80db000c01180870ce600ac1a88055826e039a023c04b00b2000c094808b0046005c04386730056039c09b835700aa01c40018673010e00ac01180e7026e0d5c394804b023a037c24180470de1015602c80030252012c00b8673010e00ac01180e7026e0d5c1db85ad011601b41c780550c2615dc09189ee80b3000c086805880e30d7c1c683892b9e2782036c07117ea17b45e4405d90de2a1c2d581fd05e1016600182c30046014c18b8af480a7000c094808b0149009602880030252022c1618a3115ee0b0c57a8017004a0b0c15880d50d1a017c45d8aaa80a3000c01182148097000c09480eb090d011e35b83468073028c063402b8006008c043882a801f0b7c09f816f0a0a383a001c00f0032000c36a8093005600e409e82a6807304cc11e80c4805703ac91580eb00061c54070400f81ae003c015803901d659d49158136807300640628039005703ac00c81c70095003e17b80eb0032024c08a80a3001e00ac0238161217e523401f8f030096596c91395f700ba0c1c00e81d08097006403d4047a71a01a403d402b81de039c0b280732261003e0758019090e002401c800f0056059201cc0190222024c001804b0dde43a2015d303054d003e0448149003e20dc062400982ce0104a464003801e02e40049641012a00e4007815b0172002410c803b246e0544075802b0102011c1998002808f05440ad80eb00a6020414f80fe806f03acb3a4009808e003c0758009006d011e00780b901d600cc023904d08124b4c1b6800100a23d2479f8f431e02050c0ad815102ae3c7c0a28ec7006b0c4c01a4051801e00cc04680eb0172011c204836d00024134241812d0a1205140a98151029a03b40a180511ea23d5c1768e1a801f0254062800f00760164b15809500f50166068800f007648dc07582d9013a549c03687310e8a0db432180ad025e04ac02c86790e8203cc089814900fa55f438288d10fa60cb40908575076202142cf818f0ed622443dd81772c6901b6068800f0076025407582d90126044437784df00a6549c20282f701ba0ab2007c09501d603bc153808d0906011c30d962b01a204b403680b7001e007c67882ac801f1d1432180ad025619e408983512092003c0b287d30656012205bc095054e024c029806d01d603bc0468483025a011cb1580d10c360b6405b80dd0e8a190c056812b0cf2044c1a89049277205943e981ff0091037605b801f017a09846e2821d01ca0f2c86340ad828e172a036c09501de120c02382a72c560344049805301ba02ac05680cd228e) (ReplayFast.packedGroup 5 0xf2c008802104a21a8405487d305421e6c1fd40158026006c00c800b000602341008103003a117c069800700ee0a7a003c0072075004e009800f003e006c00c80f10c36002c00182010dba50440818021002a1cb200fc01b04020076001867a8037006400782a700360064046800101a6549c52592568037003c00d80011096007400f821701c639fa00fc0e31d090076112821b01c639f200dc019054d003e00d801f0016251413c800f0046009c0058945089e1acc00e4027803e006408b4023803e003c011845108aa023a011c01f001e008c20080290ca6009a014c08d01f211cc15f40278402008c044801b1335008e007801f0036122cb19899b0182115c088401f803e00860058944803f003c00f80210c8a1a8422a81388043006c010800101d642d44ca4021803e006c00780e7014e008200fc2010112006c0078451011a02c4055844f080211ec00f8021a16a266a00fc0bf2a82105c0de88088037080400d800f003e022403a835c803b002c074401b8402003c00f801b003a008400080e68043194c22b835c803b080400e808d01f2188c135801901210076046801c803f023432284510c3a03e400ec4730b8e327c060401b8036002c007808d003a01a4229800301d6034c85a806f02060a7c00380c8803b006c073807529a5006e0078457014e42d4a69400fa19e003c100801b2c220d7200dc101001f080432286790c3a003c93e90cf0032016a007c201236e080404490cf0062007c3468479090618841bd8021009a1f140e992d31f1a1a8405c80970c9e38dc00d93030136003c00e4021a19e0804044820901c60a6200fc2010112433c03c8289003e006449a801b1c5d007e86782010112534c046804d25a60be40c980b901fa38dc9939303001e04b200ecf97041a0a2200dce3702de089c1444001829e0002008c1490003000c00d8001010e004451887bd15e1004600d82c3001b002c0018c0b041629a2000c00101d648aa000c001023e00740018011001900760058001023e058c24340018006008c059922b000200cc008800b0166121c01182f70a0d000605980232456002c243815b02ae02e400d8219223a464c02092d3028a007403e80010651007691582190016121c969804524ae000600e836d000100762848ec71e3e3d0c01a8f48803702846a1800b00061bac00180a101b2018c0cd8d430016004c06580ab03620056359877a80270064049400b8032002a006d22b0189002e046809100160e7c933800c8017008400580a1003a033488380eb05b2004c00d8745217a0f149338369002a473c01481f6802b0084005801d002a006c05080cd220e)) (q (ReplayFast.packedGroup 3 0x32000c0cf0006302c0038003017e03ec1e5856f057a2d5412883ad2b661a640004007817e121c98783c30e9a05ac16c80030176512415e932926561f0c35f86c10e661eec81e8007071e361c161802d17da2734ad989be800f000c62740058d2e1b3c066802480032bc4007808d0402000c00c80130002034c002846301e2187403f800711b60024441829e8013002c0018102800b002c00181030026001410087c5250a094c0058201002d0006009820100021f1400492d28003003c00980190006080433d806b007e0004008948c8027000c100801b0cf6004c00d80150db6036c100806724f6001c041864703f6) (q (ReplayFast.packedGroup 1 0x6005800105920012000c001000602845404005814229a4000c0050002000c05080bd01ea4ca2002c0010142000c00240018002000c62880a10592) (ReplayFast.packedGroup 0 0x80190109)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32715 : (runProg 6 (evenMask 217) (s32715,get4 s32715 0) p32715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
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
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7804 u104 104),(R u1 Z3 1)⟩,⟨Z989,Z5155,Z989,Z989⟩,⟨(R u102 Z1750 102),(R (R Z5740 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2522,Z6725,Z2522,Z2522⟩⟩,⟨⟨(R u76 Z181 76),Z3873,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1148,(R (R Z5307 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u102 Z1968 102),Z6016,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2688 49),Z6956,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z486 76),Z4384,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2197,Z6272,Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4692 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5550 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7500 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z5192 u127 127),Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R (R Z5780 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z258 8),Z4164,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1198 u88 88),Z5329,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1996 39),Z6108,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u102 Z2770 102),(R (R Z7078 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z530,(R (R Z4458 u60 60) u124 124),Z530,Z530⟩,⟨Z1391,(R (R Z5451 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨Z2991,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z830,Z5057,Z830,Z830⟩,⟨(R u93 Z1529 93),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6542,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R Z7622 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z5215,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,(R Z5859 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6831 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4238,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5363,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2804 39),Z7159,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z555,Z4538,Z555,Z555⟩,⟨Z1424,(R (R Z5491 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2270,(R (R Z6338 u16 16) u80 80),Z2270,Z2270⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7454 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z920,(R (R Z5085 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1568 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),Z6588,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,Z7734,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1099 24),Z5256,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,Z5974,Z1864,Z1864⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z366 8),Z4325,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1310,Z5401,Z1310,Z1310⟩,⟨Z2162,Z6208,Z2162,Z2162⟩,⟨Z2852,(R (R Z7298 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4584,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6388,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R (R Z7471 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z959,Z5115,Z959,Z959⟩,⟨(R (R Z1657 u80 80) u88 88),Z5694,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6640,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z7771 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7809 u104 104),(R u65 Z19 65)⟩,⟨Z993,Z5176,Z993,Z993⟩,⟨Z1762,(R Z5746 u127 127),Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6741,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),(R Z5312 u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6042 u16 16) u80 80),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4406,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1358,(R Z5430 u127 127),Z1358,Z1358⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z2942,(R (R Z7408 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z724,(R (R Z4710 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,Z5197,Z1009,Z1009⟩,⟨Z1821,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4180 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1203 24),Z5336,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2002 39),Z6116,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u102 Z2774 102),Z7091,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u76 Z539 76),Z4475,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1396,Z5458,Z1396,Z1396⟩,⟨Z2239,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨(R Z2995 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5063,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6552,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3412,(R Z7697 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z5224,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,(R (R Z5866 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6840 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4247,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5371,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 Z2122 109),Z6162,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4544 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1441,Z5495,Z1441,Z1441⟩,⟨(R u76 Z2277 76),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3051 u127 127),(R (R Z7458 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z924,Z5095,Z924,Z924⟩,⟨(R u93 Z1582 93),(R Z5652 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6600 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3465,(R Z7742 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5265 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1868,Z5988,Z1868,Z1868⟩,⟨Z2660,(R (R Z6902 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z4332,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R Z5407 u127 127),Z1327,Z1327⟩,⟨Z2176,Z6228,Z2176,Z2176⟩,⟨Z2867,(R (R Z7304 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4651,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),(R (R Z7476 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z968,Z5131,Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5699 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6656,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,Z7776,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7820,(R u65 Z23 65)⟩,⟨Z997,(R (R Z5180 u60 60) u124 124),Z997,Z997⟩,⟨(R u39 Z1783 39),(R (R Z5750 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2530 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5317,Z1190,Z1190⟩,⟨(R (R u102 Z1976 102) u104 104),Z6068,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2745,(R (R Z7068 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4411 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨Z2215,(R (R Z6298 u16 16) u80 80),Z2215,Z2215⟩,⟨Z2963,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2963,Z2963⟩⟩,⟨⟨Z750,(R (R Z4722 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1505 29),Z5577,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6520,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,(R Z7589 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5205 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1825,(R (R Z5847 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4195,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5346,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u39 Z2038 39),Z6130,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u102 Z2779 102),Z7138,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4503 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1409,Z5462,Z1409,Z1409⟩,⟨Z2243,(R (R Z6324 u16 16) u80 80),Z2243,Z2243⟩,⟨Z2999,(R (R Z7446 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5607 u127 127),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6570 u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3424,(R Z7707 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5231,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4298,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z5378,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R (R Z6176 u16 16) u80 80),Z2150,Z2150⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4566,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1447 76),(R (R Z5500 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2286 76),Z6352,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,(R Z5101 u127 127),Z931,Z931⟩,⟨Z1606,(R (R Z5660 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6614 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,(R (R Z7747 u64 64) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5274 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5996,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2670,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z455,(R (R Z4357 u60 60) u124 124),Z455,Z455⟩,⟨Z1341,(R (R Z5412 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2182,Z6244,Z2182,Z2182⟩,⟨(R (R Z2889 u88 88) u104 104),Z7364,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4664 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6418 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,(R (R Z7481 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z979,Z5141,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5705 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,Z7785,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),(R Z5186 u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1812 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z5323,Z1194,Z1194⟩,⟨(R u39 Z1984 39),Z6076,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2762,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z510,(R Z4420 u127 127),Z510,Z510⟩,⟨Z1382,(R Z5442 u127 127),Z1382,Z1382⟩,⟨Z2224,(R (R Z6309 u16 16) u80 80),Z2224,Z2224⟩,⟨Z2979,(R (R Z7421 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4727 u60 60) u124 124) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6534,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3337,(R Z7607 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,Z5209,Z1030,Z1030⟩,⟨Z1829,Z5853,Z1829,Z1829⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4215,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5357,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2048 8),(R Z6138 u104 104),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u39 Z2795 39),(R Z7147 u104 104),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u76 Z548 76),Z4515,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1413,(R (R Z5470 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2263 u60 60),(R (R Z6332 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3019,(R (R Z7450 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z901,Z5077,Z901,Z901⟩,⟨(R u29 Z1557 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R Z7722 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5237,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨Z2644,(R Z6858 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4310 u127 127),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1293 93),Z5397,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z6196,Z2157,Z2157⟩,⟨(R u24 Z2844 24),(R Z7240 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4578 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1456 76),(R Z5505 u127 127),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,Z5109,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5669 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6628 u64 64) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,(R Z7753 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3857,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1144 u88 88),(R Z5302 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1956 102),Z6006,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2678 u124 124),(R (R Z6943 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z476,Z4363,Z476,Z476⟩,⟨Z1348,(R Z5417 u127 127),Z1348,Z1348⟩,⟨Z2186,Z6260,Z2186,Z2186⟩,⟨Z2893,Z7386,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4683 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5544,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z984,(R (R Z5145 u60 60) u124 124),Z984,Z984⟩,⟨(R Z1735 u38 38),(R (R Z5735 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R Z7799 u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7805 u104 104),(R u1 Z6 1)⟩,⟨(R u24 Z990 24),Z5173,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u102 Z1751 102),(R Z5742 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2523 49),Z6728,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3874,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1152 24),Z5308,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u102 Z1969 102),Z6020,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2693 49),Z6965,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z488 76),Z4395,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨Z2198,Z6276,Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4698 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z5568,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6444,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3316 u124 124),Z7516,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),Z5193,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,(R (R Z5783 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4167,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1199 u88 88),Z5330,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1998 39),(R (R Z6110 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2771,(R (R Z7079 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z531,(R (R Z4459 u60 60) u124 124),Z531,Z531⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨Z2236,(R (R Z6316 u16 16) u80 80),Z2236,Z2236⟩,⟨Z2992,(R (R Z7438 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5586 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6544,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3357,Z7688,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z5217,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R (R Z5860 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z4239,Z340,Z340⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5368,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 Z2115 109),Z6152,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2807 39),(R (R Z7191 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z556,(R (R Z4541 u60 60) u124 124),Z556,Z556⟩,⟨(R (R Z1437 u12 12) u60 60),Z5492,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u76 Z2272 76),(R (R Z6340 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z921,Z5088,Z921,Z921⟩,⟨(R u29 Z1569 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6592,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,Z7735,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),Z5261,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1865 u104 104),Z5976,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2652 u60 60),Z6872,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4326,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1321,Z5403,Z1321,Z1321⟩,⟨Z2165,Z6212,Z2165,Z2165⟩,⟨(R u24 Z2853 24),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4586 u127 127),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1476 29),Z5522,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,(R (R Z7472 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z960,Z5122,Z960,Z960⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5695 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6644,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R Z7772 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7813 u104 104),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),(R Z5177 u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,(R (R Z5747 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1167,Z5313,Z1167,Z1167⟩,⟨(R (R u102 Z1973 102) u104 104),Z6048,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2731,Z7049,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z497 76),Z4408,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1359,Z5431,Z1359,Z1359⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,⟨Z2946,(R (R Z7409 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4711 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5573,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z6504 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z7553,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,Z5198,Z1017,Z1017⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨Z2575,Z6796,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z283 102),Z4183,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5337 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u39 Z2035 39),Z6118,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2775,Z7124,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z541 76),Z4476,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨Z2240,(R (R Z6321 u16 16) u80 80),Z2240,Z2240⟩,⟨(R Z2996 u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5066,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6556,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z5225,Z1042,Z1042⟩,⟨Z1838,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4248,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1223 24),(R Z5372 u127 127),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2128 109),Z6164,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2835 u127 127),(R (R Z7195 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4547,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1442 76),(R (R Z5496 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2279,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2279,Z2279⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7459 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,Z5096,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5656,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2467,(R Z6604 u104 104),Z2467,Z2467⟩,⟨Z3467,(R Z7743 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z5990,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2661,(R (R Z6932 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z434 65),Z4343,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨Z2177,(R (R Z6234 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2868,(R (R Z7305 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4659,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),(R (R Z7477 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z969,(R (R Z5135 u60 60) u124 124),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5701 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7778,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7821,(R u65 Z24 65)⟩,⟨Z998,(R Z5182 u127 127),Z998,Z998⟩,⟨Z1789,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5320,Z1191,Z1191⟩,⟨(R u39 Z1978 39),(R Z6070 u104 104),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2749,(R (R Z7069 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4412 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1370,Z5439,Z1370,Z1370⟩,⟨Z2219,(R (R Z6300 u16 16) u80 80),Z2219,Z2219⟩,⟨Z2965,(R (R Z7417 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z767,(R (R Z4723 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6524,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3331,(R Z7597 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,Z5206,Z1024,Z1024⟩,⟨Z1826,(R (R Z5850 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4203,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1210 24),Z5347,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6132,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u102 Z2780 102),Z7139,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4504 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1410,(R Z5463 u127 127),Z1410,Z1410⟩,⟨Z2244,(R (R Z6326 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3011,(R (R Z7447 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5611,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R Z6572 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,(R Z7708 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5871 u127 127),Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4302 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1286 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4568,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1450,Z5501,Z1450,Z1450⟩,⟨(R Z2289 u124 124),Z6360,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,Z5103,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5661,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R Z6616 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3493,Z7748,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5275,Z1140,Z1140⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5998 u104 104),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2673,(R (R Z6939 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z459,(R (R Z4358 u60 60) u124 124),Z459,Z459⟩,⟨Z1342,(R Z5414 u127 127),Z1342,Z1342⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7370 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4667,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6420 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,(R (R Z7484 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z980,Z5142,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z7796 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R (R Z5187 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1813 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,(R (R Z3963 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1987 39),Z6088,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u102 Z2763 102),(R (R Z7075 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z512,Z4427,Z512,Z512⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2225,(R (R Z6310 u16 16) u80 80),Z2225,Z2225⟩,⟨Z2982,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),Z5582,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6536,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3339,(R Z7608 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5210,Z1031,Z1031⟩,⟨Z1830,(R (R Z5854 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z6817 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4216,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u24 Z1214 24),Z5359,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u8 Z2049 8),(R Z6140 u104 104),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2796,(R Z7150 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z550,Z4527,Z550,Z550⟩,⟨Z1414,(R Z5472 u127 127),Z1414,Z1414⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),(R (R Z7451 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z905,Z5081,Z905,Z905⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6580,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3452,(R Z7731 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,(R (R Z5244 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1858,Z5968,Z1858,Z1858⟩,⟨Z2647,(R Z6859 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z360 8),Z4314,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1299 93),Z5398,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2158,Z6200,Z2158,Z2158⟩,⟨Z2846,(R Z7269 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4579 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1461 u124 124),(R (R Z5506 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z6376,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z941,Z5111,Z941,Z941⟩,⟨(R Z1654 u88 88),(R (R Z5690 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),Z6630,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,Z7756,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1957 102),Z6008,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2679 u124 124),(R (R Z6944 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z477,(R Z4366 u127 127),Z477,Z477⟩,⟨Z1350,Z5420,Z1350,Z1350⟩,⟨Z2187,(R Z6262 u104 104),Z2187,Z2187⟩,⟨(R u49 Z2895 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4684 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5545,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7490,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z985,Z5146,Z985,Z985⟩,⟨Z1736,(R Z5737 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z7800 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7807 u64 64) u104 104),(R u1 Z9 1)⟩,⟨Z991,Z5174,Z991,Z991⟩,⟨(R u102 Z1755 102),Z5743,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2524 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3875,Z183,Z183⟩,⟨(R u24 Z1154 24),(R (R Z5310 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1970 102),Z6024,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2708 113),Z6986,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4399,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1356,Z5427,Z1356,Z1356⟩,⟨Z2199,Z6278,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4699 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z6448 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z7521 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u24 Z1007 24),Z5194,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1819,(R Z5785 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z264,(R (R Z4178 u60 60) u124 124),Z264,Z264⟩,⟨Z1200,Z5334,Z1200,Z1200⟩,⟨(R u39 Z1999 39),(R (R Z6112 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u102 Z2772 102),(R (R Z7080 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z532,(R (R Z4460 u60 60) u124 124),Z532,Z532⟩,⟨Z1394,(R Z5453 u127 127),Z1394,Z1394⟩,⟨Z2237,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2237,Z2237⟩,⟨(R Z2993 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5588,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R Z7689 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,(R (R Z5219 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1835,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6838 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,(R (R Z4242 u60 60) u124 124),Z343,Z343⟩,⟨(R u24 Z1219 24),Z5369,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2116 109),Z6154,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,(R (R Z7192 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R Z4542 u60 60) u124 124),Z557,Z557⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5493 u127 127),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2273,(R (R Z6342 u16 16) u80 80),Z2273,Z2273⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7456 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z922,Z5090,Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6594,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,(R Z7740 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),Z5263,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1866 u104 104),Z5978,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2653 u60 60),(R Z6873 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4330,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1322,Z5404,Z1322,Z1322⟩,⟨Z2170,Z6216,Z2170,Z2170⟩,⟨(R u24 Z2856 24),(R (R Z7300 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4587 u127 127),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1483 29),Z5526,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6396,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z962,(R (R Z5124 u60 60) u124 124),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6648,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R Z7774 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7816 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z5178,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u39 Z1770 39),Z5748,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5314,Z1186,Z1186⟩,⟨(R (R u102 Z1974 102) u104 104),Z6052,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2734,(R (R Z7053 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4409 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨Z2211,(R (R Z6294 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2952,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4712 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6508,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3325,Z7582,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z5203,Z1018,Z1018⟩,⟨Z1823,(R (R Z5840 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6799,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,(R Z4187 u127 127),Z290,Z290⟩,⟨(R u24 Z1205 24),Z5340,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u39 Z2036 39),Z6120,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u102 Z2776 102),(R Z7129 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u76 Z542 76),Z4498,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1407,Z5460,Z1407,Z1407⟩,⟨Z2241,(R (R Z6322 u16 16) u80 80),Z2241,Z2241⟩,⟨Z2997,(R (R Z7444 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5067,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6560,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,(R Z7704 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z5229,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,(R Z5868 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4251 u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1254,Z5376,Z1254,Z1254⟩,⟨Z2133,Z6172,Z2133,Z2133⟩,⟨(R Z2836 u103 103),(R (R Z7196 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4549 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1444,(R Z5498 u127 127),Z1444,Z1444⟩,⟨(R u76 Z2281 76),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z927,(R (R Z5099 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2473,(R Z6608 u104 104),Z2473,Z2473⟩,⟨Z3488,(R Z7744 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5267 u127 127),Z1128,Z1128⟩,⟨(R Z1870 u104 104),Z5992,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2664,(R (R Z6935 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5409 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2178,(R (R Z6236 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2871,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4662 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z970,Z5136,Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5702 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3581,(R Z7781 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7831 u64 64),(R u65 Z25 65)⟩,⟨Z999,Z5183,Z999,Z999⟩,⟨Z1799,(R Z5752 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z5321,Z1192,Z1192⟩,⟨(R u39 Z1980 39),(R Z6072 u104 104),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2755 u38 38),(R (R Z7072 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z502,Z4415,Z502,Z502⟩,⟨Z1376,(R (R Z5440 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2222,(R (R Z6306 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z2970 u60 60),(R (R Z7419 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z768,(R (R Z4724 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1507 29),Z5579,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6528,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,(R Z7605 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5207 u127 127),Z1025,Z1025⟩,⟨Z1827,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1827,Z1827⟩,⟨(R u49 Z2586 49),(R Z6810 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4207,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5349 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6134,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2782,(R Z7145 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z546 76),Z4508,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1411,Z5466,Z1411,Z1411⟩,⟨Z2247,(R (R Z6328 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3016,(R (R Z7448 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z894,(R Z5072 u127 127),Z894,Z894⟩,⟨(R u29 Z1555 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6574,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3428,(R Z7709 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z5234 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R (R (R Z5872 u60 60) u124 124) u127 127),Z1852,Z1852⟩,⟨Z2628,(R Z6856 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4304 u60 60) u124 124),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1287 93),Z5380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6184,Z2152,Z2152⟩,⟨Z2840,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z605 76),Z4574,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1451 76),(R (R Z5503 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2297 45),Z6364,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z933,Z5104,Z933,Z933⟩,⟨Z1639,(R Z5662 u127 127),Z1639,Z1639⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6620 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3495,Z7750,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6000 u104 104),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2675 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z465,(R (R Z4359 u60 60) u124 124),Z465,Z465⟩,⟨Z1344,(R (R Z5415 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2184,Z6256,Z2184,Z2184⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7375 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5540,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,(R (R Z7486 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z981,Z5143,Z981,Z981⟩,⟨Z1712,(R Z5707 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6696,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R Z7797 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z5190 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1814 u103 103),Z5777,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,⟨(R Z1196 u88 88),Z5327,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1989 39),Z6092,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2764,(R (R Z7076 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z524,Z4431,Z524,Z524⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨Z2230,(R (R Z6312 u16 16) u80 80),Z2230,Z2230⟩,⟨Z2989,(R (R Z7434 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z774 u80 80),(R Z4731 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5583 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R Z6538 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3341,(R (R Z7611 u64 64) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,Z5211,Z1035,Z1035⟩,⟨Z1831,(R Z5856 u127 127),Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6829,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4227,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5360 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2050 8),Z6142,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u39 Z2797 39),(R (R Z7151 u64 64) u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z551,Z4529,Z551,Z551⟩,⟨Z1415,Z5488,Z1415,Z1415⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6336 u16 16) u80 80),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3041,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z906,Z5083,Z906,Z906⟩,⟨(R u29 Z1566 29),Z5639,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3456,(R Z7732 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1859,(R (R Z5970 u16 16) u80 80),Z1859,Z1859⟩,⟨(R Z2649 u60 60),(R Z6860 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4318,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1304,Z5399,Z1304,Z1304⟩,⟨Z2159,(R Z6202 u104 104),Z2159,Z2159⟩,⟨(R u24 Z2847 24),Z7280,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4580 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z6378,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R (R Z7468 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z957,(R (R Z5112 u60 60) u124 124),Z957,Z957⟩,⟨(R Z1655 u80 80),Z5691,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2495 49),Z6632,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,(R Z7769 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3866,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨(R u102 Z1960 102),Z6012,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2680 u124 124),Z6948,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨Z1351,Z5421,Z1351,Z1351⟩,⟨Z2188,(R Z6264 u104 104),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,Z4687,Z714,Z714⟩,⟨(R u93 Z1495 93),Z5547,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u127 127),Z7494,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z986,(R Z5147 u127 127),Z986,Z986⟩,⟨(R Z1737 u38 38),Z5738,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2519 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R Z7801 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7808 u104 104),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5175 u60 60) u124 124),Z992,Z992⟩,⟨(R u102 Z1756 102),(R (R Z5744 u60 60) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2525 49),Z6739,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3876,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1155 24),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6026 u64 64),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2713 113),(R Z7013 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,Z4404,Z491,Z491⟩,⟨Z1357,(R (R Z5428 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2205,Z6280,Z2205,Z2205⟩,⟨(R u113 Z2939 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z722,(R (R Z4700 u60 60) u124 124),Z722,Z722⟩,⟨Z1500,(R Z5571 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6496,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z7546,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z5196,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1820,(R (R Z5786 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,(R (R Z4179 u60 60) u124 124),Z281,Z281⟩,⟨(R u24 Z1202 24),Z5335,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z2001 39),Z6114,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2773,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z536 u12 12),Z4469,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1395,Z5457,Z1395,Z1395⟩,⟨Z2238,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R (R Z7441 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5062,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5592,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6548,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,(R Z7696 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),(R Z5221 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,(R (R Z5863 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4243 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5370 u60 60) u124 124),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,(R (R Z7193 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z564,(R (R Z4543 u60 60) u124 124),Z564,Z564⟩,⟨Z1440,Z5494,Z1440,Z1440⟩,⟨(R u76 Z2275 76),(R (R Z6344 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z923,Z5091,Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6596,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3464,(R Z7741 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),Z5264,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1867 u104 104),Z5980,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2654 u60 60),(R (R Z6886 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4331,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1323,(R (R Z5405 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2174,Z6224,Z2174,Z2174⟩,⟨(R u24 Z2859 24),(R (R Z7301 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4588 u127 127),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1484 93),Z5528,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6398 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R (R Z7475 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z967,Z5127,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5697 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6652 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R (R Z7775 u64 64) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7819,(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z5179,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u39 Z1782 39),(R Z5749 u127 127),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2529 49),Z6773,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,Z5316,Z1187,Z1187⟩,⟨(R u102 Z1975 102),Z6064,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2736,(R Z7060 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4410 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨Z2212,(R (R Z6296 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2953,(R (R Z7412 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),Z4714,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5576 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6512,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,(R Z7587 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,Z5204,Z1019,Z1019⟩,⟨Z1824,(R (R Z5844 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4188 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5342,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6128,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u102 Z2777 102),(R Z7137 u104 104),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4502 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1408,(R (R Z5461 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2242,(R (R Z6323 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z2998 u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5068,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6564,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3422,(R Z7706 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1065,Z5230,Z1065,Z1065⟩,⟨Z1846,(R (R Z5869 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2615 113),(R Z6848 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4294,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z5377,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z6174 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4552 u127 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1445 76),Z5499,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2283 76),Z6350,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z930,Z5100,Z930,Z930⟩,⟨(R u93 Z1593 93),Z5659,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),(R Z6612 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R Z7745 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5270,Z1138,Z1138⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨Z2667,(R (R Z6937 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5410,Z1335,Z1335⟩,⟨Z2179,Z6240,Z2179,Z2179⟩,⟨Z2877,(R Z7362 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4663 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z7480 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z971,(R Z5137 u127 127),Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5704 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3582,Z7783,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R Z7841 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R (R Z5184 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1800,Z5768,Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨(R u39 Z1983 39),Z6074,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2757 u38 38),(R (R Z7073 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z504,(R Z4418 u127 127),Z504,Z504⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨Z2223,(R (R Z6308 u16 16) u80 80),Z2223,Z2223⟩,⟨Z2978,(R (R Z7420 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5580 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z6532 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R Z7606 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,Z5208,Z1029,Z1029⟩,⟨Z1828,(R Z5852 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6811,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4211,Z300,Z300⟩,⟨(R u24 Z1212 24),Z5353,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2047,Z6136,Z2047,Z2047⟩,⟨Z2787,(R Z7146 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z547 76),(R Z4511 u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1412,Z5469,Z1412,Z1412⟩,⟨Z2253,(R (R Z6330 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3018,(R (R Z7449 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z900,Z5073,Z900,Z900⟩,⟨(R u29 Z1556 29),(R Z5616 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6576,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,(R (R Z7711 u64 64) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5236,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨Z2640,(R Z6857 u104 104),Z2640,Z2640⟩⟩,⟨⟨(R u8 Z357 8),Z4306,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1292 93),(R Z5381 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨Z2841,Z7224,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z606 76),Z4576,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1453 76),Z5504,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2298 45),Z6366,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,Z5108,Z934,Z934⟩,⟨Z1645,Z5668,Z1645,Z1645⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6624 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3496,Z7751,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨(R Z1143 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),Z6004,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z466,(R (R Z4360 u60 60) u124 124),Z466,Z466⟩,⟨Z1347,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1347,Z1347⟩,⟨Z2185,Z6258,Z2185,Z2185⟩,⟨(R (R Z2892 u88 88) u104 104),Z7377,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4682 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5541 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z983,Z5144,Z983,Z983⟩,⟨(R Z1733 u38 38),(R (R Z5714 u60 60) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2516 113),Z6701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R Z7798 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1004,Z1004⟩,⟨Z1815,(R Z5778 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4152,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1197 u88 88),Z5328,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1993 39),Z6106,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u102 Z2768 102),(R (R Z7077 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z525,(R (R Z4457 u60 60) u124 124),Z525,Z525⟩,⟨Z1389,Z5450,Z1389,Z1389⟩,⟨Z2233,(R (R Z6313 u16 16) u80 80),Z2233,Z2233⟩,⟨Z2990,(R (R Z7435 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z776,(R Z4732 u127 127),Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R Z6540 u104 104),Z2382,Z2382⟩,⟨Z3351,Z7612,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z5212,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,(R (R Z5857 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6830,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z4231,Z314,Z314⟩,⟨(R u24 Z1216 24),(R Z5362 u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),Z6144,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2801 39),Z7152,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z554,Z4534,Z554,Z554⟩,⟨Z1418,Z5490,Z1418,Z1418⟩,⟨Z2269,(R (R Z6337 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3045,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z907,Z5084,Z907,Z907⟩,⟨(R u29 Z1567 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),Z6586,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3458,(R Z7733 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1098 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1860,(R (R Z5972 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2650 u60 60),(R (R Z6862 u64 64) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4319,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1307,(R (R Z5400 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2160,(R Z6204 u104 104),Z2160,Z2160⟩,⟨(R u24 Z2850 24),(R (R Z7296 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4583,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1469 29),(R Z5508 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6380,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R (R Z7470 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z958,Z5113,Z958,Z958⟩,⟨(R (R Z1656 u80 80) u88 88),Z5693,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6636,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,(R Z7770 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3868,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1147 u88 88),(R Z5306 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1967 102),Z6014,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4382,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1353,Z5424,Z1353,Z1353⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4691 u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u127 127),Z7495,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z988,(R (R Z5154 u60 60) u124 124),Z988,Z988⟩,⟨(R u102 Z1749 102),Z5739,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2521 113),Z6718,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R (R Z7802 u64 64) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32715 ok32715)
