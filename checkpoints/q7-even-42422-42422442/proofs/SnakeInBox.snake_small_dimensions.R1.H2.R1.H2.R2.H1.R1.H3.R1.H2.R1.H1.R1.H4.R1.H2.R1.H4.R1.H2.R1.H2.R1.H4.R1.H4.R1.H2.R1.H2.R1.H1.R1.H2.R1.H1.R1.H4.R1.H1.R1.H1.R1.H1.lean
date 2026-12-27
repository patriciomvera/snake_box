import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286831139) (lf 57349) (lf 57349)) (node (lf 103364630315148) (lf 100067638165556) (lf 103364630315148) (lf 103364630315148)) (lf 1548445) (lf 16040943819)) (node (node (lf 84122371432583) (lf 7527172381168909221904) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 134149546344456) (lf 57727112224777) (lf 57727112224777)) (lf 57729259986953) (lf 135805928259798)) (node (node (lf 17043571204103) (lf 6715371533333206204444) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583343) (lf 127553281785876) (lf 16040583343) (lf 16040583343)) (lf 5839167571) (lf 3162407)) (node (node (lf 117110136348821) (lf 954849989938020382) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 127554355527716) (lf 135801968418983) (lf 135801968418983)) (lf 1876163) (lf 3309929))) (node (node (node (lf 1409392645) (lf 116555749425187) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 963870381587300406) (lf 319523) (lf 319523)) (lf 1441187619047702584) (lf 1957999)) (node (node (lf 7379454317793297612932) (lf 6346391613663047041048) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524425) (lf 7674728314962298044424) (lf 12416524425) (lf 12416524425)) (lf 128107132035209) (lf 1941693)) (node (node (lf 783713206178758790) (lf 85769423683612) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 114360215797796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 134704470319253) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 963862685005905960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 8707755016679445807160) (lf 4362543159) (lf 4362543159)) (lf 15906709733) (lf 3416479))) (node (node (node (lf 1543577607) (lf 6715317483540607893520) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 954875276826345536) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 1657386792662138960)) (node (node (lf 15944059559941) (lf 7895981166252251250712) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 9076870015751124008968) (lf 1417261) (lf 1417261)) (lf 59928551661581) (lf 3547567)) (node (node (lf 114908697043081) (lf 6715389548831227346974) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 129754720993336) (lf 134702322573477) (lf 134702322573477)) (lf 122609976533143) (lf 3227975)) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 114362363281476) (lf 101717107875993) (lf 101717107875993)) (lf 7986798631) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 14227996756) (lf 100616656707719) (lf 100616656707719)) (lf 1630279) (lf 16443662517)) (node (node (lf 112709673787525) (lf 10201071640) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 1163278) (lf 130303739076749) (lf 130303739076749)) (lf 1062963875027697804) (lf 3490073)) (node (node (lf 46732801155093) (lf 7527091324072197799966) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 127557308317776) (lf 31339772698647) (lf 31339772698647)) (lf 6241820749) (lf 3408215)) (node (node (lf 1261038683667202056) (lf 819750793988456494) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564851) (lf 135253889826896) (lf 1564851) (lf 1564851)) (lf 7584161865) (lf 900814488306475052)))) (node (node (node (node (lf 1138821) (lf 13423108168) (lf 1138821) (lf 1138821)) (node (lf 103364630315148) (lf 12080119860) (lf 103364630315148) (lf 103364630315148)) (lf 4362592287) (lf 62129722712109)) (node (node (lf 110512261111943) (lf 116557896908816) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940896786378440712) (lf 90169080578056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 57729796874249) (lf 135805122822326)) (node (node (lf 9961448974183116652550) (lf 94568469331996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745468585) (lf 101165136543766) (lf 11745468585) (lf 11745468585)) (lf 16309215443) (lf 3326247)) (node (node (lf 7822230220957885309074) (lf 7379472340983537303592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 8781478932684030279718) (lf 135801968320663) (lf 135801968320663)) (lf 1892547) (lf 3482023))) (node (node (node (lf 10000343173) (lf 6420151563962208682000) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 112162400469046) (lf 1368227) (lf 1368227)) (lf 175926223028280) (lf 7449960495)) (node (node (lf 5033287691) (lf 711652311524687896) (lf 5033287691) (lf 5033287691)) (node (lf 8560118005452542083208) (lf 7674737322161552801800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044945627757707400) (lf 210014640521278)) (node (node (lf 44531361898505) (lf 116558702215196) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388627) (lf 101166210285606) (lf 12282388627) (lf 12282388627)) (lf 134154714497172) (lf 3359035)) (node (node (lf 118207768879251) (lf 11275206696) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 8781587028970692018232) (lf 35737953542185) (lf 35737953542185)) (lf 16443613413) (lf 3441023))) (node (node (node (lf 2617368583) (lf 6198817656675055681552) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 917568) (lf 99517413499013) (lf 99517413499013)) (lf 117111747322053) (lf 16577896691)) (node (node (lf 42334217707533) (lf 95667712540696) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532865973856059404) (lf 1146892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 114912724082885) (lf 3293449)) (node (node (lf 1543675923) (lf 94568603549726) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 114362363281476) (lf 134702591025317) (lf 134702591025317)) (lf 1108007568553951382) (lf 3293515)) (node (node (lf 7896026205551489900690) (lf 94565516705836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040758936) (lf 130855037943876) (lf 101717040758936) (lf 101717040758936)) (lf 15638257863) (lf 10940022812))) (node (node (node (lf 1122313) (lf 810727102059282448) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 6789041405042750504968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118210990497927) (lf 16443416757)) (node (node (lf 95118293049477) (lf 7896125281440327368728) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810447) (lf 107761669537806) (lf 61026049810447) (lf 61026049810447)) (lf 62127843418185) (lf 3473693)) (node (node (lf 117108257235091) (lf 10603724830) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 1933420) (lf 65424633159703) (lf 65424633159703)) (lf 778327) (lf 3391835)) (node (node (lf 101715094446217) (lf 11677466670) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 134155988795496) (lf 1548349) (lf 1548349)) (lf 108807456308923179341512744) (lf 900815587818102830)))) (node (node (node (node (lf 1204359) (lf 112161125695564) (lf 1204359) (lf 1204359)) (node (lf 1288081174635470870) (lf 112162266251316) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 516151) (lf 15906726093)) (node (node (lf 110511187370117) (lf 6198808653873847435288) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749927) (lf 8560036922513145774088) (lf 15637749927) (lf 15637749927)) (lf 128106595147973) (lf 7852597305)) (node (node (lf 96216999387271) (lf 7896017197248293535772) (lf 96216999387271) (lf 96216999387271)) (node (lf 11678351528) (lf 101165136543766) (lf 11678351528) (lf 11678351528)) (lf 64327135043605) (lf 3375405)) (node (node (lf 1237015) (lf 7379508369780556333096) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 127554489745446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990819) (lf 3375481))) (node (node (node (lf 11074117765) (lf 7379382255796850196496) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 7896161326730020814902) (lf 29140078370853) (lf 29140078370853)) (lf 614467) (lf 16040935598)) (node (node (lf 11476787339) (lf 6715371531134182948888) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 114358336749576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7181279307) (lf 3227907)) (node (node (lf 1225023080250834952) (lf 963856089681149980) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 1359910) (lf 64325255864357) (lf 64325255864357)) (lf 65426780905495) (lf 3408193)) (node (node (lf 100615582834823) (lf 7379481350381815316524) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639465) (lf 130854232637496) (lf 3825639465) (lf 3825639465)) (lf 16443547813) (lf 900799095143686160))) (node (node (node (lf 4765048839) (lf 711647910256951312) (lf 4765048839) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 16577880243)) (node (node (lf 86321394720907) (lf 7379508360984463310872) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218155) (lf 127552744914956) (lf 15906218155) (lf 15906218155)) (lf 112713566560397) (lf 3408145)) (node (node (lf 12013723795) (lf 95668115193886) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 134153572876356) (lf 134702322458773) (lf 134702322458773)) (lf 761939) (lf 3178833)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 9002947965552190685254) (lf 499755) (lf 499755)) (lf 16040911015) (lf 10940039198))) (node (node (node (lf 40134926016521) (lf 7822230214356251344912) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 91268592222216) (lf 31338833174565) (lf 31338833174565)) (lf 8486466154191170060422) (lf 7986896951)) (node (node (lf 6346382602072256233604) (lf 6198817663272125448220) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594852366) (lf 8781587005880947834894) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1513254010118275088) (lf 3408159)) (node (node (lf 86321931657349) (lf 7527172388865490616350) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 135255768875116) (lf 101717107957911) (lf 101717107957911)) (lf 1826975) (lf 3318163)) (node (node (lf 101165338624136) (lf 109962840309806) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 135255903092846) (lf 4094074925) (lf 4094074925)) (lf 128108541542568) (lf 963865988708352046)))) (node (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (node (lf 122058542669974) (lf 7896161325630509187124) (lf 122058542669974) (lf 122058542669974)) (lf 12819292335) (lf 15906676909)) (node (node (lf 110512261243017) (lf 7526974227183351070744) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342749833) (lf 8560117987306438590472) (lf 11342749833) (lf 11342749833)) (lf 128106595147913) (lf 206716105719864)) (node (node (lf 711647915559436422) (lf 7896026204447548293148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 130851950936086) (lf 1466419) (lf 1466419)) (lf 12544308434414017740820) (lf 3457327)) (node (node (lf 47830836387863) (lf 900812289283194920) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 8560172056890246201400) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 3506553))) (node (node (node (lf 13221798021) (lf 5829873768000938803216) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 954873077803057216) (lf 55528894341157) (lf 55528894341157)) (lf 1663171) (lf 62129856913489)) (node (node (lf 1155085) (lf 6641602569237720039448) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 130851011411976) (lf 11745452171) (lf 11745452171)) (lf 15772246155) (lf 3416479)) (node (node (lf 9731956873) (lf 92369580261406) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 108863999754296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804116164807) (lf 3522881)) (node (node (lf 118208171532435) (lf 7379508371979579588652) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 9076870042139403075640) (lf 4362543129) (lf 4362543129)) (lf 7047274535) (lf 89619862257680))) (node (node (node (lf 13355786375) (lf 6715371526736136437776) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 116561923440716) (lf 56628540203047) (lf 56628540203047)) (lf 7822338331541218279556) (lf 7852679221)) (node (node (lf 112710479093899) (lf 100065759117336) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218149) (lf 101164599672846) (lf 15906218149) (lf 15906218149)) (lf 130306155323533) (lf 3277079)) (node (node (lf 46730922074131) (lf 810734798640676894) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 129755660517446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3424597)) (node (node (lf 31337759285257) (lf 963864885774172204) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371881738282) (lf 134153707094086) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 9076870068535266164902) (lf 89620801781790))) (node (node (node (lf 79791760605864921497911300) (lf 900799095143661584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 114358336749576) (lf 57728185999399) (lf 57728185999399)) (lf 57729259987013) (lf 7986667575)) (node (node (lf 7527046286980775231620) (lf 7526983236581629083676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 82473304375316) (lf 12819226791) (lf 12819226791)) (lf 14027432081) (lf 3522847)) (node (node (lf 117108257235077) (lf 116558836432926) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 8560036937906308562980) (lf 101717107859607) (lf 101717107859607)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 1279072875734867988) (lf 11677859886) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 12685058205) (lf 7449976939) (lf 918834390481076278))))) (node (node (node (node (node (lf 155659) (lf 524323) (lf 155659) (lf 155659)) (node (lf 10537304204) (lf 7896026217641687826484) (lf 10537304204) (lf 10537304204)) (lf 1564735) (lf 15772246187)) (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 6125057697579801018376) (lf 57728185999369) (lf 57728185999369)) (lf 57729796874309) (lf 135805928259766)) (node (node (lf 25840603766799) (lf 756690503600504860) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452239) (lf 108861583835156) (lf 16040452239) (lf 16040452239)) (lf 14430150867) (lf 3211559)) (node (node (lf 117110136283269) (lf 963857189192777758) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 130852890460196) (lf 105015642742935) (lf 105015642742935)) (lf 1876131) (lf 3285391))) (node (node (node (lf 2483134469) (lf 117658683834454) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 100063074844726) (lf 352291) (lf 352291)) (lf 1441187619047702584) (lf 7584211051)) (node (node (lf 7379454317793767399558) (lf 6420178589958019465240) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637881001) (lf 107761266884616) (lf 15637881001) (lf 15637881001)) (lf 1044949476249747652) (lf 16376496316)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 1343524) (lf 12282405043) (lf 12282405043)) (lf 134704470204565) (lf 3522869)) (node (node (lf 84023517546404981246148614) (lf 92366493450280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 8781541992974418231352) (lf 31339772715033) (lf 31339772715033)) (lf 16443580645) (lf 3359103))) (node (node (node (lf 2617319431) (lf 702640711002193936) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 112157702848576) (lf 95119098552453) (lf 95119098552453)) (lf 46734412128261) (lf 1657386792527921232)) (node (node (lf 42332338626565) (lf 6715398552731947221016) (lf 42332338626565) (lf 42332338626565)) (node (lf 59926403915789) (lf 78074720927756) (lf 59926403915789) (lf 59926403915789)) (lf 100344827939109294114947140) (lf 3383707)) (node (node (lf 14026940557) (lf 774706001621647390) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573461) (lf 130854232637496) (lf 134702322573461) (lf 134702322573461)) (lf 135804116066455) (lf 3293511)) (node (node (lf 118209782145159) (lf 7896026213243641315372) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973658265) (lf 9002947964452679057476) (lf 101716973658265) (lf 101716973658265)) (lf 6912794663) (lf 89620399128600))) (node (node (node (lf 13355901063) (lf 6641611572038928285712) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 14362214486) (lf 100617059360903) (lf 100617059360903)) (lf 12027736542807803314182) (lf 134706483601589)) (node (node (lf 95118293082253) (lf 954846689523925016) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 130851414065166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1062962225558880396) (lf 3375389)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 130855843250256) (lf 30239992635415) (lf 30239992635415)) (lf 6241820701) (lf 3424599)) (node (node (lf 84122774184073) (lf 100067235512366) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 9076870055333542608976) (lf 1564843) (lf 1564843)) (lf 7584161833) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 954862082686713908) (lf 1302559) (lf 1302559)) (lf 532543) (lf 62129722662989)) (node (node (lf 84122371432581) (lf 117657408552976) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 8560027915313891016712) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 12101532530700077023300) (lf 7986913385)) (node (node (lf 87420906365067) (lf 95667980976156) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745468561) (lf 108861718052886) (lf 11745468561) (lf 11745468561)) (lf 14430134419) (lf 3457321)) (node (node (lf 7822230218758660702340) (lf 7379481348182792060968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 9076626837863919976486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892515) (lf 3539313))) (node (node (node (lf 11074084997) (lf 6641512492847125954576) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 116560447045686) (lf 1400995) (lf 1400995)) (lf 175926223011896) (lf 7449927727)) (node (node (lf 9597722763) (lf 6346436649659320827928) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 108860778528776) (lf 1400875) (lf 1400875)) (lf 1044949476249747592) (lf 210014103650366)) (node (node (lf 44531361882121) (lf 117658213859356) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 107763280150566) (lf 16308953267) (lf 16308953267)) (lf 1098995421161226388) (lf 3391803)) (node (node (lf 87421443301511) (lf 7896161319033439420456) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 9076734934150581715000) (lf 35737953542169) (lf 35737953542169)) (lf 15906676933) (lf 3473791))) (node (node (node (lf 4764852231) (lf 6346391609265000529936) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 116555749425216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840344261) (lf 16443662547)) (node (node (lf 24740957888517) (lf 7895990173451506008088) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856010252) (lf 8781478918390379118604) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 130306155323595) (lf 3211535)) (node (node (lf 10134659219) (lf 7895981169550786134046) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1605700) (lf 134702591025301) (lf 134702591025301)) (lf 1108003719927611542) (lf 3375437)) (node (node (lf 7896026202252887867526) (lf 109962706092076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716906541208) (lf 135253084520516) (lf 101716906541208) (lf 101716906541208)) (lf 15638257831) (lf 10469531676))) (node (node (node (lf 13745036271621) (lf 7379508356586416799760) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 78074452492296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1035945575462789314) (lf 1103514964915290292)) (node (node (lf 112710479093893) (lf 116558433779736) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 8781532962685419290638) (lf 61026049777679) (lf 61026049777679)) (lf 62127843418129) (lf 3490077)) (node (node (lf 99516339626131) (lf 954849988058808350) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 1949806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6376054815) (lf 3473755)) (node (node (lf 84122707067016) (lf 954858784151830574) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 135255500439656) (lf 4362575925) (lf 4362575925)) (lf 128108608430249) (lf 918829992434565166)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (node (lf 1288081174635470862) (lf 116560312827956) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 4228243487) (lf 15906726061)) (node (node (lf 110512261111941) (lf 6420169582758764707864) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 7305739390291907379208) (lf 101716168335497) (lf 101716168335497)) (lf 110514274869385) (lf 206716105818216)) (node (node (lf 96217938927759) (lf 810733702350274588) (lf 96217938927759) (lf 96217938927759)) (node (lf 11678351504) (lf 107762206408726) (lf 11678351504) (lf 11678351504)) (lf 12544308438262509879364) (lf 3391789)) (node (node (lf 17044108140563) (lf 810740299420041256) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 9076870032243798425638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8929278100447367282850) (lf 3408249))) (node (node (node (lf 13221601413) (lf 7526956208386795044880) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 954863184077553718) (lf 55528357437477) (lf 55528357437477)) (lf 680003) (lf 16040902830)) (node (node (lf 13624270987) (lf 756688304577249304) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 9002947931467330224136) (lf 11745468587) (lf 11745468587)) (lf 12175328511995280900106) (lf 3260675)) (node (node (lf 79724190736521) (lf 6641584558137745408030) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 127554489745446) (lf 64324987297813) (lf 64324987297813)) (lf 12618104422856248672326) (lf 3440961)) (node (node (lf 118207768879239) (lf 95669054717996) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 134152767569976) (lf 3825639449) (lf 3825639449)) (lf 15369543845) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 7379409277394614468624) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289221) (lf 1108019665060905138)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 130851279847436) (lf 130303739125901) (lf 130303739125901)) (lf 130305886871693) (lf 3457297)) (node (node (lf 14161207443) (lf 7895990176750040891422) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 114362497499206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778323) (lf 3244369)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 127556637229126) (lf 516147) (lf 516147)) (lf 16577781959) (lf 10603749406))) (node (node (node (lf 40134926082057) (lf 819734301314039824) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 101164197019656) (lf 22542605918217) (lf 22542605918217)) (lf 1035945575395639430) (lf 974951)) (node (node (lf 7526974222789667537028) (lf 6346391615862070296604) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 127552879132686) (lf 11745452199) (lf 11745452199)) (lf 1513271052884049936) (lf 3440927)) (node (node (lf 99516339658901) (lf 109961766567966) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 135256305746036) (lf 135802102669491) (lf 135802102669491)) (lf 14967038111) (lf 3514795)) (node (node (lf 1286173) (lf 112161863598126) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 135256305746036) (lf 4094074909) (lf 4094074909)) (lf 1049465172316979368) (lf 95668451278894)))) (node (node (node (node (lf 7158066364012550996100) (lf 14362001475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122058542669966) (lf 963869283820683316) (lf 122058542669966) (lf 122058542669966)) (lf 12819292319) (lf 130307497500845)) (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 8707691939896383438856) (lf 15637749925) (lf 15637749925)) (lf 128107132035269) (lf 206715971502136)) (node (node (lf 783705509597364358) (lf 900805692213428252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 135249997512726) (lf 3691421747) (lf 3691421747)) (lf 12544308438262509764628) (lf 3195187)) (node (node (lf 47830433718279) (lf 918826688061112360) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825655861) (lf 7674737348549831868472) (lf 3825655861) (lf 3825655861)) (lf 7315693605) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 6198808649475800924176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 963880277192015936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728707) (lf 62129722695761)) (node (node (lf 15944059559947) (lf 6715389545532692463640) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 134149546344456) (lf 15772016811) (lf 15772016811)) (lf 1053954476615417994) (lf 3449251)) (node (node (lf 114908697059465) (lf 7895963155152276619294) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740181) (lf 114361557975096) (lf 101716973740181) (lf 101716973740181)) (lf 118211661586583) (lf 3547567)) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825541145) (lf 108864805060676) (lf 3825541145) (lf 3825541145)) (lf 7986864231) (lf 734173610880778264))) (node (node (node (lf 10134610055) (lf 756683906530738192) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 117661435084876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412634141899923931268) (lf 7852564533)) (node (node (lf 112711552835723) (lf 7896026202248525037592) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992653) (lf 107761669537806) (lf 12684992653) (lf 12684992653)) (lf 130305886822541) (lf 3375385)) (node (node (lf 46731190509587) (lf 98966650126366) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 130855172161606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3490133)) (node (node (lf 1261021641035644936) (lf 7379508373079091216430) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564861) (lf 9076870049835984470086) (lf 1564861) (lf 1564861)) (lf 1908841) (lf 900812289282998307))) (node (node (node (lf 79791760605869319544422404) (lf 918813493921579024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1114120) (lf 57727112241161) (lf 57727112241161)) (lf 40136939708425) (lf 7986667575)) (node (node (lf 7527046286980976582788) (lf 86871887822876) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745419407) (lf 101165002326036) (lf 11745419407) (lf 11745419407)) (lf 14027399313) (lf 3178789)) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 7305739405685070168100) (lf 135802102669479) (lf 135802102669479)) (lf 1892581) (lf 3309923)) (node (node (lf 1279072875734867980) (lf 954858786031042606) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1548469) (lf 16040960235) (lf 12215148598))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1335360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12617752724) (lf 900818886352961588) (lf 12617752724) (lf 12617752724)) (lf 4362592311) (lf 1071986469458493610)) (node (node (lf 92919001325703) (lf 7822320286348798918672) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 6789140484234552836104) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 44535120437257) (lf 135805928128694)) (node (node (lf 25840603750411) (lf 92369446043676) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971431) (lf 114359142055956) (lf 131403384971431) (lf 131403384971431)) (lf 16309199059) (lf 3227943)) (node (node (lf 6641530511650192507012) (lf 6641602578033813061672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 7305739406784581795878) (lf 135802505322663) (lf 135802505322663)) (lf 1925351) (lf 3375473))) (node (node (node (lf 4630814725) (lf 5829855753602429288464) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (lf 1441187619047702584) (lf 7584211047)) (node (node (lf 7379454317793767399556) (lf 7526983234382605828120) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 8560172030501967134728) (lf 15637749897) (lf 15637749897)) (lf 936859236700815496) (lf 210014640652382)) (node (node (lf 9346855575561) (lf 900805694897848348) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 127554355527716) (lf 12148170899) (lf 12148170899)) (lf 134154714497220) (lf 3359031)) (node (node (lf 87421443301523) (lf 109962437656616) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655849) (lf 114361557975096) (lf 3825655849) (lf 3825655849)) (lf 15638241477) (lf 3383707))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 14227767360) (lf 99517145063557) (lf 99517145063557)) (lf 97926681079912863791333380) (lf 7986896947)) (node (node (lf 24740957921293) (lf 783709902341521432) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 101164465455116) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 100344237589254090412032012) (lf 3178761)) (node (node (lf 14026940553) (lf 7379472335485979164702) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447573) (lf 134152767569976) (lf 103916265447573) (lf 103916265447573)) (lf 1108007568553951430) (lf 3457353)) (node (node (lf 6715326495144419672198) (lf 900814488306450476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857256) (lf 127556503011396) (lf 101717040857256) (lf 101717040857256)) (lf 16040927463) (lf 900805692213452828))) (node (node (node (lf 13356032135) (lf 7379481334988652527632) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 76974940848136) (lf 127005875364007) (lf 127005875364007)) (lf 12027736550504384708614) (lf 16443547861)) (node (node (lf 112710479126669) (lf 109961363914776) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 7674674275065304383502) (lf 1433647) (lf 1433647)) (lf 1062963875027648652) (lf 3391773)) (node (node (lf 86321931657363) (lf 819742001116659742) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 134154378182736) (lf 65424633258023) (lf 65424633258023)) (lf 6241755165) (lf 3490135)) (node (node (lf 101715094462613) (lf 900815587818078254) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 129757942218856) (lf 1466539) (lf 1466539)) (lf 62129453998121) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 1288063580368977934) (lf 109963242962996) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 4228309039) (lf 62129722662957)) (node (node (lf 110510650499205) (lf 9664593936) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524455) (lf 6789149491433807593480) (lf 12416524455) (lf 12416524455)) (lf 12101532530700077006856) (lf 7986913337)) (node (node (lf 96216999387275) (lf 810733699129049116) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745435793) (lf 1228822) (lf 11745435793) (lf 11745435793)) (lf 8929188018558074372242) (lf 3244331)) (node (node (lf 7822230220957683957892) (lf 95668786282536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 107763280150566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990891) (lf 3391859))) (node (node (node (lf 13221568645) (lf 6715299469142098378768) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (lf 565315) (lf 16040935654)) (node (node (lf 11476770955) (lf 6420223625954293252120) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 8560181037701221892104) (lf 3154485291) (lf 3154485291)) (lf 1044949476249731208) (lf 3162371)) (node (node (lf 1225023080250851340) (lf 10469900316) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8929043885775664726162) (lf 108862791794726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134154714382484) (lf 3350935)) (node (node (lf 100615985504407) (lf 954855487496159272) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 127555697705016) (lf 4362543157) (lf 4362543157)) (lf 15906676901) (lf 3506559))) (node (node (node (lf 2617434119) (lf 6420178585559972954128) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 117655261069376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 112713432342661) (lf 16443662515)) (node (node (lf 42333143932933) (lf 6715425574329711493144) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234469) (lf 107761535320076) (lf 11611234469) (lf 11611234469)) (lf 114912724082829) (lf 3244303)) (node (node (lf 12013707411) (lf 774706004842872862) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 127556503011396) (lf 103915996881045) (lf 103915996881045)) (lf 1108007568553853078) (lf 3391821)) (node (node (lf 7896026205551489900678) (lf 7896107278036934131756) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 8781695121958818873412) (lf 516157) (lf 516157)) (lf 16577847527) (lf 783715955963707422))) (node (node (node (lf 22541666230281) (lf 7527082309176361648144) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 81372987424776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 963880284776317062) (lf 2023543)) (node (node (lf 112711552835717) (lf 117657945423896) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142112669538808283150) (lf 108861181181966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 62127843385361) (lf 3522845)) (node (node (lf 117108525670547) (lf 963857187447767070) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 1998964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778271) (lf 3490139)) (node (node (lf 101165338640532) (lf 95665028333614) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 130857722298476) (lf 4362575917) (lf 4362575917)) (lf 128108474212521) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 14227767363) (lf 1204363) (lf 1204363)) (node (lf 104464276177038) (lf 117659824472116) (lf 104464276177038) (lf 104464276177038)) (lf 516143) (lf 130307900154029)) (node (node (lf 92919001391241) (lf 702645109048705048) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 7674674271766769500168) (lf 128105521160359) (lf 128105521160359)) (lf 128107132035271) (lf 1693418338862825528)) (node (node (lf 96217938911371) (lf 819740898383806492) (lf 96217938911371) (lf 96217938911371)) (node (lf 11678318736) (lf 114359276273686) (lf 11678318736) (lf 11678318736)) (lf 12544200348022960848916) (lf 3457325)) (node (node (lf 47830433718291) (lf 7379517376979811090472) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 7305793459875714990136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3424633))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 963870383332311094) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 62129856946281)) (node (node (lf 13624500363) (lf 7527028270378879615000) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 127552476479496) (lf 11611234443) (lf 11611234443)) (lf 15772262603) (lf 3293443)) (node (node (lf 9731956877) (lf 756691603112132638) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 130853024677926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12617996332616565440534) (lf 3473729)) (node (node (lf 118209782161559) (lf 7895990184446622285868) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953443865) (lf 135252279214136) (lf 35737953443865) (lf 35737953443865)) (lf 1892455) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 7526983229984559317008) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 13422690376) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 2007157)) (node (node (lf 112709673787531) (lf 819738699360550936) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992677) (lf 82472901722126) (lf 12684992677) (lf 12684992677)) (lf 130306155323589) (lf 3490065)) (node (node (lf 945853788350218387) (lf 783713204097630238) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 1622086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778315) (lf 3375445)) (node (node (lf 31337759301653) (lf 11543642156) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 129755660517446) (lf 516139) (lf 516139)) (lf 16577781927) (lf 954852741804097566))) (node (node (node (lf 79790579942186610048679940) (lf 100065222246416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 107761266884616) (lf 57727112241189) (lf 57727112241189)) (lf 1646665) (lf 974935)) (node (node (lf 7527046280383705464964) (lf 6641539521041959993372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452175) (lf 130851414065166) (lf 11745452175) (lf 11745452175)) (lf 14027432137) (lf 3473695)) (node (node (lf 117108525703317) (lf 900806794409476126) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 6789149506826970382372) (lf 105015777091735) (lf 105015777091735)) (lf 1827025) (lf 3162467)) (node (node (lf 1279055281468375052) (lf 116559910174766) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 9076870068527682142312) (lf 4094009373) (lf 4094009373)) (lf 128108541313192) (lf 819754099167117364)))) (node (node (node (node (lf 872488965) (lf 1335408) (lf 872488965) (lf 872488965)) (node (lf 999903581552427150) (lf 918834384642506806) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819226783) (lf 15906480301)) (node (node (lf 7379382255801213173892) (lf 702645112269930520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 8781478916191355863048) (lf 101716168319113) (lf 101716168319113)) (lf 114912455598217) (lf 2007277)) (node (node (lf 783713206245908618) (lf 10469507100) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3557187603) (lf 91270471270436) (lf 3557187603) (lf 3557187603)) (lf 134704470319301) (lf 3277107)) (node (node (lf 47832447000599) (lf 11274813480) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558569) (lf 108863999754296) (lf 35737953558569) (lf 35737953558569)) (lf 7852564517) (lf 3187075))) (node (node (node (lf 1105927) (lf 6420169578360718196752) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 109958679560256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1613893) (lf 1657386792662171752)) (node (node (lf 24740957888523) (lf 7527046284777389129752) (lf 24740957888523) (lf 24740957888523)) (node (lf 15771984011) (lf 135249057988616) (lf 15771984011) (lf 15771984011)) (lf 1679437) (lf 3482023)) (node (node (lf 14026940559) (lf 756691606333358110) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025331) (lf 1507384) (lf 134702591025331) (lf 134702591025331)) (lf 135804116164759) (lf 3293509)) (node (node (lf 100615985488007) (lf 7896017206044386557996) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 8560181070686570725444) (lf 101717107974313) (lf 101717107974313)) (lf 7449927751) (lf 783715955561054232))) (node (node (node (lf 11208351879) (lf 7379454313390888255504) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 13691125836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8412670170696942895236) (lf 7852433461)) (node (node (lf 86321394720901) (lf 900803493190172696) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 108861181181966) (lf 15906349229) (lf 15906349229)) (lf 1062963875027697860) (lf 3408153)) (node (node (lf 29139004497941) (lf 7896017198347805163550) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 135253218738246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1728715) (lf 3539285)) (node (node (lf 1261038683667218452) (lf 98967723868206) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548467) (lf 127557308317776) (lf 1548467) (lf 1548467)) (lf 7584161893) (lf 900812289283219496))) (node (node (node (lf 79791760605869320014209030) (lf 9664200720) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 127552476479496) (lf 31338833158153) (lf 31338833158153)) (lf 57729796874311) (lf 135805995245751)) (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 114359142055956) (lf 16040452263) (lf 16040452263)) (lf 114912656949392) (lf 3195173)) (node (node (lf 99516339626117) (lf 10604118046) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 8560118002699601379364) (lf 135802102669463) (lf 135802102669463)) (lf 1925349) (lf 3342691)) (node (node (lf 10478164998020038557708) (lf 963865985285799982) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12684992669) (lf 15906726091) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 548928) (lf 1106053) (lf 1106053)) (node (lf 12617752716) (lf 918833285130879028) (lf 12617752716) (lf 12617752716)) (lf 4362592303) (lf 1941613)) (node (node (lf 110511187370119) (lf 112159850332176) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786378440740) (lf 7305649318299359805448) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 57729259970569) (lf 1112522164304265398)) (node (node (lf 9961376916589078724614) (lf 756690506821730332) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959233624260750) (lf 91269531746326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14295916691) (lf 3309863)) (node (node (lf 7822122132367603810436) (lf 774711499179786280) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 8560118003799113007142) (lf 135802505322647) (lf 135802505322647)) (lf 1990887) (lf 3457393))) (node (node (node (lf 9463472261) (lf 6198790635077291409424) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 7896107283534492270646) (lf 1351843) (lf 1351843)) (lf 175926223028284) (lf 7584210991)) (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 9002893888271801679880) (lf 128105521160329) (lf 128105521160329)) (lf 8560226109437932765320) (lf 210014640652350)) (node (node (lf 44531361898509) (lf 112160655638556) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 134151425392676) (lf 16308936883) (lf 16308936883)) (lf 117112082825364) (lf 3424567)) (node (node (lf 100615582834835) (lf 117659019165736) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 8560226100085774745656) (lf 3825655833) (lf 3825655833)) (lf 15638241445) (lf 3408255))) (node (node (node (lf 1543626759) (lf 7822122127965194256400) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 14362001472) (lf 125906229469349) (lf 125906229469349)) (lf 97926681115941660810297348) (lf 13651122103080490516530)) (node (node (lf 42333143965709) (lf 7527055291976643887128) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532857727317475340) (lf 114358605185036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 100344827939109294114947084) (lf 3211529)) (node (node (lf 936828446616682632) (lf 7527046288075924013086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 108864805060676) (lf 101716973625493) (lf 101716973625493)) (lf 999917328870719638) (lf 3539273)) (node (node (lf 7895918115861830975622) (lf 11543248940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 129755526299716) (lf 101717040857240) (lf 101717040857240)) (lf 16577798375) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 95667175669776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 78074452492296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 16443547829)) (node (node (lf 112711552868493) (lf 112160387203096) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 8781478919489890746382) (lf 61026049810471) (lf 61026049810471)) (lf 1712209) (lf 3440925)) (node (node (lf 99516071190675) (lf 918821190502973470) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 1900648) (lf 65424633258007) (lf 65424633258007)) (lf 1826911) (lf 3359067)) (node (node (lf 101715094462601) (lf 918829986595995694) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466222563498) (lf 130857453863016) (lf 104466222563498) (lf 104466222563498)) (lf 7047028777) (lf 95668450885678)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 1288081172555022350) (lf 7896107282434980642868) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 4228309023) (lf 62129722466349)) (node (node (lf 92919001325701) (lf 5829873772398985314328) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766217) (lf 91268592222216) (lf 11342766217) (lf 11342766217)) (lf 114912455614661) (lf 7986815033)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611218065) (lf 134150485868566) (lf 11611218065) (lf 11611218065)) (lf 1744981) (lf 3309867)) (node (node (lf 7822230220957885309060) (lf 810740296198815784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 114360350015526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925283) (lf 3252619))) (node (node (node (lf 10000375941) (lf 684626312492679184) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 12214730806) (lf 1351717) (lf 1351717)) (lf 581699) (lf 131407344877742)) (node (node (lf 13624254603) (lf 6641584554839210524696) (lf 13624254603) (lf 13624254603)) (node (lf 3020251147) (lf 9002902895471056437256) (lf 3020251147) (lf 3020251147)) (lf 1663051) (lf 3187075)) (node (node (lf 1225023080250851336) (lf 954848890426392604) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1482805) (lf 114360350015526) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3375425)) (node (node (lf 118208171548823) (lf 963862686750916648) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 129754720993336) (lf 31339638497305) (lf 31339638497305)) (lf 16443547845) (lf 3539327))) (node (node (node (lf 4764917767) (lf 6641539514444890226704) (lf 4764917767) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 112163608428616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111478853765) (lf 16577880275)) (node (node (lf 42334217805837) (lf 810731500105793560) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 114358605185036) (lf 11611234445) (lf 11611234445)) (lf 130305886871749) (lf 3375377)) (node (node (lf 14161191059) (lf 783713200876404766) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 130855037943876) (lf 134702859460757) (lf 134702859460757)) (lf 778333) (lf 3457357)) (node (node (lf 7896026205551422750854) (lf 112161729380396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 114362497499206) (lf 499763) (lf 499763)) (lf 16040911047) (lf 810737553727979550))) (node (node (node (lf 40133852274697) (lf 98965710602256) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 82472499068936) (lf 1384489) (lf 1384489)) (lf 1035937878814244998) (lf 974963)) (node (node (lf 112711552966797) (lf 10201464856) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567594852390) (lf 8781541969884674048014) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1513271052884082760) (lf 3359007)) (node (node (lf 117110136283283) (lf 86868935311390) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 2015350) (lf 101717107957927) (lf 101717107957927)) (lf 1827031) (lf 3539291)) (node (node (lf 101165338640520) (lf 7527172397661583638574) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 134156391448686) (lf 4362575901) (lf 4362575901)) (lf 128108541542600) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (node (lf 122056462221454) (lf 12080513076) (lf 122056462221454) (lf 122056462221454)) (lf 516127) (lf 15906676941)) (node (node (lf 110511187435657) (lf 7379400274593406222360) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524453) (lf 101164197019656) (lf 12416524453) (lf 12416524453)) (lf 114912455614601) (lf 206716105818168)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (node (lf 11544101008) (lf 127553416003606) (lf 11544101008) (lf 11544101008)) (lf 12544308438262509879316) (lf 3359023)) (node (node (lf 30238650343447) (lf 7896026211044618059816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7674728341350577111096) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3449251))) (node (node (node (lf 13221666949) (lf 7822104113566684741648) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 13422362688) (lf 29140078338053) (lf 29140078338053)) (lf 1630403) (lf 62129856946257)) (node (node (lf 909820592747806859) (lf 92369177608216) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 15772000427) (lf 129751499767816) (lf 15772000427) (lf 15772000427)) (lf 13758980235) (lf 3326211)) (node (node (lf 114908697059469) (lf 7527028273677414498334) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 134151559610406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12618104422856248672278) (lf 3506497)) (node (node (lf 100615985488019) (lf 810742495222071340) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543145) (lf 8781695115361749106744) (lf 4362543145) (lf 4362543145)) (lf 7047274567) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 963880278936961096) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172896167502018) (lf 7852679253)) (node (node (lf 95118293049483) (lf 7527091320773662916632) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611185293) (lf 7674521152677973508110) (lf 11611185293) (lf 11611185293)) (lf 114912724033677) (lf 3162391)) (node (node (lf 1220629) (lf 6715425577628246376478) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 127556637229126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1558297154291384394) (lf 3391829)) (node (node (lf 31337759301641) (lf 954857686519414828) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 130855172161606) (lf 417835) (lf 417835)) (lf 15503777959) (lf 963859941058854942))) (node (node (node (lf 79791760533807327459983364) (lf 7822239221555506102288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 108860778528776) (lf 31338833174537) (lf 31338833174537)) (lf 44535120453701) (lf 974903)) (node (node (lf 7527046286980976582794) (lf 711654507326717980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 9076870019049658892302) (lf 16040452267) (lf 16040452267)) (lf 114912724066449) (lf 3490079)) (node (node (lf 99516071190661) (lf 112160789856286) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 91270471270436) (lf 135802505339063) (lf 135802505339063)) (lf 1818832) (lf 3195235)) (node (node (lf 1279072873654419468) (lf 117659421818926) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 12685058221) (lf 128108407095464) (lf 12080144436)))) (node (node (node (node (lf 2483101701) (lf 917571) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 12214337590) (lf 303139) (lf 303139)) (lf 105015575691422) (lf 1067481769849749676)) (node (node (lf 7379454313395251101828) (lf 6198817661073102192664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7305793433487435923464) (lf 128104447385737) (lf 128104447385737)) (lf 128106595131529) (lf 2007229)) (node (node (lf 783713206245908614) (lf 954848888547180572) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7717953587) (lf 101166076067876) (lf 7717953587) (lf 7717953587)) (lf 117112149942421) (lf 3391797)) (node (node (lf 47832447049751) (lf 954855485616947240) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 8560181064089500958776) (lf 35737953558553) (lf 35737953558553)) (lf 6778560549) (lf 3219847))) (node (node (node (lf 1006706695) (lf 6641530507245635469328) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 13690830912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734412161093) (lf 1657386792662171728)) (node (node (lf 42333143932939) (lf 94568200896536) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 8781713103371979554824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 59928820162573) (lf 3514795)) (node (node (lf 9731940489) (lf 6641602572536254922782) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 127555697705016) (lf 99517816152213) (lf 99517816152213)) (lf 135804653068487) (lf 3162439)) (node (node (lf 118208171532423) (lf 819749694476828716) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 9002902928456405270596) (lf 101717107974297) (lf 101717107974297)) (lf 7449927719) (lf 819744752580083736))) (node (node (node (lf 13355835527) (lf 7379472327789397770256) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 117661971955796) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 16443662549)) (node (node (lf 95117487743109) (lf 918817891968090136) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 114358739402766) (lf 15906218125) (lf 15906218125)) (lf 936861435992506508) (lf 3424537)) (node (node (lf 46731190542357) (lf 810734801861902366) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1704016) (lf 1499191) (lf 1499191)) (lf 14899888330) (lf 3359063)) (node (node (lf 1261038683667218440) (lf 7896017207143898185774) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548459) (lf 130855843250256) (lf 1548459) (lf 1548459)) (lf 57731139051561) (lf 11275624488))) (node (node (node (lf 79791760605869320014209028) (lf 954842291477413904) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 129751499767816) (lf 57728185999397) (lf 57728185999397)) (lf 44535120453641) (lf 135805189939383)) (node (node (lf 17043571204107) (lf 711654510547943452) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226767) (lf 1212436) (lf 12819226767) (lf 12819226767)) (lf 1728595) (lf 3309861)) (node (node (lf 117108525670533) (lf 7896161313535881281566) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 8781478931584518651940) (lf 100617327796375) (lf 100617327796375)) (lf 1990885) (lf 3178857)) (node (node (lf 103914386137229) (lf 819754092523339828) (lf 103914386137229) (lf 103914386137229)) (lf 1548461) (lf 15906726059) (lf 954863187500105782))))))
set_option maxRecDepth 524288 in
private def p23258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19242d785928d9310d462043938ee21b221c8c39107c20e4a677c7050d9b1e3c3664ced8016001c0e24ceb800e071a235c43708d51b663c186d886bb017c237435986ba0f741ac4ce98ade15da61cc0651871339e0d785730a9133960ba8528839b2cf40ec8afe8393073400881c899c70ea4670424b844e00c41254ce187760edc4674cdf95fe2cf40ea8b0c99bb052c0c24cdb89ea139238ac7890e2933662d9825299af147c2af4cd5815603c2669c3db19a315c410d4ccf86ee0dcc1f34ccd88320e2a665c14b038d33262bd857d0c5d08ee10f8023058608ea663c14b03151a2605580f48d0b1a142c38688998b05b41024cc382360ad405582e299830db43d487278f2e1c9a65fc6830d020e242a34cbd8ae215da65dc5050ca532e60558118996f08ac15a801a88c710bc2314cb5860218ba5f9cbf30d222ed2659c5cf0c5932c619183e68d1b1a345d64cab806e061a3d1cc3d0d891bf637e879f0d8d1d4665587508e7f1cfc3ce86c48eab1e8c3d287548eb31e5c3ac4caf8b8a17c2656c40708451e562f389a28d771aec3ca4445885a1112655c79d0e7d32a610f823a994f015404e4ca58b8a17ba651c64b0abd310e0a5818681f7086420e863081ef03dc00480fa96bb106c6214b2d8892137a585c40f032e0842352c6650cbe164a0c7c6750d4906260c4800b031d0296113802b0b620d2414e82508147029400380a2960f00dc22c40198a16006400885490a8e174c2374add8c0212ea56ac0af099a03d2239c06308e51b7e3cb86de88e710dc2a185d308e509b62d28456823f08a41bc829504d501060208043008a00fc01e811f15ba2c2c59682fb0452327c5ab826d0baa2d743478b39051a0de4133426d993e2d5c1148ca304da2ce41c4868f16b9047e0918041008600fc01e8437194a2b5458382fb0bae047c2398c3b0ae6106c10c4ca58246010c01f803d1662329c6528ae0994f0bec5704ca38452328a652cc3b0bae10dc08f81c108e5328e146837904d5328628e855e993f08a42e5829104d132762d185f099370cac1f34c9986460e3264bc5030abd32562d9803908b5324e3cf86fc992317246454c8f829a0f9a646c2f905e60f9a236c43708d9322e21b846e990b10dc6424c89802a073a643c5fb0c5932162eb846e990717541354c81845209b263fc14b038931f627a857698f70ff42154c7982fe05b400d4c7782d205e400d4c75886e11ca638c4370bae11ca61dc2290bae09b2391c4f509bd1b0636087229873175c135475f8f4a1d7a389c7a10e251d963b987648ec71aec3b1473d8e7a1dc437f4c318e421e5c373407989f213d42ba8c3900f229546388c3b1862220a61dca37101a086410d805b0236005425b80ab0abe0c4c30e8c671876138c32581c10a3a1432639c401040d31c6205841513c918fe35f863e98db171c2f74c378af61a0a2fbcb670d222cf22fac5f50af617da3c3c5870b1a18b2380c57b0afa18b2361c5cd0d051afe3d187a50f09060e0c184530a591af635e878680f330e427c84f50aea01e451b84e718ae248c6038401040e081435f86af0172133406c84d90abe1a8c3258521029e143400d88830d8603f402d8053025a1b4c35e873508520e5c1dc81ef11c91b0e10d840b139625cc1f68c370ada109c13181c30e5e1b0c3d186a90d5619b431086eb872a1b961f283068d7f03ac10346af845608b41f3407989ea01e451b45978b2e109203cc57509ea13e461c80790d5e29541f789a508160edc2f184270d731ccc35d87950d351abe1f783091396220c062840b1592109c266872f0e62157c36186b90f461b940fd854f0ac61aa452886750a06294a2cbcc090d5501e61f782e50caa319c6348c6d0b2e1a442148b3d062e1cdc14682a1052e1afc5988a7b164608842dc8043003e096c38086af0d8a1bec03c823b047a031419986eb03e931b65b3865518ce0c5c14882a318de2dbc2e385ef0afa15fc2d0862d0d460f741ef8c6d060d31be3468b3c98db1a04341838b0382070c29e811918d712dc2af4c6984de0c5a633c3ff0c3a1a8a632c5e30c81318e3458b6698c3014c04f80090231317e35e86d3025931763988c5b8f421b9262cc737025a1b5635f86d48e3f1e8438f4c57887210ec2af4c5586360cda629c5010a2d31462808536989f0c8c626c2b307ee0f9a468c3b9075a2342625c3f902e60812624c6c30ebe14da623c3c103dd31160bd81f0988706b410c4c418b5e117261fc6fb187b1e743804c3989f213d44418403146e30e420d841d14aa30ee4f88a250c4e19dc1d08c330d4d30e62018a55186210644b98c37944a15b461ac67707421aa4619cc09085130c608e863112e627c4319c1030c4e2b8a318c6310b0a18ca08ec11d001e047a617c7af08461ce63608738985b189c33b86a68eeb1abc3ba8578985710741894c2987820214613c1b103dd30963558c2385e21eac38cc7890e3130863138c1f8ada1aaa38bc7a50e2d30760a5801a9837140c2944c19848a0aa260bc409084e30561098c138e5e1bbe3d286ee98231eb437bc7730ded303e3678c0d8f4a1e8a605c42718131e8c3d2872e980f03bc602c3fd040d300e1f78427018a1cdc0fd8c018d7e1baa5ffc12d17fb1b943d086d0885705d4102442988560f342144bfb813207c25fcc4b509b92fde1cf84050851) (q (ReplayFast.packedGroup 6 0x1bb43ae4ddb8e721e6a6ecc6750d51375e2f186429bab09041aa4dd38a06151a071c0e318e5374632e8696944f19d433b8a269b9f31042704dcd82f60d5a6e5c5e30d293726313863f8c7e1aaa5aec57116b936b620e8dac9b8f105c3548dc59822084a6e1c5d308d537060ae81f89b7f16142f74dbd8a0614926ddc555098d36e60c082049b6f1aec3d44db58cf61aa26d9c677033a0db26d8c4110cee1aa23a7c74f098936be1f88561019e058c0fe4dad822633423a7c74f0dd136ae3b287ac9b53174c2374da78b6209326d2c4bb0abd368e62d86dc9b4314a42928d9f806e1e226cec1910cda0e3a4a6c94d019e23fa6cdc4fb0be93666031846c86df10641b783069997078c6654d978b4e00ac1274d958a421dba60ec05b1839344e2e1825a80f70534196404180b6344c0e7400180f601040004d938062093a6c1c5b31b051936326832c9b2300d42d8835104a1363e01984588a83150463a4d8d8b6600e422f4d8b815e10e26c4c7310849361e0a7843a9b0b16342be866a9b0700e422e4d818992157a03fc2fb00fd1e8601b87a09aff131c395c74f0e5535f61a382508b3b0cc42ce4d7b80c63242222c59f08891cfe2e4873e8b3b167411e4d79896a1812223c475088d09ae032826a9aef09bc2fa473f892a0d721b0c5d704d101162de8045003a04ac231873f00ed0136026836104b935d62d882509ae70c8c20c838e9ae305ec60d4d6f835205526b6c05503ce02826b5c5a7049d35a62ac857699ff14ec67f44478b3e32a439e84469acf16cc1284d65805a127404f4d638b66093a6b0c2d7049d357e02b828f01353576649823c9ab7016424c809e99e701646794d5987f208122dcc5b904f6096a699c14b1a66332a0d0c14903aa0682169c3e705a617fc6a74d5786460d4a6aac5d504d1354e1958cba8ea31d442314d518a46117a6a7c0ad057d35363808cae9a9716842f84d498b56117a6a3c371039535162e78c749a8705bc0aa4d4187b60e52358c6b1021134fe01685a508b534f620e82149a6b0a942fa4d2f88360852691c0af01e533ee192815499ef171c67d4cf590de0eb443e4cd986520552358c6cd0d6132fe293855d09bd31062ad85768df30a3c02b85d08aaf1be42ab47a58ae2085a3d0c5230d911e7e02c846c8f3b12dc05b46eb88321baa3cbc72f08491e3e2db84628f1b16642f444f38ea213ca3c4c5ab08b51e0e068801a8efb1c04652477b8f0e320a3bcc41b19a11dce1fc82068ba30bf42e8826888e3175c23847718b9211c23b7cc571a451db62ea8cbe84d70a3413545f78bee2db23b5c0271a691da60298d2e8eb7168467b473b886a3102346c68b0d19063e2b4818e847f087c11f423d843e08f212dc22104b5119621784648df31cec37c46ed8e761bb238dc7730e351cb63b9875a8dc31dcc37046b78e5a1ada259c77109651ad63b886b48e9f1e243a747458f121d12385c7890e151b4e3c486d28e431e5c39046478f42191a387c7a10e1d0f663d083d88e9b1e843a6471d8f4a1c72392c7a50e491c363c1870c8d671e3c35947538f1e1d4a190c79f06411ab63ce86ac8c8f1e3432345798efa15e23b3c77b0af11d263bc85788aaf1dbc2ab472b8ed6155a38ec7670aad1c6e3b685568e1f1da42ab44b38e9212ca1ecc72b07b10c8638d83208e1b1c7419042b18e1e0ac2359c70d0561001635980048d631ac400246ad8d5a001235ac6b500091ade35b8004960f173c2354add80a233d21aec43706b9166e1138cd88477166c11d443988722b72286c435160d09b621a826c857f08ac15f4269845209a225dc4390975094e113825284a3089c128424d844e0932127c227049d099e114826688b310d422c445f886a117a238c43708e10cb6116832c887710ec286445b886a116a22bc43508ad0e2603083889a2b174c68a411f80c2047a1c2c22b0709327e02e8c9e9877019461d4c95886a325269dc677108134e628185449a6f069400d4d35854204fc04d4d338216006a698c493191534be1508139013534b602c8c749a57173c6454c4d862a313418b4d29862e313e20c8c4e86f7015c149837a8e131cb43844d2785420f2a1b7c36f07cd320e2e686808eff19dc46c438984520e2464146d78dae1dfa135c22904d609a41b78c8c86f708a41bd47578f421d5a692cc5d0841348e651855f02a61432690c2df062d347e00a818c98e301946384d1d829e157a68dc22105d6096a223c42d088d0976110825c870b17fc1c24d19851a0de41e44d17815e157a29fc05f18e90dee2ea837a8a7314fc29c4d15886e018c2a1847088df10dc02c846e9a27005409047298f4a1ca41ec4d018b923402688c5850be1343e1fb835a9a1b0a940514d0b80520272684c6490d0533ce21b85c9093211ba61cc2291871117621a845c8daf1e7436b4345868a0cec1f34c9f85f6327a3a1ccf30e85341e268855e9a03169468045398a72157a1c2c2f505a202c415f438187020e141f347778f3e1ddc2bc4d058b8e17c2681c22904d517ce2e484910b4a17ca03fc0ab026a046a03ec5fb0c3d000603e800100fd340624885ee86f70dec1354cff8a82157a67ec2bb07cd33ee324868099f3172c67bc2910be133d611085c304b9047e2e5811e99e71dc4383454d8ab613722a5c54b0ab21532642c065190933c628185489883) (ReplayFast.packedGroup 6 0x3cbe37b87ad1ac53cb62b5841700fe067c77a4a7194e209e413b8a7c94e32ccc1418a709e571bb46294f2996d22dac31a8b669e4f15fc2f8433f867e0f9a792c27f1639104e2098f189e4701540e54f218016072a78fc0571aa9340e02b8d029e3b003c0794f1b80520d6278cc6271a6e30466088c1e9e2f15a46ea4f1580de0782789c66d03220e52788c56d16153c360ab8f0c9e1f01b45394f0d817207d21b5c36b0d4d3c2e1df8e769c8339947204f099dc63a2a783c6550d293c1612283529d6719a47594f03818e2ffa780c3e305c53bfe1f78e8a9dfb158c0fd4efb83663be6234854a9def358c77acc11042136766b18d9d04213bce2ae84e29de30edc2144ec3845a0bb2106c6ef0e2e08343944d378ada3b0a1b2c36505dd04be36a812e835706ac69b4eef80a6027a62fcc5f0de93bb60d28ddc9dd7304c108471583e207b402a809e87af0c64394436b87ae0b9c1b541178826084a08ac11702291ba638a86e89dd3112472b4ee7843602ac75f4ee582d605f400d4ee398ba109a770cc13084d3b7e20483b91cce3a3276ec4b71d7d3b6e1f283df06a9045608a801a9db3059c00d4ed7864e194a370c35506ae00d412743638dc21cda170c3f703020824170835885db0c9400d420d85da0d8c1064ed59cea0d6a36ac6d50e6d3b4e15c83069da300cc2564ecf840a3b241034ecd86320f941b58255060d35ae0188d6a9d97017c2544ec9805e03d2344c207040a00bc3444ec798ba10a2762c32707cd3b0e08182129d8315fc2bd86869ce339c41ad4ebf8432086c02d811a9d7b00cc22f4ebb802a072a327c64f0b253ae605c81309a5b12b469684a29d6f015c1334eb58892137215fc0b1057d3ace224852c9d630adc6bc4eaf8ad6084a756c40904253aae39c84269d53106c1f34ea7883a0c1a6b0c0311ac136e61fc8db89d4b067c2b582109d47157426e4ea181de082274cc3b5085139c61f282e29c8f0b8c1598314845f08bc1634dc98192394a6cac4151b91008e2ae8d948003008c000426b8bae09aa6fcc5af1c8d375620a8df89b8f15b46e34dc187e637026dac3f71ba9011623f80449a8f05446a3470d844a1c32190c22506410ac611182b08d67088c35944b3886212ca6cbc3f51cb9358e2b68e9880ff10446da405d80ba01fa689c0591ce109362d8824c888b00942224ccb80a2344a2a0c5cf0a812fce02a8cca97672fcc345868f176505361a1814c9aa316bc6a84d3f8072358a14fc29f1b2d11c624f8d3e80cb0194238459b8072166a74fc4010d46185c308855f0a12164a74ec4170dde30342b68e99042219b40c88548866b0cd41624e5d8aca397274dc565084a317472e4e99882e1aa274bc25f199936d62b48db49c5f15a420586751c5e3a3a74ac3ed0841391e72384569d27158c7224e8b8aca3a2a6f1c3fd1bc53a460728e3c9d1f0ee42144365981a1a9c1b287289d1b15ac0cc82109d17031c0fd464d80560a6465444cf899e157a0a6c14d0c9916e602185b89ce3125c7384d51806e3542744c0550296078c0e54e8799020c346814e85800e322a126c29704993a0e14b83569d0311242564e7f80b6048273ec2a31a0939ee26c84fc9ceb00c473a4e27807232a2688c5a11a22389a73cc121028d39de0da81ec9ceb16b4170824e8eb7172c3ad4e278b42187a654c2d91c4d30fe61f8ca89ce700bc0784e718282009c04f4e6f804e04fc0794e6d86060472735c56d042539a600381209ccf304c212436180ca0d82732c7150e69321e2b68deb18222c2a37fc5ab005a127437f45c58b8a321a731c5cb0be136fe2d08dbf0c3d38fe01a8e3e80fb16ac03e4e618b9a321a03ec4d500f91bfe26a845a8dfb1bf403a400184761bfc1c980009cbf1024212424d8692093272ec0cf03f516a62d585a90a491806300855e9cb702cc2af4e5998e600bc71841bf837206fc00d4e578a06149a71fc3511c7d395633086670b2519c633886570d2d394e03681309ca3106c2b981c10431393e2c3857b0cd5393625684a50b9231d20d6c41b035a0852725c573035e085a724c573035e0862723c5af0f4211740758208859715742ad8548858f0b2c1e882c69c8b0fd406281fa91a30fb420488d10845390e2fe84ba9c830fb470c4e3f8b62094a71ec175040538a61fc8e289c0715ac7014e3b84be0e4271cc1b303dd37463548db7075a374271bc67518a138d63d486a89c6703946394e3188020812717cc090d5138b60728202983f105c60f4c2188263082715c3f104620ec419c4e2982e60802713c5ad049d38960a78e238c9e10ea710c6971b6e1aa270fc06104cd0cd61eb83349c3b189c3534e1b8b6216b43514e19855a0b2270bc40108551e6e389871f0f3538561e983369c2702541e181f08f370b241eb83368d831b043cd4e1184c63332707c40b084538362058dd98ad23762705c40b0d5138266d585369c0f19dc34b47558a0219d428b87550d5138162b58c0d1c07105c6ec4e0180c607ba6ffc4f90aed37de06f8df69bfb0ea42114dfb84820d4a6fcc6270d5537de069801a9beb0c8c1ab4df389f2039c30e8dce9be3137c6f7c5ab08b91d76360875c9bdb19b40c883909bd715b46d84de9985e36c26f3c55d09c137962f186989bc73014102802f01ae059400d4de18b5e116a6efc72d0f31377628381548ddb))) (q (ReplayFast.packedGroup 6 0x404e25a84e0a023014c04e500f814e0bac0844d6b853635aa806c2d71a7d35ae16b8d6a847f009411f500b8aba14927c8c56f1ba53dfe0088f7e9b9b3e44214479986460efc6e647658eca1e62804c5c908d5401e1f583ad185d35e63088d78a00b185c33286a2a0071ce42144f4587fe3d1279dc5651e753ace0bd8eb29f270f047c94eed82d23bb22a0c0630a810fc600f8b20866b0fc419a47558ad21d523cdc3f10f3534ce02d8d329ba3102c6e85001882227827fbc3ef1fed3ffe551848315693ff61aa87a106a53fee1fa81fa9ff3003c00380f89fef34940fd4b7982ce2de27fac5af08bd3fce2048e8c822f040c08b4ff1883e0f9a542c00f000e03c226dc4db15090e261c485449fdf0af43024cbb997611626c4c40b1b113fb61fa81f89fd70fec35140f5802a002c07a4b7d829e061a331c50716f90c9e19386629fd3121c5e04fe59dca08127a3c0b91e7f0fbc0fd4ed99db22f1423d8bd29db312042438bba96f3142c5bc4ebd992a115c28685af06b13a6e2d2845c9ce30fec7a34d6f98263d7a6a1cc091c151cb63968736997700e473849198cee246260ac3f51d352e1e72883c897030fec72a86a291e7031c47940e181c2006a5bec3251a852de61928d6e96eb10242134b1f868e3f92331c66319752b7e79f8b1e95872f3c5ee848115612a666a88354951716ac22b4a858b563af2050c0291db20282541c02906b50a0e1418a83158e049453c4a83824e04a45324a6780b200ac04f428395be2b0c0958a668503032406288f884fb102460a427b84fa0a0c13d827505022a0a141c27d050609e4541427b950a09ec5ba427d95162a64138827d15052a665c3827315312a2e5be8b7904ee2a2a5bbcb8116ee09d41408a8e96ef2a2413d8b7697032e0455a8273172139c61fb8033006e39c27f3c32502ce05527f2cc95069214b2176c6af05da0f9a7f1c0e5040d04be09784289fc30e9c4394ebb801e3aea7efc1cd14e53f76008800703193f6e6cb8c5d1ebd30be2058c2f1bb13976067860f1cb93d9e7b387aa9f0f19747c34fd98a063a727ebc1b104c60e427eac42b0cd53f4e2d682529fa3166c12985ad09b93f3e074817104013d960048f649f9b002400381189f8b00ac04d464f98ae193c2af41ad9c6205947e281ac9f8f05c47e34f93834e3e4a7e5cc2f00fd33066db8698833f067c6604eb99d7231ca750c3fd1d4134de20a8d369f9315cc6784ac5817231ca125cac504962c7a19bc3eb066d3f1e07582029f8b396408a4fc387d6109a76ec55b1db93d5620b8f551bb13f06004801503153bde7188e5903150e3620c825f082e15b474b8ef707193efe1d58ec71b813ef61ff83e69f7716bc3354f8787e63e1c7c74fb9802a004408d452b8abe13442954c31986237027dbc02f0309165e20585969f6b162c2c7862c9f67005400580f29f6300540794f9587d63e527d7c3ef084d3c261f78f089f5b0eac6928dc09f0f058c7c34fab8a4206227d4c02701e53e9e0ce8cc086d719dc1b54f919f221cba7cac40b1f293e963978c0d1bb13e8e3778c0d1cd6307c07e8fa298b331642144fa38c420c1a7d0c6070caa1a8a7cfc66f0c8e3e763d38d628cb3196432d85789f37058c32e83369f3303f4600c41b1801397670c86e91cb93e5e12f86ea9ebb3d743734f95875a10927c9c3291d2d3306208867b198201fa7c8c6ef1cd53e3e1f9856302c607e2752c7a90d761a5a207c40f1d493e363368e0a9f1705441964d678072359a7c4c0b909c93e1e61883369f0b002c008809a9f07125c2a34f3f9e7e2cfa7bdc55b09bd3d4e7a9872e9d073a0c1ad4f219ef63c8407a4f8187da0b227bfc007030d1b861fd86e10d453df61ab803506a93dee007800701e93de62b6841704213dde1fd86690d4539ae20b8e6a9eeb015410a45b18b6200ac1a9444588ea11127b9cced01393dc62c385f08b9b16242e68ed300353dbe15c80d90f393db620284209ed702e40ab82089ed3112429346878baa1a1a7b3c6bd0c79371660f84170ada37122d8c3530b62093a65cc05319712a4654886aa837b140c2248524836f06f40db801a86cf10442b68d6306ce08427b2c007023539067208f5e9ec736ac2994f618a16157a782c3f902fa3c127afc3ed084d1bce3798f5d8dbe07727adc5690cf601fc280819d1c11364e2d88d9306a536762b684170dde30346ce45b186a616c41ab4ea986463aa27acc1571c611b861aa85ad0dc13d5e01481869eab1eb437b8e8c9ea730346b14f518dd20b221b2c4150e2e0d927a7cc5b0e621036205842686d71034606872506d61ca27a6c2ad058908762b9821c9e97109c62e8f349847189c20a8c231ba90bc620a862705e1076e37386df03b530062b981c104392a4660087ac95072a34541827f1521355679b8d55071d29c65388a73165209ec59f45538aa61d5c28b4f49869638c27a0c3f71c620d2c7a24bfd97fa04c26d1cda303c13cd62b18f409dfb0fbc77e4f1d9e6a009c78e4f479c620d2c3514f4598e60b7c3514f438ac60fbc7a0c15f03f13cfe13a8b289c2306c47084c2d881a30b279ec15f18a53bde33681911ded3c9e2e38f270d053cee06381f683bf077c3794f398cea371a77ac4170ada3bd460f4aa988f22aa279bc3230715077e36f81de9e6b009c04d4f33804e0272798cc0d0d4d) (q (ReplayFast.packedGroup 6 0x4264201822707d6010c3ea87ff0ada37a21b4cd430841089e3fa87cf0ada19dc6198e0a808720140068c4b0b22100435786a30c0e38c463980b90856417484c84030cba0fac62590b50b22162c34181570452089c5a28b5116e62c9c59b842503d207942cf85c10e622a0458783690f36010a3e4c34b078d1abe2c1859118963f5208cc3fb1d51005e2758f031dfd004e6048c2c801b3ed400980170246003408c822904561abc1838403100a1fcc3e483ef084e1cbc6068deb0fa11abe006880508161f241f784270e5e1bbc3e88d370fd900362b8857709ce0034115822d10121abc1ff8c6707ce1f24201841d083620141f784270e5e1cc46068c5b1dfe1fac4088c2d0ff11abe0918313210e107407e88050d5e0fa420584270e6a1b4c84a812c9013048c115822d044e1a7434f82e318560f9a006c1230b16160c006822b002608b400b80b901e203cc1ff88092176139c03c84f50bde322c76c83e70806201409886d30f921cd47d750bb8246003400b80f301e218741ff88091027204c2bb50b996922aa45b048138ab615d426e48098246003400b80f30172162c2c1822b002608b426b90b90ade0f9c4028c750806204c22485ef20522022409c7c907de109c3988c5b03f6158c40950b98246003400b80f309ae15da84ec677145d2ca6718857102460b942c78017213a0c4c6038f450976157c0118b6b05ca048c00980170236392c71885712132106c2c785830b220c4c6038f450976157c290866b1e822b8411482eb100a1efc59450b7820609f212bc2570616100c07187c9100a0fbc213872f181a1fb440e8c210fa132d60f38548966b0fbc2b281f890471f643e18e8d1045095e185830f0b1e162c65a87df103a106c11487ed0ff6189c12b8b348f7f0ee41d087bea16b0eb41d087f4a11b0ef484650b389f2373a858c571043142be1f78c2e8faf37643eb50ad8cee1efa855c3f705c53ade1f78eb6a1530ab431383649bb71a5c6ed8428a14f10946ed8698a14b13ec2bb50a3893a14b2850c72f1fb315bc7ec509f981232b284ec5710026005c3d28219083a046a3f9c123045208ac00980171f6a046418384190ff51ee63dc81030fe5426e0c88f789f5b0fcc7d64c0f981e04c284cc22b045a10041f350938246003400b9095159203c42009092a12f3e8c39750958fc6031405c8c730f9109f613e8428a1271abc20c83129adf10246b78210a1230f6c1c54d718cd235c2847c5c90a7d423612f8c98a117003c00380f29ccf399c108507d801e001c83e50898aca031c7fb4ee188123b8408b5087883a3342842c40907de302a6bcc2bb1af10b8633482e11eed420e6038312886b107421a508187720fb4617507f8cba1d5283ec5710356043c10b45178cba145a83dc40b07723764604905498af0fbc62b436383c20d8c21246d58daa04c221ac57119a210d410c46f38de608427a5c3ef1e953ade6928f349717158c0b18b8a987f0de475b4043803e09cc0218c3f04b941e62e386510b2541de0488087003541d610d83db040d41ce2b88401040a081c72c8cd1043202ac21a507182ba0eac76381f48bf7017c23640758bf6173c2c9401d807e007403a506f8ade34e2836c1a703620382835c03309b6117c834c5af0d4530762fe80af097510d621a8c1c9fcb10d47f24b81886a2e02761c4351d850bb621a82ec814310d40504ee5886a3b920dbc435036d06ae21a81aa835b10d40d64115886a04526f1c4351bc53a7e21a8e9e837f10d40df4c77886a31da72ac4351ca931e621a8c789bef10d46fb4d33886a34ca65bc435196d1a9621a86a48b2710d42c9401b886a006a3c7cc8b0b0a12ea279c47d09e61e3a698c13b1ddd1fc602c8d308fcf1ef43f38e2f0fe1419e0168458a0cb27dc3138a62a04340844f850638b8e1a02830c1411e653b8e014805503c60272584cee303f507de0af81f681c310d406a80e08f0710d406e878295f72c2453981d315f5417e82f88b3075a22ba82fc3b30772263a82ec4db1f761a8a675c00b19d537ee0f8837103d505ce0b98dfaa0b714c45aa4dfd87d637f282cc40b1ebd374633a8dd0a0af0fac1d58424a0ab0fbc707505387ea3cd2828c14318e5413e0f3854a953f11f42448a9ea09b102c1dc8ff6a09710247af504982be3cea72ec3f51cb92be62048fae83b3076457c50479e6a057c6d150458cee2dc2821c5631b1319746294c5783f2316c6c44b8b9f1e1bb428b4a7d887e2d22104c401041120361db8b3e8b1311ec53e4581874a095c5c54437876e30ba21acc57086e10d440684a5208616042c482a50be1410e4068435086e315c25150418636067a81fc56f0a8d40e620e8e48809b16fc026480d901a315c21b9039205140f62ba855ea077057c57f503988ea16242c085ee9553121c554503786460fdc6fd5035844608941ec5033883a08623a7c0c70e9d315e2ba8c56a0631b9c3ac85149da3009c768502f894217d2816c57b0b0a187a03ac12500e940ae0f38f228f3319a43cc502996ce2d7c23e8b54a04f179c2f0893c9bc3149c6f085288e77174c39d502589261e7a6becd7d0a511e3e025878ea04719d44d34d7d806a35f2810c62714a9403e0218125201d407e2bd8680a03b360c27a8d8c80af015c149809ea03710e42af50198b5e306a80bc15f1eba3cd280ac3a11ed9) (ReplayFast.packedGroup 6 0x2e4639870e8e9f130c2b6843108661c7439784090a6a13a43a78f5f084e1f841f780e30f891c4601680590139130e26187110f951d3e27484eb0f611c4663980b90fa61f5c20e841b097a14d438880e309fa32f2388c7ef0ffa1f9415686270c1e0fb470c83650e211c6e0b08362898714d438d84c30fa51cde0ab874e898735cc3db8535085e36b439b86310fde130c3138b5a898714d464283ef0aca12f42168431080e109c398874d09861f745a78b2b027a1fa61758ada8fbb181c09e8571042e334c0318d990a761a8c2af85af0f1e002422d4737885a10bc5a48b531a022d842f085e30fd21f7472e830f0fc11c6e274880a8e1f203c3e5856d0aca0fbc204843308621c6c39b84268a6b1c3c2c885348e1f207c3db85351bd613d42738807101e1c3c3e587d7083610743fe87ef1bdb30b41d08c329bd732f429a4de3889e395a6edc4491dd206f40ab869d1f1207d26d9c2a3054212b26bec40b15dd35ce275870e971719745c54cef8ac6057c8188f4299831a141164aef886610bc33a8dd90ad23d8a575c6ed1e6914d629a87d28e9f19a460d470f885a10c477f85650e9d089e11381ee8a6b1c3c575856d100e33a440d8535200e380c3e087f70f4e312c7598cef0f96158c40a470f8e1e203a575c70f09ea203a387caeb0ade1c3c85287b695d72bac2b6881b100e1f048038e030fee1e9c6258cef0aca1f2a575c70f0f6e13ec67487608e570ee482a470f8e56048c25e8d7d041610b4217881f19821f0438786310fde04743138aef15e2123c5754cc1900e15b420b8c171e120fac3e58c4b0fed1cae09184bd1afa15b420b842d086610c408187ef0e1e1f044038f090f9610042158c73102a02e42b0872b09891c3e40385578aae158440a85351d1e428440d45578ada105c21984310e3a1c3c2ab872f0f4e06440cb90570852358c3fe87f7072e19b46b94557886610c42ab4761903614d62178cc1086610c42b5870f0ec214d26bec80f103e13ac3db4d6d812e07aa2abc5570421330666087630f52380a29ac433085e066429a451b8ae6374a28cc5190aa2146a6a1c9f9020625f23f8c5d30fe134ce1dc8dda99c7338c82f4cef886210cc3874cc18aa2153c65dc6750a651afe1f7840c8c2318442c946418c821afc60f4c7f87420e9c1cd88ce98f305943c14187805e3ec40c34c778ae206dc10c42c389aa2a2a145c6bd0e161b4c2f1806d1ca60eec6eb82c305152ee65608bb904ee2e4a612c1cb1ad92c665eb85311631307615c80b6982700dc22e4bf78036061406b820697130acc18346e587c21b92408c0a31e1d003600688109703003483e4b7f801a41da5b9c00d20d901d60068074886b003421a4783801a1e0a070c00d01c11cee006873a8f7300343dc4b51801a2e02327c00d0c9d028600680a09617003477241b7801a06da0d5c00d035506b600681ac8b9b00342e64115801a045240ec00d1d3d06fe00681be9033003463b4805801a39523fdc00d18f11fb60068df68fc700346f147df801a34ca352c00d0d49164e00685928037003400d47d18aee156c74880e51be242ca12bc415184908b633c8b6e84570fe47f1400d801a2072114cb0b18262fda089cb7f153a09cc5c4400d900a3ed4006840b045a189c3f6830d06161f7c3f183b707da108c3978257045208ac0898ea684af3034114822b0fa2358c33b87fb08323e8a116c00d045608b440c82571f792066402840b0fc60fb4213872f181a307c6ec86a70fa2206433b8e510ff52d1633b8bf4966f0ab41784a81981a1bbc2b68a8104212ca633b8b6e964f19d45b74b0f981a3832554c6ef181a3de4540cded1ac529f620e8fbc9047075c53d481198ee31fa1c4cc3907110e0e33a8cc11bb10dfe1c1837f07cd1ab60a480470d591ac602380a70d6120262c6861e8fff156c2ac8b2d1e1a3da221cc0af099a10e23fcc4f509b91fd620086a28397002c00381ca8fe70bac8078cef19950a76052829d1af907de2b181f68fd7058c82147e789062aa2011c55900451f6611690788faf4264839479987f61e622cfc2a5205d08fe2cf823e8fab15b410744d389a630723e7c6151d611f361cd8ea48b9b17542e647c387c23b323dfcebb1e411ef62038e408f772a2c65d47b987f23f923dac3a71b65194e195865281df1004633861d01de3a846c88e468d5f141c293462f8652069c666459189f632f22c7c5651fed162e2748a7c801b00343da458398663082201c39906360cda113c3970851010e1f98e8a801b201400690990086089c20e84190f7e10a43978c0d08061fcc64387d088071eec8568d62844f0034113858b0b1e18bc59487ec844f2014021800d2132100c2c183b90d5e10a43978c0d044e19b46b18e1d0f99089e4028043001a426420185830772107c11482270b220e42357c1230fb215b43dc827c8b2310a439786ef03223de43e845838f861ef478c87ba844f00341138f49001a4264201880500860e5c2c185670ade1f9c214872f0dde30346ea88228b07089c2c185910cd6003484c8805083e0dd41cb8043080633c43f384290e5e1cd460686d318e615dc05c84e7025a040c3eb4227801a048c1134043801a100484c81230d5e010c20e82279e8a0c4a021c00d08021abc0219099083e3d148494043801a426420c8805001a312c85a84010856)))) (q (q (ReplayFast.packedGroup 6 0x3f40c8866d0cee28b4407cf97062d0cde2058c6712560fbc213872f0e6225ec3778c0d1c3a316c7bc8e6b1ac61884832819101fa19b433b8d79145a1bac13288050d4a28547c78a5e845f0cd4523888b018625fc495833713a603141f7840b084e300c39787310a9e303462d87131c1607d433b8157145a2d744769071045e285219bc3ef18ce1874334840b084e285439986df101e0fbc0ae90711bee02e419b497f9256297c356880f91da2d746f846ad8772100e7638f42867313d422484a4845f0fec7bb8323045d0cd652380c31356102c19a86ad180e25ec4e988ed07da3d7c6258e1714be1cbc3988e31142a1bbc38f815702ca0eb432e840306723de44078a2d1ae6064462346ad866a291c44580c308161ab4603831313a623b45298f5f189617843998a150d760eb44608e1712fd230632e869a866b291c4d580c3081610040e88c0711820ee439787310e6a1bbc6068db11c3a1c4c38f870b13a625ec31090651b9a3de46b18d7901fa06443368f6f0dd63e5c12a826304ca408c7458335142926ae0618817980e30aa117c6070d3a08ba19bc44919b5030e0618a62863b0f4c7c340c3948e222c06189ab14b5030e52d8a471116030c50c8e9111da312c70b8e3118e6055c05c84eb102e25ec50a8a5f0ada317c1f583ad1f2a197408080ff0b2e1cbc39887350c461894606871f0da61af46b18337067204c42ee866f063a007c3a44a19a0ca1efe3188b6a8187291c44587bf1d22102c4bd881701851efe0e88a4720ca18c451887d70f7e106c1e38a189463222c08e8d2c8f7f07443df8f4114330ee45a149ab88163c24495497f8bc23a44205897f143215b432083eb075a3e543108c73182e399c3978735017203f40c88c0d0da6358c098866d0cee01c45188f9713553a7e13186ea9d2310743eb40c38ada13ac1dc8e8f1b9a1cbc39a810101fe1bbc60686d30d7a3de43558d630bba064c31286230cde1d9c35a806b018604c2745c40106463024585880516a23b5410445198756058428c4b0987de2c22460cf5f08520ee44604e83877242da51ac32907292886074801a92230fbc1f58910846f08dc11c87488db3178c6eb8fa10d29068e0d186d900090aee18382bb0c3d0b26064860f0591182e30c86130b2517762ee860b0c851a1e33b8a208ca319dc51a4381870219443434e5d82ca081272ac5e10c8139261f981fa9c8300b40f849a794a617944d34e2b87fa3f3a259c4b30ecd1d2635a87668d671acc3a442d5859a0b541f3422f845e0d6a70ecc0d183e25ea6d8c6ef1b6225ea6fcc155003537de52983b91e291ab62768a52885b10b435646b1885a1ac232cc42d0cb1001621680048d6f10b435b4749885a1d223b3c42d0ecd1dde21687768af310b42bc4775885a1dd235ac42d0d6937c63428b6f0cee28b26f5c0fd03221e926eac3231d0536ee2f086989a5b34b44bd4db19e2228b2696cae3020627da62fcc5f1cd51b4625185d31a5904b66c7850d0405045e081812d0d9e1b44377874d1b76045a6bec1151edd35ce4e989a704622852615cc2b0fad345e6a783e699f710748438219034a0452660c207040a00bc63b47bf87f2081c6ac817d18ee1a243df87a498ef106c63b80ab19a11ba67ed860f019e365c1ea86e91f01145e0b08516997f102c6058dd498ab105c3778c0d06ce1ca2604c323077a0e325adcdb1181240525a9c30901dd0cd611882870d1638ac7b58334969f11347264b4981c2114c65f4aef95de164a0dbc2b9036d2cae04b844909ee12b2577c5091dad2b6e2038f08950305741d98c54903f0fac80a46979ebe1a5c397481b8b8e205640385f08f97135c24547c588021f2c6fc87c5041103ae0d980ea901f021c075cc7301b30364075801a90171e0c63948078b4616843fa47fda016137a0b6c16d1c611cb62158e3d07ba0f6c06e80d10e591f9604081ea82ff1f94725817102ca1c420b6c5730a0605b40bf87f71cb606fc00d84690a351fde2b98503042e41d468b81be8fdf0ab412b47e59c920f6c10247cb806e1e846f787f48f8b136c3fa451987d614623e0c5030cd2060429447b78a1606e40b58cfa8e8f069c0d887828e5b3bb438881ab04291c46087810b00351c3e20e811504291a5e540825f062d10ce33a84328a6b1fec101448b880241ac10480371aa2117c2d587f488670ecc34b443189f232f2217c4b50b2510b6403881f0866102c38785e1086210b421787cb07de33a4273848b1d561d1a219c40b15de206a218c431101e1c3c2198c071c6638c40ab85351896102c3e087e50f6e0ee41f687ee8a6b10b420587e50fee0fb41d685198cba108c3968518886710cc3e08d7d0e1e14d440d8ce90f8a1c443db47ef80de0d8a3f0c4f919d11f762b78cf08fa719a463347d19f8e1f423e2c43109f2203a388c1d10e211ec6235846d0af6001c22d476188b636f23a7c5470e97174c1ae443587fa301406b820501d210d2218c431103d1c46091842d085e01bc53d8b4b0e222d52387c5351015155e1af8cc0898b1a145b744c3a13a2dba218c4bd098610c42b0870f0866131407187c10fca20543b090a12095131626184bd0e1e10c42b08433098a104c3f785570f81131629a842d085e1ec42f08b4b16ce34045aa44339c2e2052218c4c30ada12f4216843308621c743a5874f098a) (q (ReplayFast.packedGroup 6 0x6fc07e87a484af20a44128cc11bda20b2033c80d01c6019c20988c880cf15b420583ff1052189c6108583197e3bd43d387ab072e0eb41d083d103221d5c38c882b105a0bbc12b824105c20c8c12a80fd06aa20dc1a9838b0caa1a742b0815702d60f8c62982e30186288403388e31caa20c2406c30f21260d0641a8adb113509de47788e706120c2c13b834111c11b663d487ab0d761af436c4341886a229c1ff82b308160d04214872f0dde30347bc8dd91ac60644061866d0cee1f7446c8c4f18050d061db8ce30742332213bc30b04ee33a40618341215a0c242f885c7164d0d0615983ff06120d048439099119e03f417d8b2f104d0d0644f85e316c213ac4179099101909de44b8341094242b41848e6305660ffc45b909904ed0d0644b857506160c241a04827904e224400b88b286830acc1ff9099216a0ffc35188b7056642646508341189e178c6708b3e86830ffc1599099116e0d0424b8c3914e10d061ff82b309523c74171802b1aea0d047de83011e5139867308c6396de318c5b650b58d3a17da650c3ff0d4632848358d239b1a0b8a650c3ff089e3ddc6508d751a46391a856c3ff0c32168c3514cc9909622c244bc89711ca13a485690930bc2189c27e8b6119922d8a856c30f0bea42862f08b66912f0c2418585f511c6225c2f084fd16c1227e44f8827112222cc84ec4171e1141de30c86a291bb15b465f489791ba225c83b8830a1330f2c42583c891c713a427588308f1b0acc20c878c919f13ac41a4895912a238c0b188ce918b12b42e484a4915b23141db88ac99c30ec4670509591b20e844705093918a102c8494fa19f422312849c8c510523c244494fc39ef23f0c735508d8c4e232283eca21180941e60c887dca0ef102c7844f5d9eba3702624c551189138261f68ede833b01fc0ce8e08a0e71ea43b18c50a0e31b8c3af8c509ebb05747ae4fcf9f9e2472836c13518e52c2e1de8f3681d3002400380e91615418e15c884a836f06dc754505f84be0c1a0c5cc8f0315417603f8e098cf6382229bc6790a6d410e1be8b269637067458d4cc79cb2331c718502f8d0a2c9a065c0cb0d6140562f18286a01f238445f88ef20031ba444d471d89fe1c727f7c5fd0c3d3d867b08ef69c1f097c1544cb1872e383a425c4191961033e41c80cf10953f96086811100353f8e3118578875f417c1d78ce09fc33d8400d48f3819223ca612cc25097533266648ca49fb721146cb88609e07031c0648908984b180c1f34b33806e2cca044ccb71e05019e04480669503079c612434d87e62a0219fc34d067d05ce1e1817281d706a407545578a5e155a3fcc4490ff130fe1498c3e9fab10648464e678812399a4aac407081225523fbc39f0fed3f3e6cb89c68e93110c22087489f87052435842b7856a0adc25d4f6d8bc6267272dc4071ebd1fde1f78f6c8f6f057c505453587da32b209bc5730a061edc72d810f026e14d23dbc5730fee037483a417d8ae61edc0be80dd01a21c44100c1bf042d05f62b987b702fa1c4483a417d87f205f41004c7f89a631fa7dac88d0c4e219a7d8c62714913e861d088c29f1312e47f74b0b96160822018c253006a00c41044df1804e37c27c3c5c90a892fa65d98be89edf079c5bb4f6b805a117a792c65315be026a665c7431995170e792854a88cb170c2324f69820203fc35a4da58c2636927b1ce4f0be13d2623385c70a953d0625584a50b4a32ba721c0b31c8530de2bf8c369e4b14243414f218a062b7c329809c9e33149c332845a99db0ad405b4b338f121e843514adf805a00a4293465380aa01646e942798a1209e2130cc851b520e42033c46904c2019a13cc67d0ca50716676908b1f620712138cadf04e209e47924271964a09c45994f15805a3fd2597cb61167609e459741cd839a29ea13bcb3d14f609dc5984f0f95fe2db42888b4a9e1b040c4534f038036288405b4b5796ae25a2776c4a3005a12aa774c5d30b8e12aa3ddc4570b5e1eea772c60516a13b661a48e4699cf17242a548f1861223c218ec845111221bc7c78c5b0e6233d418e8fc296af040c4f44b4d8a9215140d98d2a8e9f06bc2b9874f19cd29f61598a7c94ef394448a4589969a29dc23c858894ef2d5c2438a76969b2d1c5a6848114e93b5e016803703d5387670e80db00353b367668ae09dab360c6f782e29d9b04945644ec7895612942d2845e9d7710247e14eb38af6117a758c3b91fc13aae1e388cd16793a9e3098c7f9b0a1fd24ffc0b3097523364668c7f13fd233663f88cc8377070c0dd801a919b0ee41d688cc93ff23541d989fe9d4b15ec2e3845f0951186e19183948c2b186c30a85929c3b387400d4ea188ce17ac2514e8f996e3ef2745c40b082a40026fbc0d71bed38e66b38d750a491e3e3c7855e9c3b32dc3ce4df781d206fa6f8c029041136c615b82e29af300542858da4968706cc5a14a2181ae2882696c1b30a8e01640f54c038566106477b878d86523ef236bc7391d1e229a0dcc6d70f1904562b9841d043608640dc8114968706a400d4a3180362dfc71c4a1988d2151a4d5c05f003505ce1fe817292ff0cac831480987ce0cde0a6807b0fea0cd62bf8808845f0044003818a8187298c52380c311160cd4117840b066e0c4c49583ef13a6109c601897b0e5e153c3778c0d1c3a084c1088e0b0c42) (ReplayFast.packedGroup 6 0x155e35a84170f22104c4f3855713d51e46521855714951ad643f88510d6a21ea219c4330f221e4c606871f1c2a1aa2124c78d04911ac611186b09aa71a946a94d4182c22bfa259c66f0965349683285969a471bdc3d68dd884930fdc1df906318b20c8c6ab8e1104910e061c086e49a3b172c1c849198cea24625ffcbff1c91340e02a81c699c70ecc21647b7912a33843db421588da366402f821499c305740b0891e99ab225c76b4cc9834e3362655cfb113d132860d781ea991306ac73f4c658a522ccc2924c59877e2af2417cd8f105d23061d988c085df101c177419d8ad20672005c0070015315e2b18f3c98ab15a471b438187ca0e025a4c5d31d49002e0058b488fa313e43e84c27894a423c256495196fe309c00d4729918a17c425642b18dde105c73582b10e51068e0d1895098a73f740f78c478296073a3f2c1b5188d1e0e3de87470fca1e0a624c3c11c1d300e702872e9797052c0c647bd834e1ef25c5cdd9148d2d862fa8b66965b34740c64899889e14b46d3803a90133f3c51f474f9de6149a2b9cb2d09ca1a74805421d8a0615cc0d7854719e2174c64b84b50d4a06f4292874f099e08741ed86a28e1f20fc803884284670e6c33c8dba821f392c087810b103206bc6b68503046506b60d681a59f8e1c3c0d28d7d03551c3e20e870f0432059472e8559113106b620e8e31035a100476782b910112cbe817888a96530f0471d4b15a00e243a20ac41520fd2c4e44b8ff9191203e2456ce5b1cca22b24a3c1031e7123ce1918e968197052406542b19ed20ac2140c8f30502251a584c80d10b52af61918e1120c6059a541c9010742240a538c2650c35236e46586851652236a537c3f51ea23fea510c2b9021a12dc06a80b691d330e468185d50a95239e1fa901691c7232c06148df88fe2f4a46bcabd14de14c455548cf80562a0a122c2451e35232e297902e918f2c542988bce916b22d44ce45eb8bd617b42c948c3979614c458945c38b86151a3cec2b90f391bb6376883483b30764537471981161c620d1c62712f902f61fa8ffb017a07e401081a2917b0efc0da867f0722175c2a548bb8e1215e2343c6750d0d22e61d38e06916b0ee484a48af8d0a22bc5b748b38d0a22c65b786770cea28b2457c6750ca122b61f68f4c905320a40bb8829035e022c0f548ab87da2422452c02719a90f5e1eb8d9c9147022c0f48df8885f13942708451085d227e1ee8d4091330f740aa48978016001c0e7489385460f2a448cfff156120de01b845a811b00247344083811a020c00d4833829632aa418c007030920be5458d22856f0adc2af482d83de0d2c0f547ed83621fb2415c1a70c551fb60d387ec8d831c7436088c09053392c5bc8710904f057c2b18f2a904b0ee4617480d87422032407c3b91829203633b875c8ecf19cc3b347eb87ba42423dec32902d237723aecf5320a908062b98200885b05740ee842d1eb91c3633f8394866b0cd434146b5882e155a315c095188d177e7268063094913de1dd85e3070510b662486da87530e946f24365896a1a92182c09709ee051a175c7eb0eba1c720d1c15b03450ba61f3830507290a161f683648063100470d803084af15947d642338e9e392a0cfc19f079e084e2058fca819b159458440bf87de102c82a8731206a1ef203bc3ef046500161f7856d0816109c7a7872f0e621cd412b8b350dde303438580bf019a3de41098c1f1ac60524023842d0c5618a417482eb0d6a001436283d918aa19143b3870d046a0ea414382850bbe01da3dec56d07de159420590551fee399c62b872f019a052437786b104251c761f98f9a8e33020400d416782ce05dc00d44bf8bc612fa112c5011715088e11182250e511bb678688c886db1fac3768dae8493092400d436b86d61cba178c3a1185a1ebc39c87ab0e321ea43938677195a0f441e782f11bd60db21b2c3651c311b2e07c81468aaf158483f453598420fac1d6909e86cb399429a434191b219ec47642e18ada1c7474e42af87be0ae4767427788163e947af42339f1e0ea4692410986460d6a033c06711de23840848233118e22f41f684071cb61cbc38b8c0d055a189c1b28dd918422cdc46b88e91f322292119c8bf200204243078c7301721ef4464410991c209dc47381091d22229c45f840b1ebe1cbc3778c0d1ef239ac60f8d63032203f4310866d0cee203c46c41099d22100463988a7081604247af8f9508523bc445c83a11156302445d41098172048c172872f0e621bbc60687131ef239ac60f8d63008e188c312866f0cee22fc3078f81058e088c15582af02121b2c3bb823304720c34458884b115d09de80788e684af159479f406791de019c13b825701c60c5212bc8e100ce09dc17088b5118e226477883b707de1cbc2c18c2f181a095a170c89705c20d0420385570f5e1ce42138ef107de22422abc4071bb213ec67488ec897f18f425f8c64871713ec67442e19126424c45683ef185e13ec67488ca80cf23bc13b83ff00ce237c46382e101c620cc20988a5198237b446b42e191be101c44c83ef084e1cbc6068c211e2e095e61688a511d2394446b406784ee23841ff880d01c6019c12b84eb05c2155c1ff83a10715155e1ff84290e5e3034616838b914e330446c42e181c60ffc4518cc111863e846028e590aae02e406b80c318b2))) (q (ReplayFast.packedGroup 6 0x178c0008999132a05f620382f080030c3c2f08dad2042178c5ae8631026e392c3428cbd028602540e88b6f0d161a3c55c8ad317de2ec434e824d17da00045c14137827a32f2087c1ad146d01fe03f810f0b2204dc6d688c908160ee44fb838313e104de728823300fe05f409b87e100cd04de6d68e5113c636b4674843108160e644fa8dad026e242a1cccdad04161fdc3988c5b13ea1b6412b8b350e6e27720bec07f1b5a23240be810f1b5a0e642c58e510816278c1cf8eb7121505f61cc858b0a1e01fc0be85711c663bdc7b08c7318fe35e22c5cdad13ed0e66087839900fe36b44648dad04161b64719907b12150e66087807f097a019c2808dad033a278c20d907b0fae242a119cdad13c219dc2b885770c6232ac27d8bf113ca244c0bfc5e117cd043e6d689e880ff2d746d689e31b5a01fc4f4810f13ee05fc414890b13ba0e6418d859113e21784360410f9b5a27a45ae867b0ca21ea435d85910b1627c203fcdad0b2226ec4fa8b5d1b5a043c34289e30bc227dc33b8beb0bea025403f8dbb04660e5c62289dc937716446d689f08f2319b43108f9685ef10642b684091312302412f89b907d60eac82b87911cce1cbc17b8191181a3e347cb407f9b6e01fa1c1c5e10705264e2b490731c15261655e8df492ff36ac62a41df8ada105c0ef821091e70ef4479481b90363a7a4b5cc591aad257e7b3818e83b3076458842ed9096225c176495d829a361468b4247848e2bba4adc03708bd228e0f388a28877127c016845c85a71fd420082d318e50e3e7f58f770edd09a61fd8ea9083615c4191858d0b0a17fc30186811fd63ddc2af876f08760e3c30d8011077a09a24abc4190cfe29c23c1ce3d02ea1e0a499c66d20f1244e61b8c6c922305ec448c6690a5121fe3348c64902b014c76547e3815604cc7d447cb989602123cdc56f18f91e560a3830d1cfd1d9633c8c510eca0ea23c5cfdb110d1b664f98dad12ed1ad66cc846d0f3e3f740f546519e2e01fc4f144c3935201dc53041ad8c9e06b45ae8dad0c62130a0d6c64f035a2854495897b075a4154397865120aa1cd4385872f101a1d7451686ef1cd603f47bc819107da15b42cb86210cda0b0431586eb04aa298c346d0231ae64052328cc0d20ca307a327c2770359136682d8b6e835b06b426c864f0ca21a344ae89110ada32fc18589de8d1b193c328830b121e27741f78569197d19464898a1b12be19d43ae83b7061e264a327c40b16ba0c2c2c8864f1406286c17889de8c9f102c33a8dd90f521aec50b8a0d1402162e1d08dba89b313641f583ad200e25ec2b6830b1a491366185863116ba401c261d0650986102c51682f113ed130e342865117e106b60d689ba8737112475a869d0a4906b680389d281d70e6c5f440859c6203ac63981a502ca06b406c8085062d0e6e32a868d17662faa0d6c031018603ac0d684fd19d106b60d28099062d03ae01880c30ade33a40d28c731cb22b542af8509017238c40ab8e170802139c0d680eb0bb6201c33586a30c0e1364688902d0fca1a0c1cd84c3075a0e84500439b8db2287c1cd8a08835b06940d6831281d703ac20086b50d4631cc01880c31cf633a2075cc730802069401880c319d21ad435186071c6203ac1cb8e5915aa02e40ab8e1709ce162c29c864f0db22db43ca84c38986190c801878a8f2b1a2c5b746d9948a282432e8a1f1412271c4b486770f363e7235ac0eb1c2e31cc01880c30ade33a40d28e5915aa157c284869d1c9e361432786830c5a3ca4261464f87820c5a075c031018633a40f7864f01d613f2327cc731cb238c40b28a31015e385c0f78cff0b1712ac3e584a88a83135c6c7442b912210ac5ee8485178910ae2448fe8882b17843ca41a58062030c3f183fd1c56301c2158c0519d215bc8358ea7001e00c406184fd09763bec2348087169212a4403864e8063312c36c858b180e10540d286b51c2e31cc0188815127e0fb461783a1076e255c2a08932902b162c60386d9006231cc70b86b50a5e19d47018b6f0f5e1a1439c854120963bc44c246d98d6a28222c5c6d90d6a385c3e284fd1426284450b858b14191b6640a852f205e00c46398e170db120563f18c7b091621fc04384a5118a12b403188151b6607ba43fcc7b180a035c75384bb0fc60044297857510fd251e63882a8926b15c467d46b58cea14bc35a84c48f23102484b84268d6b401c70b86b518e600c436cc3170a8310542978f930782150406c80851c223f5c4bf8c488a83105412f8f931c62100420c8b5d0a5e1a241578ecf09160c1c64d80af190610ec2af8b290a8215d45f98701094a329462446b596ba10541fe87e3180e08140ab86b50db225bc20b87908db30c241fe820502ae301c36c896b12ce24d433a865d0ac20ec46e58ddf1b111b6618483fd180e251c520899f09d619d470183b10db1251e32e856b0a5e10641fe82b319363d1472786811fae0e5c33a84171c410b1e064860f058d1a5e2058696882b105462589dd06261f8c4a38571180a035c0088c7b180e14bc6258ea713d5251e5218c4b082a251c4ad4a43989621bc20ad083082a0c4c718816518e6385c2978571065e3a9c06b89eb897621fe2af843b0c963d1243dc5691ba1155e2b58ee0882b401c8418e171c62055c20a407b80f63fc220ac55712ce25ac4a785610829) (q (ReplayFast.packedGroup 6 0x11643c48c950aea05a40e68feb079505a628f8cdd056e42aa0a9c03719d607340a987bb0795054e60d83cb0d3a3dda085c0010ae232f40a1813d09f213ec668821719a632541f180a1083620bc3c480090396140c6d240d3800237cc03340a187b63c0203dc07b21721f9c54f404f8c7618d45b1403b9b1a0d6c2d5895a80171a14327400595fe29ec0e98b0c800300ec1fb8005000213ec620800b01420c2c6f98ce90c62013c83582cf05be2314772404f9be613ec0a38153011a117c7fa907680770014071800100160284187838b00760f1462981f080770c2c050800b0002038c1c584fb07fe37cc01d81eb1fba393483580371a3e0b5201dcdf307fe13ec0d887ed05aa393400482b51b1a117c30c82e2800b1644000c00b01420c3c185800101a629740028a3d1496268c21f85f5082a2f146c184590a1a115c5bb80071dae07c42bd83791d0d001600581690616028400080d30f760014187804f170211b42fa85890075013e085800b0616028400080d3000a29744aa817b009d042e002800101c6042a069c43101a500160b4800101c6002c050830f0616048c414856f1bfe29743dd800502fe2494483843f0bea179c5e2417f824620a42b78dff14ba00144aa817b12ea10fc31881a30bea409c5e6417b87de109c39787310dde316c59a8157213607aa002c1d1135a26044fd8821000a24ba0b4c30f0616002c00080e3035a04dc50b892d12aa130a000c17b061600040b4830f0c62068c2fa817e82f705ec0b481fd09d239520bdc62703fa05ec18580e3061e048c4c6890b076e02fa0fec30b0142002c00080d30356079631389f283570c2c3df417b861627a47d8816906160284005800101a60e0c187899d0bca19020b4c00101420c2c4b98a37081240842b686ab1dea1ebc0c88739044d034e27c80e71b9e144c0a3808d1bdd01ee85c807b090a11dc556407b954a11fc5de403b8426295a005cdf3001605d40bd807b035a05e40b4803b03ca06ac0698157061627a40d68a491f6228fc504891d12d20fcc2b28c1f0f4e1eac62d86bd097e07f20d5c7110f49034e005817b02ea0c3c03d81ad133901ee005803b03ca05ec187856f0a0615241e2837306ee0adc7de403b801605ec0ba817901420c3c18581ef00f606b46748503035e06cc0da84f909f6099c2fa8e3904f600ec4d2407b814207bc187830b00f62d7409b824d1c3e1a1c34289a313da1604511407b80160c2c18780a103de37cc1ff803b146e13ec674807b0bb642b473185f11dd2231429186a30c0e267431880d3149a19d46558bb881a7291c655895e80f712ac25684730a4603aa01dc3ff02d205e40bd84750bea2ccc2c48d9900c606d46de8cb70cbe01ea005c00b00760284187830b059a0b6c06982cf03e207ac0d587ed214a1564294841f07ce0cf41e242cd801600ec050830b0b2213ec0f881eb19d2051c6448041056a37ec1ba8fbc82a7309c0a3403b81420c2c004800701be13ec16a400b81420c3c1858153000e037c0f881eb00160ffc2fa8631059a00ec22a843706a6099c1e28d710d0a3ddc23683270bb2182a1a9c379036a0df423685d906a510de1ff86131b610d4e6a98592859b2c7c16683c506e20dd41f342d5997a39e2005c4f90015054e050830f061617d40f881eb1be618c46f085590aba054c28285030aee36640a1813d19da006c0d880610d0a0f142ec860b1eed0286040808b012e051409f813907fe02842bb8c411be615646768c6510323c62050c14519d2038c05081ad0a65028621b867907fe051409c813f012e022c040830f061615dc620855919da1c6476180a11fce069c1a9841f05a910de09c813f028a10dc6208cec8a670c3c04b85f5028a038c04b8ce90a661ad48144679828a32f2327c68716dd16de6f786c90d4514ce48d8a391476089450245139ef637fa21bc08b01023b0c0a28d691145042e490810b1261013e0278982821738bc21b810b1c66019a21bc437042624b4396897c886f084c297820b1c2e193c3cc817b12223ddc33485590a5a15dc8528dff0dfe1e2444b81ea842719e4109892c83430fbc0d04213809e06e61f784090343302c6ec410b9c5e2272027c21312fa2d740278a33074219e4857892e809f19e4496897d0426102c33c852f0c9e013c0c8897f1bb1013e2b88b812162085c1f083db0216059c1f78563086e013c4d4865507860d5a027c40b1bb21ea43b18c550ad2140433a8533009e1aec3d387570eaa3884289869307420edc0d085b708f206e2109c679042622a483d88fe8427048c477907b042519e65308e2f045621ec50b422b989608ac033458b942e058449742138426106c3eb892c8427162c517892d073e22340e880e30cf2275c1f682128cf319e429786851b720f1c5da458b8cea264c7ad8191145e10b620d90b086d3102c1b443d1985e222a1ccc42d0a9e3d72000c233049a01fc0008627170236b43188b5d073232042e58be687332e0409b846d0ae215dc6d6863108622f9c5eb859f027a050c2fa8ab919a6081c151847b035a07c41cc817b1d790e665c687e91791093609b824c870713a451f424d9b5a18c403f8fb116ba1a14523867517e108ce51b824d00fe101c119424d946e106c66880fd1ca201fc529856918460f4465f423385e2289209bc1371c9500065ae807f0bc2) (ReplayFast.packedGroup 6 0x3d7c3978c0d0dde08cc3e5856d082623947888ead0422358c60f89f103022892178c2331105060607e81910f2105ce119818102e6248c1c1888282e7289420581731d220bc44f8417382e625ca0c0c173046606040338e2f01860f54728885287ab05cc1c18923080233044b941818466102c3e58b5d1246214c784897082e708cc2b68357144a060416484130b0632fc29a886b07720fbc1f6832300ce248c0b9885e8593219416489ee83030c240c043578466321c406843f00cd06062b6840b0832302412f835703021cbc3778c0d1f4608446b183e51e250d5e1198397075a1a5c4dc4353901a2892119c2330002272a119c40b1ebe1cbc6068dd9046613e46748a528467295411986e9149d08ce20583571ebe1cbc6068923046608ac6ec88e506a6294a1abc357124508ce119892286af038c4e5423384ce038c52a823307aa0d5c4a243d587da20945294359874e19dc45c8e210f26153c2a94353810a099e8288ce88303397c7ca83ed1371043e0c08455097a105c1a98359065e099c0718923021e019c7aa82571475043e0c0845506a60d64197826701c6043a1acc45503020d4c25e8359140a28ec7aa8f2d00ce1e64512435988aa0604261892306a6048c25e880d144a0d643cc806720f60ee405f8a5686b3248c1f781ad06b2019a1a9c4bd0ade140c74e86e30e5e0d4c1ea84bf1246130e0718db9137112fe25e880d0e562cd482a8a2500ce055c1cb8e7687ab271450283ff10fd0d4e281856f1d3a1cbc75d80011389099e4e289b9200e27320c0c4bd0302289433b8f2d1ac6030c3d6856f0a061bdc7bc81910fba151c61b85d31a12099a0c0c45508e21cbc1a981811f2a21e42098a3c830311c439786e3097a0f5442f886b10f23bc442e817f02ae060459a892287ab15b40818dc70cda19d406187dd036a019c7418a3686a71154238872f07aa2794432835313623aec778892313b6262c0c0817e87ab1154238872f097e0f545028c4f13890f5677883d51812313c4c444bf88e21cbc25f8f9510f112fe22a84710e5e3e544e284710dc6010c49184bd0f96019c3978f9505660c244cc83fd0762426440844718ada105c3778c0d1ef21aa470181910cda1f74061445588e21bc43d3845488e311c4377872f18b6365c4918db91c2e234451b447188aa1ebc39c9059146d11567bc8191082e358c6ec866d0fba294a21fc7cb124510566278a2487ab276c4c8830913710e0e20583ef03e60d86213873118b6248c77f8a4e86b33b7c50743579eaa27320edc15f03b63cd2067c281019e215217bc00500cd0b2620481231e12248c3e58067077210a439786ef1ef20d5c2048f091246048c3e58067077210a439786ef1ef239ac07e8413080227c41378197144a0c2416482f686af13ac1dc84290e6a1af42ee86d30e5e303437784091e12248c0c9835700da01ac3ed856d1cd6382c60f86230cde3da43b3435789d63ae2164c56d09d6102409182c107da183c8258697182e18fc39880fd0c421c4c1b782ab05910d4e56d89f0841b10241d0820d0f2d0cf66c18ffc864f038c0d2cc4b03490c961ea8a6e823f047c1bc828d0ade35a41c4430f88b6406422c411f98e2047c19284ab061e0de451384c4864b0de40f38293205630fc0e48dad1f090c3e08f837908ea042c1498a808617080c1028f3300a6334a114c56d04510b7605a83e685ab30c41a642cd859a019a153c2a70be9054e04088a282172b0c085815315550b3e2bf901e859b06240e641fd8d4a07f2133c1fd0ec109362df8d1a844f1edc670890c83fb36f401b8c1a83cb285c0ae858a83a7115c54590688397185c30841ab8c0e18d478387f482ff0ef481b40bf8b0602fa0bdc5f1118a17d20b4d08d11dd013e027892c82a711f455a40d3807e1d44069410b8912237a069c47f09e1013e4aa83ef08421cc462d8f4314c1000602780010616034c0d581a319560ee4214872f0dde3fcc6749064809f0c2c18780d3009e06ac0a2814309f213ec2fa90210b120d84046810b16ee01cc16c8a7514ca130453f410ba14226a2000c30b061e000406981ab197a04f46688cab08360f241dc8b3c81bf11cc593408d83ca2972041c2dd07cd013e0a985770216034c185856f0c62013c1cb8b6b0346419420b8e8d0dde1cbc2148caa809f020c18586310ade013c0a9810b01a6038c0468b6b034641940cc8b0c811b00dc00081c910661f7c66e8523028e0fdc19182d706a9020e6f9804f1aa211c409f8153188204e4676856f02162fcc000830f07fe1a8c59985ab01063dac33183cb0bed013e0a98d6901a60004187830b0246023409c802d01be37cc1e583af08e215dc2b78631204a0ffc0b4869d009e2d020b4c5291a921a8a084cdef2165013e59d8b3f15b22ce402784f281bf037c1fb808d027e054c620813919da37cc0b4835906ae3254192808281bf02340a98001061e37cc1e480df021205a63348f1481bf05ec6c6408d8216054c06981cd06160c3c000816902f637cc1e48d8d01be04240a3808d1fe905ee2bb8559112105a61e581cc81cf0ee44ce40df81ce037c16b8ff502130fdc084415389f213ec64a8143028a034c071800102a6001401b850d1b3e147c22d857d0aea0adc17183f70abe061400a84ba82a713e427d8143028a042c06980e300020c3c0a9845b0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0xa760a4819f061e1e7c01681e70dfe34c40a284fd00ae030c21984d7097e156418b877b062200b4159830707b610640508ed51d820a72219c30f0292067c3cf81e71aca13f40618011099212fc2198e230abd10ce0a4830f09fa13242af851d0a910c3e18781490be90c3e0cf81490f3e056a0cfc1490ade07a46748433005a067c07084d71aca194c696845d203a14242bd830f062d10ce67481450ade05242fa815b1b5232d46748d1309fa3bcc34e854882b7056c5b343339696120c5af430f87fe182c723419f805a0c3a0adcb5508f22d2a0a4c153066624740a9809702b6030c0f48091033e0ccc21981e7029212842f089048293030c2b5839704fa10a43978c0d0292382a219c397124210a4587872e86670ccc04b815b0866030a2f0c5e316cd052633684bf16be126418b812716ce2b2431d81488667292404b815b018619d45b782cf1a0a3db45b34251892e124c24c86d0833f030c0cf8433082e216c44680c3072e3cb443983bf10d219d42f18dd916de1ea416786bb04a234146e58b2506662c02219c397215d067e1cb8843033e21041df870e82b7054c0f3839702b610cc67484970a9619b448e8c331ac510ce3cd8069086633a427384970a9619b451f80c7181e358a219c56f20aa1cbc6068e9d1ac635a433685e482b7025c43e809703ce07a404385e11112102404b83970bce0fbc210873118b6054c2b1831103f607e4172802102b61024210872f0dde39ac35884328bcf025c0a988448bc3395c2b78d65092617822f2c4970a9517866b485468bbf00b46f084588a273f9460e40e18102022c04b81e703d20382084c1090a2503866ff85590b1203842c5cfe719b20f122c4cdff0ab2144c859869d0a5237ba2c0c17b16cd154e291817b1279152663383168a6b230c5dd41538f9605060f4820507ba080c0a080d11ad2054a299c1e903ce04ec1f0c57102ab086420e8f650f4904ee2b8821907c21e94045813b0e2235a40aa44ef860e0acc18b447588ea17a2231c47508c5123623a84ee80ef123403b452b8bca01da243c48700ed01c6038807689db13b403b4485890a01da241c48300ed1206240807688ff11fc03b447d88fa01da23dc47b00ed11e623c807688ef11dc03b4489891201da291c5e700ed13062608bd281a711fc069451389f2144a28fc3bf12d50abe15982ae844f089c44a40ef800203ba28dce2901090ebe0e883ae8a0b0efc4c2413382662292126c049049913ce0008b528877169421d40bd8ac602f2174c41905d108de10f823689e318746d244e9800e2d3a26cc79f20120e92262c5a5106d0c56008883086230c440008314898713ec6b4809719d233940b8845f0bbd130658b853117d512fe26c8b0c895b30942af44a78952042c27a8d5080df01bc03b4455899a325a229c2790cfa328c16584b7037510fe35c8f94886715b473383ef1089071e02a8f230ef2071a215c46d1b3207bc7bf41d983e2073403341d595f607540ec441580ee15146368588882301dc2f7846b0b110bde0f582f687ab157429c853b07290eae3188cab0d0e2fc20bdc5e100ed04860bd83a4802b00540088120874b10ac2568076870701dc2fa842a86cf13a403b436387760d8a0eac1d503ae29b21b1c3b913450d8634e8dbc86b31e24834845a86af32546c184c9192d089e0e8822686a710241b142f19b8205746d142c9916a0eec1db83a511a901ce0398076821712ac08580768513102c144407b894e01ec03b41dd8b1201da0cbc3ab032e0772158c0b313550a262b486751c41090e8388f3480ef01dc51b42339ce614aa104c1c11802146c3a58fc8837f0ecc33a856908650606208835882e73ecc7db414985be2da2087d0631f8101e664686ea80ef2954087807700f232f203bc233110601dc491810f180e08cc634817280ef05cc20583ef084e1cbc39886ef181a088c62d89730ada104c1788ead0422307c07f862303022944749856300ee272c79f81f9141a03040a4841506ce0ac20c0c23308e1043e205810f0302248c1f783608303043c0c081730466102c3e580671d320ed4036872f0e6a1bbc606870b037e25c42b68413045237341088d63183e27bc51280fd032219b431086eb04aa178c14441bf82e6043c11987cb00ce3a6439a86bd0da601b413780a309d604c420080b90bea08242f18dd716661304552410f830205cc119840b1102214c2b6810f06ae22141db8ef10bc628942c18dcd017e1cbc39982c901fa248c3778c0d0d7610043e582111ac6307c03381910cda18844608e9f10d6418c3dc41818466220c0b9823303020e0c491418184de0c5421a831682e726940b9818112460d4c35f872f0e62303462d824307de08cc20589731106272c7498e45018a29442a781f50d52055c33681bf069b19d406141bf8ae2325c28187dd096e149c22981be8487102c49186bf0e5e3034398871f18b60d4c11983ff0c3a3764061834d000e090c1848cc312e627c46008c2d14490d3603c861d07fe248c4b9834d14a216dc2b18f4709c90d362b78c670caa0ffc64b90050fa6197c10e84b7096a28342c988e5037e0d343ee867f14490d4e1f782f10ada102c35f872f0dde303475682111ac6307c07e81910cda18847cb835285e315b465f89f0830305cc60382f10302272a178c9730466205a0c0c40b05e2) (q (ReplayFast.packedGroup 6 0x25c0d4872908be073e6b48911078906a60048007112e07ac0b383c4804700341cb8067078606b401141758af6016e63a853f061d008e03f8a471412287c8208968801b019c03f8001001a02540d4802309f62fec0f781750296225c252810b039e16946a8800f00b6130c365417580fe07bc0ec8063188d008e0d48067001a0254186807f000207bc0ec814b039e003c01187951ff207fc1158175083e0cdc4ae82d28047019c00681a9061a01fc20f8575028602540f781d90296073c030800f000231cc0fc81ad188a3af41fd82470d46008c0a684ac848f40b46df84110b5a0aa20fcc685075506a6033800d012a0c3403f80010ade07bc0ec81b303f20db4674841f09f6094c0d48d39186e20dc12e41a9835206cc286825d05de40b434e8dbf19020aa401a8fd3067e2d0c15e824684a730ec6bd8c8b055215ec81680351c7e3fac1294389956e2f1c2438be485df1434177436d835206cc40541f983de06a40d9880b03de01fc000863103f20d865248221947e183c4e341f99d1607640ab819103f2068c5d883a112ca2584307894083f319e41b082211e9e07e2110c679122e15b411043618cf2153c190ceeb08190b7616e855e85df2adc5e382c588f62f52156c1650405029e1ef8701060d0036033800d014e025c2fa83110102051409f81391ad2310460e846d02b60a1683388190bbd08e648189a11336267c4c3836d131d086e59083f1004a2a8209bc137177e11fc5534137890a154a053c06703de003403f81d90296073c03181370d0a029a09bc06703b205d409b85f520a2042a09bc4fb09161292053c1ef00fe07640a581cf00c6016c0008b13028e13ec2fa85e7014e0762006c06700fe15bc188823919d213ec0a28143027a07bc0d981a9001a002415c85130aba12e41c48137060e0f6c1ac825d043500360d481b303b217d42b7800d0036143412e82851916393c07542858bea14c212ecc370a7a150c20a423980ce0c445bc8239027204fc0a287191882307211ccb79062215bc00081ef03b231140d9817702ce3f9467484fb02863af460e855d09720e2409b86e50dc2199c20a8d15043717d42c5413786022d342e6862c814f3544075407f843610c4053807f1b5a29742b2813700ce08e467485910a0604f43188cd318ca19a450b8b6b1f7e32aa11cc431026e019c053807f14ba086c7288dad1d16000411c8a48826f04dc10d4239901e3d2c4eb421b997a01fc2b8813d0436106c4574221874237a2083c001138d029e03f892d06c232f2024c04912060e8c48a4049876a0e7c480400387da0ab431384071d2a1cbc3988c0d0e2e42a438986a7166e0bbc2e08049044209741ec87030e0a191436681070006029c1908285058a08e4304877680ff01fc3138dad0f7d1a3e1a58fea8d171a1448c8b6e8cf7287c0bd8b4488a315f422884ba8cf30fbc455433386662d9a23ccba7172e11e45cd46638c6242343768ae28c9f19247dd418b85661064627818a8c87132466b41b786463f5412f81b71efa024c67b8c188c233e3c62e90588bf313b441a45e9918e2f822f3c5f503b91786574848708f62bcc6488aec8b7f015c01387148b1f31bc5b6458b96de2cf43478b66806300c406144cd815e13322a9caaf08ee2aca299c2b9056603c219fc33f03190ac62818dd30562157a298c15b006e3902266c4cd0975087e10f85bf049a17e438187090cb2357228fc56f192d147604c805685270a4c7314505812a17d2277c00708b90d161ba834489330fac38d443388e21cba1b0c571028604f483a430f9ff2051a14acb11173a14c45da429385260a54085429d9a7e13740fdce7509bd067e039904681c30ef476d40cb80020c346d6813b033e03841f782e50246102c14e8b7504ea1cbc39885630dde088c62d81fb1fda3de40658e6a853b00041868dad02760384453427587de2dd439786ef181a3de46b188eb032219b433a87dd11d90386000830d1b5a04ec0cf83fb0646416439787310dde303462d8f4301c23de47358d63183e064407e866d0c4201e2070c9791eee41ec070897a83d309e40e5419f917e054e1f7840b084e1cbc3988c5b1e86252460686ef1d1a3de46b189d11266274a09dc3fb09f20c8c1df850518b2147c6c98d3f0d3a1392070c56f0a06133c1b040cf86ce05ec32140a5934e148c4d7405783ce07a405280570f4a04ec2998eee80af029407080570aa62d9a052c091014a24d418840a5814a15bc0f3815300ae025c3cd80870aee125c2a3850b16fe15742738091072e01a40678cb7033e02e44b4840b04ea21542c7883884eb1b54214419f8f362b2405b80fd033e2144128c8f7018e259a0cfc12f10ad033e06780f71591029604b80a502930d345b740a5814a2d7434240a584a21a14052837706e60dec04b81e703d212746b4858b16fe1dec0cf80b11f7a0c5a052c0e116ce0dec02b81e9094615d43bd81492146029434e8b2316623ca413a893c833f3b4c188414986ee0dcc1bd80970292388c188878d062d052604b81e703d2162c5bf855f016602d41838fbd062503860f385f5012e12642508d69207e030c25f82cf1a09015e187802d029207a414e8d690bbe038402b81e70292067c187879f03d20a746b485df01c2030c25f820b18c20c440a4819f061e00b43bd82cf0d0a116c1bb80e109dd) (ReplayFast.packedGroup 6 0x13e4000810b006631046748023127100ce70983c31c02059a011c10b18e209bc14e8b76802b003427c8ce90046025c2748015062200cc71680e502ca3f9418240338622008c27c8c41006600fc225861709b900ce04b84f919d213a41828dcf0d4200ca01fc4f9004635a4620839b0622025c67484e9026a00fc0f781eb078a3f7402d810b18e2351463a8ee90dd5016e6828cf9195e1baa01fcb73078a2f2c0f8403385ea0bfc7f283e7191e05440f54015801a13e46748e33035a0c340068cab0c62008c04b84f919d213a403f803303de07ac31582a31b662924343868516562fd45f1818d0c7600545b884db060900ce186800d09f200046208023012e33a42748fd10066042c638847305520f041d54033988235a41518bfb07362f2a011c4f919d21f440d680230a0a00cc18682a303de064401f8b7303f100fe65584f91bfe159c03f8001028e03f401f8c11041d00fe4a787ef128500ce2fa80238046025409c813f0116020418881090f3a20642c4402389f233a43e881ad021632146cc85fb03de008c188807d0789008e0858d9903de2c1c6e1830d078232ac33d8a48801b0004033800d004600fc05b80dd006613ec0a2813d062202b40d6805b0622029c03281dd08b616bc0a040a7883201f40ee845b014e0d6203ecdc3160e3664375405b8832001c23681dd0b363b5c01b81d906f201f402d80f9021901f62d5807d057504365bb898681f32ddc4d1860f133502b60da81eb015a001c01b81dd190a322c695867f0dd502b60da81eb083202b40ee8c8501f206347ee83290e1a322a07cc1dd036a07bc2b785031b7a33c433f837319161a7c00784ac815b06d420c845b0a1a15f47c88cb3190a0c1c1ef8358806733a408680b70002037409f83a5006603e4056810b1ff204d418884191a8a31c4183410d862231046b480dd021a051c60e809701020a14674846d02b5043606e80b7000204e417d83a5021604340968ed708be33a40ba412d800203741d2859b016e06d40d68b7704710436088810d0272000467487bd10321ec444c8fe481bb02dc6cd80dd00023fe409f8135062210642fa812d19d23932096c5f5092216940198f4119f23b4c07c40dd9b360c442fa8097028e04340888ce91c9a03742d2801b0f7a117a06ec0dd072e366c18880b70bea025c0a3811101fa01fc0d68e4d089e3b5c0c8812d12d21f5437b87ad171504b61e9841712f225b447b82eb12b103766cd83110bea025c0a38111021a327c67481d90c5e254401b8e4c816f037463980b7026a1d1c0f58c791a9a206c18840dd816e1e0c09684fb19d20e94085813701ba05c622f8ff502830b3c631413799d2051c101853f02e23aca096c12d074a07740a1813d190a081c18883dd07b60f7c1838d2b160e003c2b783d5203502de09c813f028a022c0408207055a310400d83df016d02d609b8bd1156611ec5e1403f80460034033803f0102051409f8139000235a462080b50e32059c66440b5877e0c8c05b8c1d07c60f7c2d881e31aa900fe033800d077e008c0f781d9188a06d40d8803f016a31c42e881670002042c68885cb1f122d4205ac4fb1d7a36642f3403f877e07bc0d881d902ce05dc0d381b5062210647f282b919321dec1834023801a00fc191822b00ce02543f283c11852050404a87e50c56384c6cc83c1188a0004011850d03ba36fc1774023812a0f043f28e13188a30a40b3862b004605e4303830d04de15dc0a1813d0c620fec1c7842b15c202d41bf8b6b14f62cc45aa87f3159105e6286830d000218c421581dd1b7e0bbc2ba8b6b16be419431b8212804702541e08c451c2630a419187e50046050604a8c451c2613ec72683fb1b1a2a62011c50d0856008c0ee403f80ce003401f8095185220ac3f2880b035900fe1e08095061a000461487e5007e13ec7268a491956166c11081790bb6050431e4179928e12aa0a0c785181a063c523403f812a0f040ec87e50c5600fc0a0850d1b3207720a0c62b012a0f040ec87e5000205e45248d9903ba1e24110805a807f02541e081d90fca30a41868001098a1dc4524863119562f246df8221058a2afa011c771012a00046df836105dd007633c8c2e801b00748288067001a007411583c502820a8c1d28e1709150076011838b004600346748145028604f401f826f061a0a8c14b828d0c6206cc0e78067048e2e0c57a8ab915a6120400e8bd70d8e06a464981ff04762fb2123ca7b15c22cc412687070726007456441ff8586074e34e8da08367073c53d848717922ba456681b31719073e53d8af315a22f9c5c881b3849a1e8c00e403f8046019c00683c50bea35c41fd81d302b6019c011800d078a0c44674813d02860514000803f03d60d2c7f5902d066a17d4631403f9872019c1e28d7107f6074c17285f50366322c2da902d1fd60e241a48a7b15923dbc2f0801d007e1b1c3628c93187a08ec12d8b1c8353140c29d850d03d5016e5f28a7f09022d62011c067001a008c0d4807f00b60f141fd8cd506b1016e0008067001a008c02d81450352179c6cc846b03d640b434783c483530f0c0d6830d03f1016e000805b012a0a8c085846d0bf60c3a02dc07f00ae06a40e784590705008e0068067000213ec04b802303fe15ec123805b0949091e0ff857b09f6025c00085a500b6042a0ffc07f09f6))) (q (ReplayFast.packedGroup 6 0x138a020c05108c900ce5e08ab108f62f3a011c5391b85005600a85a50bda15ec001888d004600cc2378a7506ba04a457440338b4a008c2f682a514ea11fc5a340238bda11dc24285a10b4a139c00a85a70b4615ec0198023054a2a1a019c48508de11ac6de8a611fd6285c32e8aba80470a8c1528a93016a0cc47f58a16802b17b41b384ed09ce16942d085a30af6000c43e80150a9a3a8c26e84e5096e319c7f5880701e22a14119886f004e322c444865d016900562d085a31fd621b4803800d99d2030a001c0030066008c531400380fe00cc01180b712f600cc01180031256003401980230006025c0008679081610843978c0d183e18846b1866d0dde3de40c88dcd01fa08a402087350e163054516801514b61bac18680cb04aa1a32020c0010006242403f800d02a6025a001c0411b72025c0118033001a074403f800118e638c405c80d100b61fec01e800313b2260c50b83ed0ada0da46e680611cce165c3378673135e064c18689fd115a04143148236800701047188c7301a21fec6dc809700b641b40118033001a01fc0008003129626f41f5856d04520da42c18e670b2e270c33689b50322188474f4003800601046dc802300662852001c0411c6231cc06887fb1b72025c02d81570172008c019800d03a201fc0008061014a000c49d40a5812e008c019840b00b63a5439986df0e5e303400681d1032e02941868014814b0c441e5899704c62aa2030c26f04620f2c12540038002008c019807f1296048c137830d1306000c4a94041816e01840208b3d004600cc05282a305422d9c53d84870f8a2d2a030c0230066291c03080b7004600cc006807f0152100c47e40a980c2003405b80230066102405440a5814a2d82020c061015a010409f8c7280830104030c0330046297a020c4fb008201840568e33100e122c09040ad812e02dc0118033001a100c49540978046025a054ceb712550186137830d0546018401180330c6241945d8404189f6010400083a504de34fc0858023009f31c45bb404189f60e94030804f1da2010401180e502e1013e63980610083008c0198a47004600cc006892b0806297a007c57b08a2003c64540238ade099c6ff856f00fe008c2818041009e016c214872f1d3a25da027c07f0082008c281856f0002259c74e86e3101101060118041123a008c02085030ade01fc0278d970dc63a744b4404f8046041c020c503009e15bc006807f0002016c02086e90aca10a47df872f0e62316c59a8157183619a474e893e8083013c00089090c1e016c2b784290e6a1af40204023815202b401140a98152249c2b18a588153008c0568a3f004602b4000807f001a013c2b7867900b6102c4e786090c1a02a44bc840311f102a6214872f181a37341708c1f1ac6088c0548625096502b6000807f001a013c091860f121202b402d8403017e25e2056c04f0c1e041a011c56f001a0744000857709f605145b48a8b1b7e40b40ee80231915013e674800d04ce013c0e880ad0312079457f40ad89f229740a1807f04ce02dc2b780010a0602b4214872f15923a744a640ad84ce02b4490404f8ade013c2bb81430ee5013e2b7804f071637fc2818f770cd23682056c0011392365c371807f1fb225ba053c56f1d39013e1c580b7001a01fc027800d00fe02dc00085f5015a029c2918b66809f0c340278a48816f00341dd8060814f26b448380a7127902b64e489a3149624841b183f5033d029e2048eb6812f00cc5234081874e0ee450f406180c20c34040408b95722f7c244848508fe2f9c5e48d0117ad020600683b90c6232ac5b54065890e2d2a030c0e70019016e1dc800c80670034717803280834294067401d87720072019c07f006625a201fc3b90caa0a22019cf550019008e7bf80630009005661089f6801b0054719800c802b00544708033000219e40118015113600545ba873118b609d47c788d2806701fc00a88a6804701fc00a88a7002a226c011826f002a003418888e101960b243bf875c8047005447788e10ada000433c8cbf116e0c344644015801a00541158033061a13e46ff80651ad2244402080230ace33a4000813b1fd620b40c8803f0cf21024190403f8322159c4ce8a1f148e29243b28a44806713e46ff803f01aa04d46b489110082008c2b38ce9097a000409183110c62105c70983c30066059c0f78c2903220184342805b19561a1c57b8be317262f6c56089e9143e09640694065807e13e46b489110082008c6ff856719d2000426d83a51ad61a742d0812107f60c341e18355082e07bc191819103f2016e33c8320807f13e46b48911008233a401f404189f2310409f80970116137c6f78dce804713e46748023007f373c0a3838500820c441e1803f03de0c8c188869d07f60d541f3829b070e03aa020c4f91b9e051c1c28ce900fe288408882ff02ce07ac1fd82ec807f01fc18683c3008207ba011c07f004602e406a803f000219e427c8ce91bfe159c02d89390102055c032807f18b61cc465881ef16e6102c211839d12c502061888d6b0bb604d427c81eb03e20e5c08f840b08463534372873307f61aec1ad86550d35016e000867900fe0c3470983c30346102c0ab816703de06c4040805b12f5020647f8a9103e9016e33c805b00cb07d447d405b8dc63034328403f80fe25a2011c0d500fe) (q (ReplayFast.packedGroup 6 0x40cc08d80db0ae240cc18881a50432187405041a58f4a15c410c83db048e069434442478ae240cc3d28219048e00043f180a10621091e2b8903301320c42050c3130532028211fc79f027108ee2bf8f708473152c0838c37182508de33a90648467000c6b880c30f3240ba118c13d16cd08ae1dc83b3141108860018834843f23847aa8968838f0c2c0148ee320221e92008c5712022027410b8011038d086e00188568427054c833400f874a003c08541cf8a0604dc0e74203a15a3d8c63341ffa15a0c5a0f8c969190e287a0f4c00301f639b20f2c6310606421a0d0c40b0341067e00181f1005a1c5209cc19f16a9049e41d88491612216207bc0031f6502fe00180f6816701fc061400d817e019c0068139016638bc53140b3817e019c006888d024e24b409c84e7197a0ee44be856d190e42dc51789f903ca29840598a17181234a20f2c0ad0f82285a093c00d017e019c4468a5d0aca031c8268138801b049c101800d09d602fc03384e719d23d54445400d801a25dc093c4e71979003605f84e700ce3d5400640bf89ce04e465e81e503d207fc1f782030ada02fc4438af9182e1cbc398812708e2316c77e8a58817f15b41f78cbf09d61ba405f886710c20e8467a820f849221d2101c85709d625da0ffc84509d6249a0f4c4e7027232f40f28a5d111a25f484e892c83cb33a401841dd8bf223ba0ecc50102be07dc2b190308037052c01a801a83af000c68641d38006030a0e7c3a509ea01920d9c2cf1cf906c6222873d047d06b618b8b89062106a623c81a908ee120c5cf41a9973211f45ca4037806e00f2011c4c900450436086835c834f11b4235857b09dd067e5b3847d16bd065e1e5861b079105e62818b7c82ef09e42c941758b9200f2000c17502ee00f400085c9022105de001817509fa0cca0bac167151635a40e9417199d6329a000c00109f9059e00184fc80cb29ec0328b66827b29ec2408b548003000401e400f82ce1ec4281856f0abe003c22d8837000e04f20b3c26d08ae419c22c857b1d0a042a0a9c56f1e4100ce0198153154611dc555416588361f5a01bc165000600dc674834c806f000c27e85f5054a0a8c0f880a5099200dc74d857519ad05962e38b6e82a700cc23f84851775050e04784610ade31f4075850315be3e440a1906e81d734d4075808f08c2056a0a1c56f168614f463540eb805a1174364843b012a023c2308c37209e03aa047c09f028602640478003028e10ec36482a10bed051e674850309fa132481e41438286027c0a38099054236a42c541478286027c04c815a82870a9404f405780ae07b44748c591e3d027e0a1809f19d1050e0a3805500b2021c04a814302b5027e02b809f005207b40a9854319e6162a0a9c59f00ae0244298409f8006027c24b8b5481e315bc0018ce90a06194c56f852701e2027a0a3c56f0006051c67486531ac9051e0a38003028a015c59c41478876000c0a2802d17a6054c58181e3207e35a424e86c9028d054e2b78003028a10ec5e9802d00ae055c38a8c7d1e2a051e3488bd8828b00b402c8493013d050e2a585c7028315bc2e1413f8c023e2209ecde100121e3a09dc679081904e651f887d09d6292209bc56f007a033c7c3402180423f0a09acf910fe21f72096c03d019e339a091c0031899047e001831682232d2c5aa847716bd0006000902c80ff19d403f410d8af61172084c3f700023b647f540e781ce29ea071c30901c606941e584f300ce0ebc59e410789520772012c025088d04162b782b081f31dec1c040f183c63e0a073cb3d03ae2c32072cc75097d03762808cee81a7142c81f40cb8d3a07a204acce9019606d42b7800301a603441308e771ba640fc01480950aba2cb428d8541002a056a069c00319d213f400187e50196152200ac5f5078200540678d1d0bdd03461e08056819f17d400a8c6c8197000c3e5856f036a1a7434f857709fa033c06880d50196034c727846f207d035601685b681a7142c00180cb1de6009c0c68e77078216fa068c1b503d61f9441685f50f423f747278c8b03b9033e001856f0aee13f40da87dd0cbe199433f8593096a325a065c1b5105a032c7854095836a0efc1308ce90a9619f445e80cf012a13f40e58fea819f0c8c7f5860b0dc1032e0da856f077e09842a3855d0a9622f41a7869d18b20efc31880b7051e3c7a05bcf3707c6181440240b589c2379c27282cb096a1cec81f40b388160ee432e8519093210fc21e80690bb60e92056c4331f2902ae40689c081533c0c4e780c5124d01fe2b4840b1816382a03bc51100ed01862908d86809b0b74256403d8bea17bc00ac2910e02005200fcb9717360a9401e40158b4e005400f8b21054616942d185ed0af61654137806108de0d746bd821b00fe2e3c0548ae515e2013456b40a9849a2f7a03fc703192608f45d2833116c9018600a85a50bda0a94019403d88f62a5200fc59f0522018415185a70b4a16842d185ed0af609bc054873f191635ec01e807f167a2db45918b0d1046007a03fca6b151e01fc55d40a98bda1694052401f803e1bf42ce40618bda01842cf85a50af60d74052ca7b1696025e23d8b5480c32b842f682a30b4a168c2be859f00c101fe2ca8aa315122adc012821f0e022ae2030c58f16de29ec5a5812508f62b245aa84cd0a72402202dc0b30156) (ReplayFast.packedGroup 6 0xac4086400f800613f400740ef89ea00aa076c0030a060744037817b02a604dc55a4077877210a439a87330e8a1b7c35d806f09da05ec0f080770d35036e280851481471b44631409f883228d2047c179207d01066658040810f000c0ee407d805e043c0c58ec880eb16ac2b8855f099e3fba039caeb18ad01c60eb815a80b71e94819805f00b6046a02ecadd0e860102022c16102c6223a015c02b000e15fc1378121089a08ec08580030b1a161c188811f05660ffc633862d0cc203c426880db011e31c429f827b06de0f12015c0070afe09bc090844d0b1a161c6b38ca916a1008e2b78452800f011413785f50046001c09e802b00e2008c55a402b8056000c41a8003111a14ac011807315690116137802b008a0f241e5826f00a30c4420c804b8646048a022c023000e0ce413780450622047c0258051089601741888419023e17c42e38c9904050176137827b189e359a028c023000e13d4019404b89ea008c00382fd04ca1f3c2c9844b006501160228007004609bc27a8f40808b09bc08f800300560b2427a8023000e01145498b9b1746012c477806d1119012e31c8637173e2e8416c875b16f609cc5c2404584de000c01582c909ea008c025807511de01145d48835025604a42f18acb15ce2edc6b5805d02250116015826f023e008c003833909ea0114477826f059223642f18ba71e4e19dc5d540458592011447088eb08521cc462d80ef1dfa226a025c11f062213d425e8a95153a16f402584630e821d4c24686370c3a2a6a025c05100962a3417d8a6880eb000c036826f023e00ac1648023000e0ce443e8889080600e660388448047008c01c4059872233343f580f8804700ac13780750046016403e4023800e008c015826f000601d405184a31dda357c22582710c9a078a011c26f023e09bc0158075197a09bc0158083004601d4674408380063f343b44023805609bc0018f851a06001c01183010df2320c0cb40238006030c16080a3097a1f3c041805900460f241e58b2308320cbc0d881ad06f614d2041c0750006028c2518eed0896357c2c981ad0bb210643424075800613d40514059893e013e00180a28057001c027802b09ea0164251803300460a7a02cc02b09ea013c13780591c4e373a02cc04f04de4032015c04f04de00ac6b382331b0500ae003804f000609bc2fa8107005602640488714809f01d4027826f00b201f424f85f480fb047c40982df1882137a03ac00700fa0ce40278075006616941378d05023e080c674826f023e0c4412488b080fb35dc0274075809e016613784f50be9013e003804f00b2042c26b810680b3013c001826f004e0264048805700aa16fc27a8cbd19720c4408f82db1c3a05446468270809f001c027809904e2016400384f50946112c02780871dda000c0a180c3013209bc188811f05e60be417d8e1d00fa2c8c2ea808304fe01d414a40838006050c06184c100eb05440418dce80b3001c0278091013209bc0cf815a809f042c08384d5000609bc08f83ff1c8d001e00380ed0896013c27a805900fa01d202cc26f000e013c04f80ed01e6175c02c40ed800e013c27a8c410e45027e2e484911a96336a02cc05916ed013e03a804f000e13d416f854d18f9013e13780f300b2001c24880ed01b61344027808f8ade11a47f0407d8b261854809407584de047a02cc00704de016427a85c90922169c2c984b503f62fe202cc003000e1184137807500b2124c0158fc5013e31d42bd8023049d01d600384f504de0e94225844d1ac232a46e7402385b20b5c66d4007800609bc0118a67000d008e0ba802308c209bc0018007011e028a003c00702ea019201cc26f0621008e642879f16ed001e13785f3000600e42e78b071a5601d4003802300fa1c0422e407d8ade10bc2818d0680472c1c2b7835709ae34ac031826f01e6321413d8023062e391c1fb889f078900e613780f3190a2ddc09384c904de40742d98039049e1f3c2c985d30a3e36642fd826f01e63214188807d0aea132466b81eb000a0d045b7412784de049c0a285b303c735846e74145990a09bc0798b76824f09bc0798c851c4e2dda03ac5ab00e903ce00181448067129401940d19efe342a050caf918ba3bf204cc1e700ad02460f180578006034404c80910a3a015c0a180c3014226a4079858b1ab612fa079c77b059e34142fb80b78d3a3ca2050c0b71492000c0688057016e21f4050851d03da050c0618b3d076225a44658a0908260fec62c89e8816f034428e83b71679015e00180d101320c5c02b800301a20264048823f048e14740f685f71b22162c05b80f18d3a1a7c72340b78c9201846a887cb01e602bc34085d30abe15d425140578006034404c8091047e091c28e81ed0bee35441258d910b161f2c0508069011e03c4230869f0d3a40fc069855d031a0d0c02b899d016e19fc093840b062e391c05c81310da61cd4214842707de2a0a05bcd09199a18c405b424b81a2147404c81ed0bee364459e8b6704fe2c8a123c4a116bd08fe001800c843313ac0638bfd1e7503460688461011e1e7a068c003043215d427e81430186091c25f815b047e07b40688684848f000c10c84fd0286030c06784be847f13242af86431c4908666748219019e08fa10cc00319d2069625f80c28143000c2b89033062606942b887a500a6)))) (q (q (ReplayFast.packedGroup 6 0x2b4397886f20b21f4c08640198006025c00c8031106a000c0424031800600c40cb888910de21143088860806300c4001831d032d00c600181548033000c04b8019006214bc02380b302ab0c9c41a40b38062006404b800304362114006800318fa065c41a8095101a21d2023c1970006043482c872f0e621ecc444883510ae1bbc6068c5b189639ac7bc8d63108a011c33b80b2821b000c43040978006025c00c888d032e00c406e886110ae15b46b78191031503760068576812f03740cb840b180e025a06ec3b9032d025e00188891d6e211200cc003001a00c47288c7d003207444468eb1012e3a44819819102f62d9c07c80cf061204345b74097800600e67da87be8033000c006803118fa088481c8143017a06bc0198ca102aa00640c683c3062100ce0d780328063000c0cb80391116215c44480971c06000c42b888b0f4e1eb43d78c5b0dee1ce47f98835006221147c79059081e21bc1078860812f000c4458fb5183e1eb43d786f70e723fcc57c81ad106900e6001888b032e025c2058fb50ad21aac3d387a90f5e316c3b187391112219c1898039000614042b483ef1e8632b441a839716ba00cc43a81910a6d025e0b181a9001a000c20e8215111615a481981911112025c2808b5d20ba21d204bc003032e0fbc41a888901ba025c0ed41ad806221120d4ce91000621120d3c40b1e9621120d2c0cf1a2a056a065c3fb0646255c67e80cb16a106860e18ef8833f05ec09b8bac832f000c43e418b89ea05ec0968b6682f3054c0e74163801a31f20a8c0531ee90086610802082930ef40db4145882e0f5a00fc01f0351023e20c808e8103020484a4139817a331a095c0991a4d044605e8ef6821702447ab40ef81321daa072c05703d501863258060817b000c3e5407985d201e2059d0530179028e27a8dda811f097c1fc8b0b077a0c8c8318f050375022e20b800308162142031c1910859016660d8dbd089e123c66e808e802b01b410c400d8006003400a83ef0ade02ca00ac571002a25a2006c003001a15c400a856f006223ea00ac003001a005402c8fb5183e1ebc39c887d0ade00c457c884480b3000c00a86310ae204740318633000600542b7800d0062030c70189e9210a242a00ac0030ade003401880c3082e005443e8f2d01161cbc82c8059121221041248309107e37f441d40598006022c397801510fa003420b856720aa0e5c0a88d630f5a1bdc02c82108117000c2b78e0501850056001856f018600540d08003002a15bc0618f2d001a00c448b8c03000615bc0188b7502760fac124890e802b000c2b780c31e5a105c50f8015148a000c2b7800d006224740618b8b044a1e9c5048c5b189e3a4c4e3401580c6000c2b7800d006224740618f2d143e105c2b3879914120fcc5c584710f5a1b8c37b8043042228fc0c8808b002a1602045c4f50ffd018e52480030ade003401880c3037224b202cc1910067015c0f7400d800615bc4718003006615bc0618f550116028c0a880630066105c00685671ac623843d687af0dee1ce41088ef10322016412f88b68147000c019856f018615c47aa86ec811700cc0a88f2f000600cc20b856f1d5e030a02cc56f00b1018e001856f01fa00cc20b80c31a4639aa019c57112d2000c2b780c30ae2383436b87ae801b042c15180030aea022c01980e5001a15bc08880a3204a03bc63a853f00c63dfc17b800518ce2a14141883481df04440778032814715bc05141118aea1a74088854d028904460858033011600342b790250b5e04441e3864f031219ac727878718ea14fc0318e9f000a04aa088c56f0ae20ef41a581c9000a236a085c3cb00a301441e440ef8ba6318a041c5c91a9632747f54033800615c42ba80e5001a15bc06180830066042c2d281111a0a12fc5b78ceb1d8e03bc81141118aea020c151810a8107000c2b8856f0186020c82181c88107000c2b8856f018612fc342837b0ef60ddc1508083035903962ba80030ade00342b880c301ca044409c8e9b0b4a33ac63684be81cb15bc0a4408b801a022c0724149834e1362072c56f0f8a15d426c80710065022e045800d01ca15d463984db1b650396001808b07960fe46908206811700340458e71198d022e001800d0ade030c2ad808b09ea13747188e710fea08bc3278e4f01c9022e2ba808b1ce20f2a045c00d091636ca006c0030ab2156c2ba808b07360032045c08b0542013a045c08b02910546001856f06990526001856f0291022e045856f0aea042c1d28dc308920516001800d801a2d7a045c575011504f624a81748117000c09e856f0186022c84784bf0ade022c84780330b4a39f2045c56f036604f404581511a0205120a8c5590a4a1f242934145800615bc0d2408b800604f42b780c30116019c0a285e9067207720a2c55902ea34040a885248117000c2b780c3027a156404581751a0214940a281518ab61a743fc408b800617a4019800d0b4a112414988d70efa022c03786eb1f690516006867517c104f600185710ade07241be81488257000c4778571023a198a070c3fb01c23aa2094c6230c4a19642bc831f0c8d049e00183128237287c2058f091451044e2e28e60821f10742b883070dca0f7c026410d8006218408388e7000619dc43b4107800634ea07ccb87167903ce00185031e4903c60018f651f72) (q (ReplayFast.packedGroup 6 0x6e0b1803d16ce05ec2918a49135210241f7801b03a6075418489f88037292406e804114c23d2c47781430032006c76b83ff0b6d010606e81eb0a3e051c265874f0032024403a403d8bea1df40678175007a172c5b7826f16d62d54598805d1f6219d4020405d84de0fbc33a804100ba02cc173820c82ab247406189c6819719b40658f97079500560aa8310801f005400741ffa092003a08dcecd001d03ce08d800e801b003407940f1801a03c2076c0ed001d01de03b800e8007000c0ff407d800601f20f4c00d03d1034600180d080b70034001805a83fb000c1f041c78006071a0b8c00302e107ee0018212828f000c0a341ef84a2003a056c003015902a6054800e83db000c2994173800605ca0f5c00d08a9079e0018470809b003402641e389da003a037c06f001d077600682b683b700341c741d58aae003a0e7c2c7001d07260018696838b2ffc00741c380060aba0dec281001d06ee0018edc8373003417041b780063cca0a9c00302a506ce00684f083633da400741ad800607120d4c0031f71005e00b800e822f045c00741a798be003a0cfcd43001d0666145800e832f000c77141878006061a0c5cdc9001d06160018e468087010c00741799e12003a0bbc00321150536844800e827f3bfc00740f5800603d209ac003150904c60018fc4825f04bc00741258826003a08ecd37001d043e001800d1dcd041e001800d1d7d040e006881c8203003426740ff9ca6003a07dc0030dd903ae006876e819b000c56a40c9801a03ea05dc0bb001d0306060800e818f03fc00740c58202003a04dc00301350276001809c8187031400740b38206003a051c0c9001d025e063800e811713ac007406d8262003a035c125001d0196035800e80a701b4007403f801a157a01cc00d00a6015410b4011800600342bb8c7d0462056c264802d0abe4044008853d042d00c600684e70aed004e0018013018500be001800f023a18c45ab8ae280430034018401b801a15dc11880650a76360200cc0a5027a0192009c00f000601bc105819914f605c4586400f800621f400180390006003c44580190042019c009886100360ffc01f86a28037000c007888b0026218400c802100ce1a8416f907b040e2112009c01900424204033400f801a006c28180190042003c2a2867f0025003e00184670b92054c007401b8006140c00c80210036054c09b800e80370034281855f001a000c01080a319d20064009850300ce0ee4446888701163ddc02c869f0d4a180c09f80b3038606ec6f1802f00360b8c04b8860816700346788ccf1679028e001800d0026140c00c84010abe022c35186a5027e39646628ecf20fa06ec50c408b8a0617f42d4869d02ed004e001887506be004c059810701161a0c305904481170034001835f0116030c05180eb0032004c28180cd0abe16144ff810708ce1514361876d021e3ed45b54107801a000c04580c3014602cc07580190042004c28180cd07fe0adc2c6858703fa197c60d816d1af20614762841d1f6a1e1c5b540eb8006006401080670452215a066c003003222340bd8001026e2f92059c00d0006218400c84050042019c1dc8e950e62316c04580c30146140c009835f01661f042af83c7175e17f42d4861e8167000c00c878a8147000c01cc0391111004e0018019110e004c2b2854f111a183c43086070116030c1af802100ce0ee41ff86a30caa028c2818f77078e067c07580cd02da041c059883e81d70064010822900cd0336001884f0cee02ce3e68e0a8147000c00c8887111a183c43080130aca00e40108067108e08a4051401380060064443888d0c1e218401c8607080a008403383b9045219dc00983f70d463ddc32a89790166211c3fb872f0e66303435d80cc8027000c00c802100ce08a4443888d0c1e218401c8607080a0ffc351801310e225e412b80b3108d004e001865506be00841e3801900ce08a404580c30026038c075883905aa213a075c65f14fa0cb47c5814d0d5e04d40ea40138006223404580c306be00841e3801900ce0ee4281819f01d605b40bc800300320084033888d107e218c00987f682f3000c20280190042019c1dc888707d6095c18d881f06d620f2075c0190042019c11483b901d5033634a86350d4d028e059897881170064010808b00cd00e6010850f0071022e1dc8fa70ad20f3c5ad40218006223401080a307de022c1d0817d07a2000c81c88668117000c0108b5d10e9008600180a307de022c00c8887019a109c397873118b62cd410d8003181a1bbc44682230041028e00187cb108900e60518039043503ae001888d109a30cc6164039800600e400c8067190e21d201cc0eb000600642008c731c6201f401c4155823e043615983fd1096038a051c0a301d7000c00c81a700cd028e00180a310c202ce00184350071028e0518003058230aa051c003111a006444380978dd2211203ac00302f1011e00180eb1ee500c62fd8d99042d007622484f5037a3a841b2851e8033000c0188019008e20d440b801c808f000c00c8b5d043a2cba00ec00303a222340cb8845008e218482c873118b60fbc00e83b90186140c0518153039e01d40cf8209010b3ddc1e340478006065c1f7888d0fa6319c4378cf50caa3e5480387310e66030c62d86bb014605ec34d4031800600640cb885708e2) (ReplayFast.packedGroup 6 0x3dc0bb81d1008206b4021866902e607346f1837506e23a3a021c00103e607440c3903b12f1010601b81f3017e0b7c16d86a303a207040f280f3074e010c334818700820f240e6404383e607441e381731fbd01060f980bf05be00340e88187039a0a8c794403d995605e404640378f3600be0378a7b03a2013c1528581001900ae34e85811de604da003c4f5000d0036524800d0d5a2982011c44909ea15ca00ec6691fd617fc22487d303061ff40f68d4e801b003452483b902c62974205814c801b29240068a5d0aca025c826401b82a6140c1048075152e0404042400d94920fbc020800c802b00044be401387de003641281d2800f112400e9005001a0482001c0030be10006003802b0046000400a802f0026006a017cf5503a500ae0118001002a074c2b5820b125a29240cf803d0025008e0118001002a074c7aa8f2d0026245c48e889b04922c52011c001002a074c4848f5500250056011802b005e00dc4e383b9085208a42b6827d0e5e270407e86ef181a3de47058c1f032219b43108f97002900de08684f301c61f04074803703a20204105856d190e07c45158a29085201dc2b0827d0e5e06e407e86ef181a029c2578f791c16142c04481910cda3be201bca49045228ba017c02b0046082c2b6802f006e29240cf803d877209f201bcc870ada04944f489e3077210a43978c0d03ce382c4fa866d00ee0684053850b20f900be4ea8125136500ae0118001125a242400d8001123a24b41dc84290e5e3034377856d03ce3de47058929032219b41848077120a33a402985e514f5008e0008013123a226c204856d004630d448b4023800224241ff80230ada0acc172892d0f8e092418481b50832243c48283ad1d760fac2f18dcd06d2165c3978735018e19b4339866f0c463e8c385854b04aa09ac1438145046a1aca011c001125a006e092890a8027082c05e8067117e13cc0b480fb1b89001e1608013000e006c01180bd11c2019c477808708120fb4825817b0e5e15b45ad81250c821bbc6068c170422236446486211c1603f40c8841901960722011c013000e000448e892d03c600ba00dc013000e000400d891d125a03b403b89288037004c003806f00360fb41dc8f5906a5006e0098007149205ec07687c503a22d9c0ba81d70149004e10581d300260744704821e8027000400982771239004e05e827711c1001e000820b0036247405e88e10026139c11f81f1006e2674003802b1be2008a01bc001123a02f44708a49041607c409289e90832105c2b6801d011e097c5228a090456058432e86f31c4206443368395013e0b2c2a581a10656119c01b40138f36006c000891d017a23842008a49041628fc051860f002615b420b81f11b2a069c31f89e901fa031c06286210c4a188c20c803d014e013436783e50316417c4ce403d8002247405e88e1041607c451f8401100613fc2818a4509162f04567803d00fa1d240ac8b048027006c5248a3f0c1e028c000891d017a238440182c100260644023803f09fe140c522848b169615842218441022e27a47bc8ef50c4a188c01e86f10dea1dd4389875703321bec0e785170479004e000891d0086004a023ce59019a31ca021ca3f0002247405e88e11006292427f8503148a122c5a58561022e27a42b68417034e35fc31f80c7018a12c4312803d0e92064c586403d8002247405e88e1041607c420b856d0cae19bc7cf8e2106320e5c1dd838d1339006e20483ed20961cbc39a86ef181a1b4c00d8031005e02f42b680a71ef239ac7058c1f044615742858509032219b42dd866f0a96119c23480370916019c06e8497027a00f40358a7a807b064c06280c700da03fc03281b10d6e2d2c5b387810b323f8c23a403789ea040c0e580d9016900be000892d20961cd435e872f181a1bbc1f6856d16b6029c7bc8e6b023a382c60f89170a12064407e890b0cda18847cb89051bae001c3078926803700bc82540139cb231cc066803e801f01bc0f040018002058c0f9800f01522b24000800f03e6058c05f4001801e07cc06e8167000204d426b801320c20062009c16709ae00640a1879f006e056a000c0011592003c0f980c302aa0fbc009807f03a5004e00780950155000606e8167001e07cc00084c9007a01bc0098ac914f6147c0618155003601dc4e8403d801e010a000c0dd02ce003c00080191de6006c0bd803d008722fc0618ac8807b004c09b8b66803723bc00d81530025000606e800109aa006434e803d00861e7c03840438086000426a80190d3a00f403a812d0b02006a021c20b0002135400c869d007a013c3508069032205c402a819700ea011c7878dd511d608ac0ef403d80ae02642c781a516dd006e00789d51492298406180a0801f006c01e8067001e10241f783b9029a3d2c2128a59005f079c397400f8416003c655802e801f006c01e8067047e292451f809706122674029800f00da057c52281e70d9d00f601e84090036010c02e8079049205e44068a2880f30fbc204817914ba23744f9405d82f22842021c4091d760eb4398814d18b63e3c0568a58807b006c11f8a3f1492159404b83ff024a27a401e8a1f061209244ce8a09008607141d886e30dce03f43778c0d03ce1c847bc8d63148a0644336871d063201e201eca49024a27a433b8d630f521aec18483a91339))) (q (q (ReplayFast.packedGroup 6 0x1e92007c1d10312000c4948d41121d002600181d10012004c007801d123e243411380170cba074c0c08a76803b074471781d31ca23aaa00bc00303a2247c48682270ad219d41d9865d037e0f3471040138002002400188f712f223fc03b8e2f09ea33a40e9400f87f6002400780170026106c2168119077a0c8c668833d016206947ea810680270024007801707f6000c0e88013003a035401c809d036e24b42c0802b054e091200ec06f14f5005e037800303a2013c00b83c9009229ca00bc41b0095003e004879b0026106c191800f0245004e001868a801f1e6c1fd841b085a046400f8cd10376076c134861d057d00262008009077210a439986df1c5e074c102879b02ae003a006ce2f03a50026004800b9d22301c0934009800225a2002c91d0007002c002800900d200bc00181d3001a28241d983f302ba08940f086dd18b607d405c80231489003601780050012000c0f98025001a004c00e80171fd6181c522856303ee1b8c60689c7064a2e2a00bc1f300060024002802f004a074c009800d002d00760f9800303a600bc0048005004a004c0068c67002f291432a882703ed004e27a8449003a1f4c3348023023204cc2968e891a7a07e2006c02f000a02e401180c30172271c002800303a6319c5228655009a01ca002c1f3006e000c0e9907b00260024034800303a629140af8005001a07fc37386df0eb2078462b869116cd0036000800303a6004c5228225001a005c4b340058006074c0098a45044a0024017800d094200140138017940e15a400b8f5b032228746978119189e03f41558c2313cd009e009809700822b22009c00303a600240098025159200f40138c768027000406080bb012e0024034800303a600340f9800b100207bc2b486750026281c1d9815d19c60bc40f0819b032a154436d86dd0d6e30340c783f3037e196c09440138006074c33a800b001200b4014816f00261a147448b1b143900b6334800b0012000c0e985290a5a13fc283802d033a2874009c41b06460544747400b8006004a004c00303a600ec412803b001200bc00181d3001600d463380430caa01cc5224035806a025c51f404183e6074452281872075002e0f9803700760024017800303a613d4005856302be140479a86e30dce1d7c3ac80db087a01ec23085691975002e01780090086009400181d30016010433a8a0b0766018c1cc404389ea3a02020c3fb005e0094001800b0082047a005c003001500ee1f78025001200bc00181d3007613d4021861d009a02e4028807b01be016a028c02f0006074c21e844903b22912026cc670caa00bc1f783cd0006074c0118a450ac6057c3aa4043805e0fd41f783f307d20f3c1e680250006074c00689b71bb213dc3d489870e4e1ed44df8041803e049a01dc3f507de0fcc1f483cf079a009400181d314f6014c01d89cf140e266c6ec82410f521c9c3da8a1d08360c8c0bf80e100c2013201dc097006b0094004802f0006074c0f981d1159200f405f8177083610b408780351a8e29f2012c001004a0fbc4b4402583a2000c0e98825043d002601781f301ba13d4012803b001200da01dc00103e625e402186ad03de2b22004c00303a600bc27a81f303a200f420d803b19a2062407e8aff02be002201ec685045a03ca01dc41b0232313c15a8106804b00bc06e84f503e6009401bc0bf00a9009600181d301ba29ec029802f09362d2c287813d09ea0b04856802516460a6c68284bf05b20b5c01d401f829223ca00bc6750ad231441218763079a38d2004c00303a60034004907b1481002600b8a44800b000400681f303a2259c0f7897901162b1c0af818715f9000e001806f001a078c01b800502ce29e2002c00d000603b40f1803703e60744068800502be16040e88037000607ec027800d01da078c0ba82a7148a059c1dc801e800b059c57e4003801200147a48003054a0a8c0734005801207cc0e8800501ba125c7c880d30216337c1508051025500160208009006e00340e8800503d22dac05b800103e601ac06e85f700b20d1c19d8ac9012e00f4046830914fa0bec5bb89368083002401b81f303a20104002806b00c9016602c818880d702fc16f81731eee061a032c0011592025c4bb405d8c62015e0d18b6a80831e94004cce90082002401b8055959200f604b80c3139d00d601e85f680130154020803703e607441ff80090d4600ec01e8d19006a015c0848349061210dc02e8631100a14ec29e85d880af000401b81d1078e39441ba837115fe01340af850312f100d60a5834b006900f62c581cd08e6129a01dc3ff0d4607cc0e8803b039a052c01e8035862a2fdc7d5803500b900f61ff86a306a2198421b85eb030900ee15181091125002602a803703e6074430c86130d3a044c02b803b11260a8c1e483710c3239f4041906f001100ee0e88c6306fa0f241848e8b007a2daa004c69d05b2343c16883ff188600ec00481b3068a14ec1e482a30951015e2fb858f09362dbc6de8d050fb236d416640558942015402081d100ae0a84095811f01360f241fd832302121a7446740578002074402a8057008200dc0f985f70b161a7c34e853d00ba049c08f8093022a06f4564405d83ba0b8a02bc2990261010601b81f302ee33a402084a11cde03bc057858b0a7a00fa020c03703e602fc16f82db0d46) (ReplayFast.packedGroup 5 0x40e4000400d800e000401980028017001c00181af0001002600380031c960002003c8b300062d740004005817a000e002800300cd001600080dd09ea00140038b5d0012002c72581af043a40e4650812d01e208e2005c001000e2d744594009800a037427a8018800f001c0e9867516de000406e84f5000e00840678010800f000400180dd09ea23bc0bd8e5111c2020446c840b02fa19dc4648e9111360fbc85340058006000400288ef16ba050c457400581ba13d42cf8580800300044b4840b000e3ebc00080090009001e00080dd000e13d400280bd0e62316c005813f11f5002e0008976800f000400280070cee19d40e9809512c5001e00089690002000c4538001000e068c2058001017a002c778840d02760fbc478400b800202f447d80010e5e303470681d30e661aec00a817912ee000406e84f5012a05ec4b183a10d31001e00380030002102c7af842707de002c03388a1180e223a005c0010816109c1f78009817a23ea003c40b1e621cba002c0030002229a001c00903a20014037800303a6054c53d4003800e000c0054007800a01bc003800903a2071c6dc8401198223341e38a96800b001c00481d1000a36e40b288cd078e05b474886850c622ed411b8bb0800b000c00281d3001738bc48e4005800a001c11f8003123a0ee40058069001a04bc07e8c0108521cbc3928c0d081624b448b8677185a1a9c48586210f8629f2006c23f08521cd436980a900d9002e0028009000e140c01f81d11ca229ec7558f7709a6390c08d400582c60744004800700de00141dc801b00190016003800b0009001e00089690006004c06e800100120034281803f002a003c0e88401000e1f040238c7301c6362c02b400f80de07442c081d714f5002600b80090916007400783fb198231cc72c801f1ab205ac83e8e91197a008c0e980251e8a1954075843916d607e411b8d32804b1a143d280c916de017c11b8b18804732f46ac816b20fa035c1008df702ce11a440a8f490281007e00b801d1d22049a00ec00112d2000402e8009002e003c1fd801d0386212a00ec00112f2002400b801d002a00044bb840b011615841dc84290e661aec398874d0e5e303433b8c350d4e15540d58ac5098d00760008962802f000c48e80031252000c49680170772002400181d108521cbc39a8733181a1af435d8e0d03a639440188b3d01f2245c3e389270bba079414682a3054205f43388b6b16622d9c53d86250c4622ec2dc40178006004e00088fa801f000400181d1001e25e4009818911ea011457f4013801207446398e3102223f0407a814f1d4e12ec01f400f801e3a4409c81110352)) (q (ReplayFast.packedGroup 1 0xc42000c00100060f0c0064001802600440008005031a0044004800b000e00040824013801603940014001801607f40004011801206a4007c0070006) (ReplayFast.packedGroup 0 0x1001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23258 : (runProg 6 (evenMask 217) (s23258,get4 s23258 0) p23258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u126 := (R u128 (R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127) 128)
  have u112 := (R u128 (R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127) 128)
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u48 := (R u112 Z2435 112)
  have good : Claims4 f s23258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4517 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z5590 u39 39) u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2719 113)⟩,⟨⟨Z172,Z4859,Z172,Z172⟩,⟨Z1005,(R (R Z6790 u16 16) u80 80),Z1005,Z1005⟩,Z1828,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z305,Z5076,Z305,Z305⟩,⟨(R u88 Z1183 88),(R (R Z7196 u16 16) u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u45 Z2084 45),Z3498⟩,⟨⟨Z504,(R Z5294 u120 120),Z504,Z504⟩,⟨Z1401,(R (R Z7546 u44 44) u108 108),Z1401,Z1401⟩,(R u113 Z2509 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4657 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1627 u16 16) u24 24),Z2787⟩,⟨⟨Z191,Z4922,Z191,Z191⟩,⟨(R u88 Z1032 88),Z6840,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1863,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z5144 u96 96) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1278,(R (R Z7403 u16 16) u80 80),Z1278,Z1278⟩,Z2172,Z3566⟩,⟨⟨Z533,(R Z5367 u96 96),Z533,Z533⟩,⟨(R u60 Z1420 60),Z7700,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2549 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R Z5718 u96 96),Z920,Z920⟩,Z1729,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z258,Z4960,Z258,Z258⟩,⟨Z1095,Z6879,Z1095,Z1095⟩,Z1943,Z3339⟩,⟨⟨Z392,Z5210,Z392,Z392⟩,⟨Z1342,(R (R Z7439 u16 16) u80 80),Z1342,Z1342⟩,Z2233,Z3645⟩,⟨⟨Z557,(R (R Z5446 u39 39) u103 103),Z557,Z557⟩,⟨Z1447,(R (R Z7741 u44 44) u108 108),Z1447,Z1447⟩,(R u49 Z2590 49),(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4805 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R (R (R Z5819 u39 39) u103 103) u120 120),Z970,Z970⟩,Z1765,(R u126 Z2979 126)⟩,⟨⟨Z286,(R (R (R Z5004 u39 39) u96 96) u103 103),Z286,Z286⟩,⟨Z1140,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1140,Z1140⟩,(R Z1974 u110 110),Z3437⟩,⟨⟨Z475,Z5249,Z475,Z475⟩,⟨Z1368,(R (R Z7462 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2334 45),Z3718⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5521 u96 96),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z7801 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u60 Z2645 60),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4558 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z722 u77 77) u110 110),(R (R (R Z5600 u39 39) u96 96) u103 103),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,(R u29 Z1556 29),Z2738⟩,⟨⟨Z177,(R (R Z4876 u39 39) u103 103),Z177,Z177⟩,⟨(R Z1014 u24 24),(R (R Z6799 u44 44) u108 108),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1837,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z323 u39 39),(R (R Z5094 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1228 88),(R (R Z7296 u16 16) u80 80),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u109 Z2121 109),Z3506⟩,⟨⟨Z508,Z5317,Z508,Z508⟩,⟨Z1406,Z7584,Z1406,Z1406⟩,(R u113 Z2513 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5672 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u63 Z2802 63)⟩,⟨⟨(R u1 Z207 1),(R Z4933 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1039,Z6848,Z1039,Z1039⟩,(R Z1868 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z360,(R (R Z5165 u39 39) u103 103),Z360,Z360⟩,⟨(R u93 Z1292 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2185 u108 108) u110 110),Z3589⟩,⟨⟨Z542,(R (R (R Z5393 u39 39) u103 103) u120 120),Z542,Z542⟩,⟨Z1424,Z7708,Z1424,Z1424⟩,(R u113 Z2553 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4768,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),Z926,Z926⟩,Z1749,(R u113 Z2921 113)⟩,⟨⟨Z263,(R (R Z4971 u39 39) u103 103),Z263,Z263⟩,⟨(R Z1119 u24 24),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1951,Z3357⟩,⟨⟨(R u1 Z408 1),(R (R Z5214 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R (R Z7445 u16 16) u80 80),Z1348,Z1348⟩,(R Z2238 u108 108),Z3668⟩,⟨⟨Z561,(R (R Z5460 u96 96) u120 120),Z561,Z561⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z7750 u44 44) u108 108),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u113 Z2604 113),(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4827 u96 96),Z141,Z141⟩,⟨Z985,Z6737,Z985,Z985⟩,Z1800,(R u126 Z2991 126)⟩,⟨⟨Z290,Z5023,Z290,Z290⟩,⟨Z1164,(R (R Z7130 u44 44) u108 108),Z1164,Z1164⟩,Z2042,Z3455⟩,⟨⟨Z489,(R (R (R Z5260 u39 39) u96 96) u103 103),Z489,Z489⟩,⟨Z1380,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1380,Z1380⟩,(R u63 (R u45 Z2394 45) 63),Z3735⟩,⟨⟨Z605,(R (R (R Z5534 u39 39) u96 96) u103 103),Z605,Z605⟩,⟨Z1500,(R (R Z7820 u44 44) u108 108),Z1500,Z1500⟩,Z2651,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4606 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5617 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u63 (R u29 Z1566 29) 63),(R u126 Z2768 126)⟩,⟨⟨Z182,Z4905,Z182,Z182⟩,⟨(R u88 Z1022 88),Z6812,(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1847,(R u60 Z3067 60)⟩,⟨⟨Z332,Z5121,Z332,Z332⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R Z7346 u44 44) u108 108),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,Z2156,Z3527⟩,⟨⟨Z512,Z5342,Z512,Z512⟩,⟨Z1410,(R (R Z7612 u44 44) u108 108),Z1410,Z1410⟩,(R u113 Z2519 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z5687,Z894,Z894⟩,(R u49 (R u1 Z1678 1) 49),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z232 65),Z4940,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,(R (R Z6856 u44 44) u108 108),Z1065,Z1065⟩,(R u45 Z1879 45),Z3321⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5179 u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1322,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1322,Z1322⟩,Z2209,Z3615⟩,⟨⟨Z546,Z5421,Z546,Z546⟩,⟨(R u60 Z1428 60),(R (R Z7714 u44 44) u108 108),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2557 113),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4773 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z933,(R (R Z5761 u39 39) u103 103),Z933,Z933⟩,Z1755,(R u113 Z2934 113)⟩,⟨⟨Z275,Z4981,Z275,Z275⟩,⟨(R u88 Z1125 88),(R (R Z7016 u44 44) u108 108),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1957,Z3393⟩,⟨⟨(R u65 Z446 65),(R (R Z5227 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z7450 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2298 45),Z3689⟩,⟨⟨Z565,(R (R Z5481 u39 39) u103 103),Z565,Z565⟩,⟨(R u29 Z1470 29),Z7773,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2614 113),(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨Z160,Z4831,Z160,Z160⟩,⟨Z991,(R (R Z6780 u16 16) u80 80),Z991,Z991⟩,Z1815,(R u60 Z3003 60)⟩,⟨⟨Z294,Z5057,Z294,Z294⟩,⟨(R Z1172 u24 24),Z7148,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z2052 u39 39) u48 48),Z3462⟩,⟨⟨Z496,Z5268,Z496,Z496⟩,⟨Z1389,(R (R Z7481 u16 16) u80 80),Z1389,Z1389⟩,(R u112 (R u109 Z2412 109) 112),Z3756⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5543 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z7828 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2676 u120 120) u124 124),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4626 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5632,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u93 Z1590 93),(R u126 Z2778 126)⟩,⟨⟨Z187,Z4912,Z187,Z187⟩,⟨(R u88 Z1027 88),Z6833,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1854,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R Z348 u103 103),Z5132,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,(R (R Z7379 u44 44) u108 108),Z1254,Z1254⟩,(R Z2160 u44 44),Z3540⟩,⟨⟨Z519,(R Z5363 u96 96),Z519,Z519⟩,⟨Z1414,Z7691,Z1414,Z1414⟩,(R u49 Z2525 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4751,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z901,(R Z5710 u96 96),Z901,Z901⟩,(R u113 (R u65 Z1704 65) 113),Z2846⟩,⟨⟨Z247,Z4953,Z247,Z247⟩,⟨(R u93 Z1082 93),(R (R Z6865 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z1917 109),Z3331⟩,⟨⟨(R u88 Z385 88),(R (R Z5200 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,(R (R Z7435 u16 16) u80 80),Z1333,Z1333⟩,Z2229,Z3619⟩,⟨⟨Z551,Z5433,Z551,Z551⟩,⟨(R u60 Z1432 60),Z7728,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2579 49),(R Z4034 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,(R (R Z5789 u39 39) u103 103),Z954,Z954⟩,Z1760,(R u60 Z2950 60)⟩,⟨⟨Z282,(R (R Z4994 u39 39) u103 103),Z282,Z282⟩,⟨(R u88 Z1134 88),(R (R Z7071 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1966,Z3427⟩,⟨⟨Z463,(R Z5236 u96 96),Z463,Z463⟩,⟨Z1357,(R (R Z7456 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2318 109),Z3710⟩,⟨⟨Z579,(R Z5495 u120 120),Z579,Z579⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7779 u44 44) u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2626,(R Z4238 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4849 u96 96),Z164,Z164⟩,⟨Z998,(R (R Z6785 u16 16) u80 80),Z998,Z998⟩,Z1821,(R u60 Z3009 60)⟩,⟨⟨Z298,Z5064,Z298,Z298⟩,⟨(R u88 Z1179 88),(R (R Z7181 u44 44) u108 108),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u112 Z2071 112),Z3467⟩,⟨⟨Z500,(R (R Z5285 u39 39) u103 103),Z500,Z500⟩,⟨Z1394,Z7495,Z1394,Z1394⟩,(R u49 Z2505 49),Z3769⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R (R Z5562 u39 39) u103 103) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u93 Z1532 93),(R u49 Z2682 49),Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z5592,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,Z1553,(R u113 Z2726 113)⟩,⟨⟨Z174,(R (R Z4860 u39 39) u103 103),Z174,Z174⟩,⟨Z1009,Z6793,Z1009,Z1009⟩,Z1830,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z308,(R Z5077 u96 96),Z308,Z308⟩,⟨(R u88 Z1184 88),(R (R Z7258 u44 44) u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2110 109),Z3500⟩,⟨⟨Z505,(R Z5299 u120 120),Z505,Z505⟩,⟨Z1403,(R (R Z7548 u44 44) u108 108),Z1403,Z1403⟩,(R u113 Z2510 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4678 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5659 u96 96) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z1628 u24 24) u64 64),(R u63 Z2789 63)⟩,⟨⟨Z192,Z4923,Z192,Z192⟩,⟨(R u88 Z1033 88),(R (R Z6841 u44 44) u108 108),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R Z1865 u108 108),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z353,(R (R Z5149 u39 39) u103 103),Z353,Z353⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2182,Z3570⟩,⟨⟨Z536,(R (R Z5369 u96 96) u120 120),Z536,Z536⟩,⟨Z1421,Z7701,Z1421,Z1421⟩,(R u113 Z2550 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4757 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,(R (R Z5721 u96 96) u120 120),Z921,Z921⟩,Z1730,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z260,Z4967,Z260,Z260⟩,⟨Z1114,(R (R Z6886 u16 16) u80 80),Z1114,Z1114⟩,Z1945,Z3341⟩,⟨⟨(R u88 Z395 88),(R Z5211 u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1343,(R (R Z7440 u16 16) u80 80),Z1343,Z1343⟩,Z2235,Z3649⟩,⟨⟨Z558,Z5448,Z558,Z558⟩,⟨Z1453,Z7745,Z1453,Z1453⟩,(R u49 Z2591 49),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R (R Z5824 u39 39) u103 103) u120 120),Z979,Z979⟩,(R Z1788 u39 39),Z2982⟩,⟨⟨Z287,(R Z5005 u96 96),Z287,Z287⟩,⟨Z1146,(R (R Z7078 u16 16) u80 80),Z1146,Z1146⟩,(R Z1975 u110 110),Z3451⟩,⟨⟨Z478,(R (R Z5250 u39 39) u103 103),Z478,Z478⟩,⟨Z1374,(R (R Z7464 u16 16) u80 80),Z1374,Z1374⟩,(R u45 Z2336 45),Z3719⟩,⟨⟨Z593,(R (R Z5524 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1490 93),Z7813,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u60 Z2646 60),(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4559 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R Z5601 u96 96),Z724,Z724⟩,(R u63 (R u29 Z1557 29) 63),Z2746⟩,⟨⟨Z178,(R (R Z4877 u39 39) u103 103),Z178,Z178⟩,⟨(R Z1015 u24 24),Z6800,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z1839 u44 44),(R u60 Z3054 60)⟩,⟨⟨Z328,(R (R Z5107 u39 39) u103 103),Z328,Z328⟩,⟨(R u88 Z1230 88),(R (R Z7298 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u109 Z2122 109),Z3512⟩,⟨⟨Z509,Z5330,Z509,Z509⟩,⟨Z1407,Z7586,Z1407,Z1407⟩,(R u113 Z2514 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5680 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u63 Z2805 63)⟩,⟨⟨(R u65 Z221 65),Z4937,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R (R Z6849 u44 44) u108 108),Z1042,Z1042⟩,(R Z1869 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z366,(R (R Z5166 u39 39) u103 103),Z366,Z366⟩,⟨(R u93 Z1293 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2187 u110 110),Z3591⟩,⟨⟨Z543,Z5397,Z543,Z543⟩,⟨Z1425,Z7710,Z1425,Z1425⟩,(R u113 Z2554 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,(R (R Z5734 u96 96) u120 120),Z930,Z930⟩,Z1750,(R u113 Z2927 113)⟩,⟨⟨Z264,Z4973,Z264,Z264⟩,⟨(R Z1121 u24 24),Z6988,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1953,Z3384⟩,⟨⟨(R u65 Z434 65),Z5216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1349,Z1349⟩,(R Z2239 u108 108),Z3671⟩,⟨⟨Z562,(R (R Z5465 u39 39) u103 103),Z562,Z562⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7752 u44 44) u108 108),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2605 113),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨Z152,Z4828,Z152,Z152⟩,⟨Z986,(R (R Z6741 u44 44) u108 108),Z986,Z986⟩,(R Z1812 u103 103),(R Z2996 u124 124)⟩,⟨⟨Z291,(R (R Z5029 u39 39) u103 103),Z291,Z291⟩,⟨Z1167,Z7133,Z1167,Z1167⟩,Z2046,Z3456⟩,⟨⟨Z491,(R Z5261 u96 96),Z491,Z491⟩,⟨Z1382,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1382,Z1382⟩,(R u45 Z2395 45),Z3738⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5535 u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z7821 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2664,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4622 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5625 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u29 Z1567 29),(R u126 Z2769 126)⟩,⟨⟨Z183,Z4907,Z183,Z183⟩,⟨Z1023,Z6830,Z1023,Z1023⟩,Z1848,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z334,(R Z5123 u120 120),Z334,Z334⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R Z7355 u44 44) u108 108),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,(R Z2157 u44 44),Z3528⟩,⟨⟨Z513,(R Z5348 u120 120),Z513,Z513⟩,⟨Z1411,Z7628,Z1411,Z1411⟩,(R u113 Z2521 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,(R Z5689 u120 120),Z896,Z896⟩,(R u49 (R u1 Z1679 1) 49),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z233 65),(R Z4941 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z6860,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1894 u39 39),Z3323⟩,⟨⟨Z380,Z5195,Z380,Z380⟩,⟨Z1327,(R (R Z7417 u16 16) u80 80),Z1327,Z1327⟩,(R Z2210 u44 44),Z3616⟩,⟨⟨Z547,(R (R Z5423 u39 39) u103 103),Z547,Z547⟩,⟨(R u60 Z1429 60),(R (R Z7715 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2558 113),(R (R Z4017 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z5762 u39 39) u103 103),Z934,Z934⟩,Z1756,(R Z2942 u125 125)⟩,⟨⟨Z276,(R (R Z4983 u39 39) u103 103),Z276,Z276⟩,⟨Z1131,(R (R Z7018 u44 44) u108 108),Z1131,Z1131⟩,Z1960,Z3395⟩,⟨⟨(R u65 Z447 65),Z5229,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z7453 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2302 45),Z3691⟩,⟨⟨Z567,(R (R Z5482 u39 39) u103 103),Z567,Z567⟩,⟨(R u29 Z1473 29),(R (R Z7776 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2615 113),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨Z161,(R Z4838 u96 96),Z161,Z161⟩,⟨Z992,(R (R Z6782 u16 16) u80 80),Z992,Z992⟩,(R Z1817 u103 103),(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z295,Z5058,Z295,Z295⟩,⟨(R u88 Z1175 88),(R (R Z7152 u44 44) u108 108),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R (R Z2055 u39 39) u48 48),Z3463⟩,⟨⟨Z497,(R (R Z5269 u39 39) u103 103),Z497,Z497⟩,⟨Z1390,(R (R Z7486 u16 16) u80 80),Z1390,Z1390⟩,(R u109 Z2421 109),Z3763⟩,⟨⟨Z671,(R (R Z5551 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R Z7830 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2678 u124 124),(R Z4406 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4627 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z5639 u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u93 Z1591 93),Z2779⟩,⟨⟨Z188,(R (R Z4913 u39 39) u103 103),Z188,Z188⟩,⟨(R u88 Z1028 88),Z6834,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1856,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z349 u103 103),(R Z5138 u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z7381 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2162 u44 44),Z3555⟩,⟨⟨Z521,(R Z5364 u96 96),Z521,Z521⟩,⟨(R u60 Z1417 60),Z7697,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2529 49),Z3864⟩⟩,⟨⟨⟨Z87,Z4752,Z87,Z87⟩,⟨Z906,(R Z5711 u96 96),Z906,Z906⟩,(R u113 (R u65 Z1705 65) 113),Z2852⟩,⟨⟨Z249,Z4954,Z249,Z249⟩,⟨(R u93 Z1083 93),(R (R Z6866 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1920 u103 103),Z3333⟩,⟨⟨Z386,Z5202,Z386,Z386⟩,⟨Z1336,(R (R Z7436 u16 16) u80 80),Z1336,Z1336⟩,Z2230,Z3620⟩,⟨⟨Z554,(R (R Z5435 u39 39) u103 103),Z554,Z554⟩,⟨(R u60 Z1433 60),(R (R Z7734 u44 44) u108 108),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2586 49),Z4054⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4788 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,(R (R Z5790 u39 39) u103 103),Z959,Z959⟩,Z1761,(R u60 Z2961 60)⟩,⟨⟨Z283,Z4996,Z283,Z283⟩,⟨(R u88 Z1135 88),(R (R Z7072 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1969,Z3432⟩,⟨⟨Z466,(R (R Z5239 u39 39) u103 103),Z466,Z466⟩,⟨Z1358,(R (R Z7457 u16 16) u80 80),Z1358,Z1358⟩,(R u109 Z2319 109),Z3713⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5511,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z7792,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2628,Z4273⟩⟩,⟨⟨⟨Z165,(R Z4850 u96 96),Z165,Z165⟩,⟨Z999,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z999,Z999⟩,Z1822,(R u63 Z3018 63)⟩,⟨⟨Z299,(R (R Z5065 u39 39) u103 103),Z299,Z299⟩,⟨(R u88 Z1180 88),(R (R Z7191 u16 16) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u112 Z2074 112),Z3488⟩,⟨⟨Z501,(R (R Z5286 u39 39) u103 103),Z501,Z501⟩,⟨Z1395,Z7513,Z1395,Z1395⟩,(R u113 Z2506 113),Z3773⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5568 u120 120),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2708 113),(R (R Z4482 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R Z5598 u96 96),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,(R u29 Z1554 29),(R Z2731 u125 125)⟩,⟨⟨Z175,Z4861,Z175,Z175⟩,⟨(R Z1010 u24 24),Z6795,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1831,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z314,(R (R Z5080 u39 39) u103 103),Z314,Z314⟩,⟨Z1187,(R (R Z7265 u44 44) u108 108),Z1187,Z1187⟩,(R u109 Z2115 109),Z3501⟩,⟨⟨Z506,Z5314,Z506,Z506⟩,⟨Z1404,Z7579,Z1404,Z1404⟩,(R u113 Z2511 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4734,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5664 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1629 u16 16) u64 64),(R u63 Z2792 63)⟩,⟨⟨Z193,Z4928,Z193,Z193⟩,⟨(R u88 Z1034 88),Z6842,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R Z1866 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z354,(R Z5153 u120 120),Z354,Z354⟩,⟨(R u93 Z1286 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2183 u108 108) u110 110),Z3572⟩,⟨⟨Z539,(R (R Z5374 u39 39) u103 103),Z539,Z539⟩,⟨(R u60 Z1422 60),(R (R Z7705 u44 44) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2551 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4760 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,(R (R (R Z5725 u39 39) u96 96) u103 103),Z923,Z923⟩,Z1735,(R u49 Z2908 49)⟩,⟨⟨Z261,(R Z4968 u96 96),Z261,Z261⟩,⟨(R Z1116 u24 24),(R (R Z6935 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1946,Z3351⟩,⟨⟨(R u88 Z398 88),Z5212,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1345,(R (R Z7441 u16 16) u80 80),Z1345,Z1345⟩,(R Z2236 u108 108),Z3656⟩,⟨⟨Z559,(R Z5454 u96 96),Z559,Z559⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z7748 u44 44) u108 108),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u113 Z2602 113),Z4151⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R (R Z6716 u16 16) u80 80),Z980,Z980⟩,(R Z1791 u39 39),(R u126 Z2989 126)⟩,⟨⟨Z288,(R (R Z5013 u39 39) u103 103),Z288,Z288⟩,⟨Z1148,Z7120,Z1148,Z1148⟩,(R Z1976 u110 110),Z3452⟩,⟨⟨Z486,(R Z5254 u120 120),Z486,Z486⟩,⟨Z1375,(R (R Z7465 u16 16) u80 80),Z1375,Z1375⟩,(R u45 Z2338 45),Z3722⟩,⟨⟨Z594,(R Z5532 u96 96),Z594,Z594⟩,⟨(R u93 Z1493 93),(R (R Z7818 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2647,(R (R Z4339 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4560 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5609 u39 39) u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u29 Z1564 29),Z2747⟩,⟨⟨Z180,(R (R (R Z4879 u39 39) u103 103) u120 120),Z180,Z180⟩,⟨(R u88 Z1020 88),Z6807,(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R Z1844 u44 44),(R u60 Z3056 60)⟩,⟨⟨Z329,(R Z5116 u96 96),Z329,Z329⟩,⟨(R u88 Z1233 88),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2133,Z3521⟩,⟨⟨Z510,(R (R Z5332 u39 39) u103 103),Z510,Z510⟩,⟨Z1408,(R (R Z7590 u44 44) u108 108),Z1408,Z1408⟩,(R u113 Z2515 113),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5681 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z226 65),Z4938,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),Z6850,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1870 u108 108),Z3317⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z5168 u39 39) u103 103) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1304,(R (R Z7414 u16 16) u80 80),Z1304,Z1304⟩,(R (R Z2188 u108 108) u110 110),Z3613⟩,⟨⟨Z544,(R Z5399 u120 120),Z544,Z544⟩,⟨(R u60 Z1426 60),(R (R Z7712 u44 44) u108 108),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2555 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4770,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z931,(R (R Z5739 u96 96) u120 120),Z931,Z931⟩,Z1751,(R u113 Z2928 113)⟩,⟨⟨Z265,Z4979,Z265,Z265⟩,⟨(R u88 Z1122 88),(R (R Z6994 u44 44) u108 108),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1954,Z3385⟩,⟨⟨(R u65 Z440 65),(R Z5218 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z7447 u16 16) u80 80),Z1350,Z1350⟩,(R Z2240 u108 108),Z3672⟩,⟨⟨Z563,Z5467,Z563,Z563⟩,⟨(R u29 Z1468 29),Z7755,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2612 113),Z4198⟩⟩,⟨⟨⟨Z158,Z4829,Z158,Z158⟩,⟨Z988,(R (R Z6757 u44 44) u108 108),Z988,Z988⟩,(R Z1813 u103 103),Z2999⟩,⟨⟨Z292,(R (R Z5030 u39 39) u103 103),Z292,Z292⟩,⟨(R Z1169 u24 24),(R (R Z7138 u44 44) u108 108),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2049,Z3458⟩,⟨⟨Z492,(R Z5262 u96 96),Z492,Z492⟩,⟨Z1383,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1383,Z1383⟩,(R u63 (R u45 Z2398 45) 63),Z3739⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5538 u96 96) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z7823 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2670,(R (R Z4390 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4623 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z5626 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u63 (R u29 Z1568 29) 63),Z2770⟩,⟨⟨Z184,(R Z4910 u96 96),Z184,Z184⟩,⟨Z1024,Z6831,Z1024,Z1024⟩,Z1850,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z340,(R Z5127 u96 96),Z340,Z340⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R Z7370 u44 44) u108 108),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,(R Z2158 u44 44),Z3531⟩,⟨⟨Z516,Z5353,Z516,Z516⟩,⟨Z1412,Z7688,Z1412,Z1412⟩,Z2522,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4743 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z898,(R Z5694 u120 120),Z898,Z898⟩,(R u113 (R u65 Z1695 65) 113),Z2841⟩,⟨⟨(R u65 Z239 65),Z4943,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1076 93),(R (R Z6863 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z1905 109),Z3325⟩,⟨⟨(R u88 Z382 88),(R Z5197 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1329,(R (R Z7419 u16 16) u80 80),Z1329,Z1329⟩,(R Z2211 u44 44),Z3617⟩,⟨⟨Z548,Z5425,Z548,Z548⟩,⟨Z1430,(R (R Z7716 u44 44) u108 108),Z1430,Z1430⟩,Z2575,(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4775,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R (R Z5764 u39 39) u103 103) u120 120),Z936,Z936⟩,Z1758,Z2946⟩,⟨⟨Z277,(R Z4991 u96 96),Z277,Z277⟩,⟨(R u88 Z1132 88),(R (R Z7053 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1962,Z3397⟩,⟨⟨(R Z455 u77 77),(R Z5231 u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1355,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1355,Z1355⟩,(R u45 Z2303 45),Z3707⟩,⟨⟨Z568,(R (R (R Z5484 u39 39) u103 103) u120 120),Z568,Z568⟩,⟨(R u29 Z1474 29),(R (R Z7777 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2616 113),Z4226⟩⟩,⟨⟨⟨Z162,(R (R Z4841 u39 39) u103 103),Z162,Z162⟩,⟨Z993,(R (R Z6783 u16 16) u80 80),Z993,Z993⟩,Z1818,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z296,Z5060,Z296,Z296⟩,⟨(R u88 Z1177 88),(R (R Z7154 u44 44) u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u112 Z2067 112),Z3464⟩,⟨⟨Z498,(R Z5273 u120 120),Z498,Z498⟩,⟨Z1392,Z7490,Z1392,Z1392⟩,(R u128 (R u112 Z2469 112) 128),Z3765⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5559 u39 39) u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z7838,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2679 u120 120) u124 124),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4634 u39 39) u103 103) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z776 u77 77),(R Z5654 u96 96),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u93 Z1593 93),(R u126 Z2780 126)⟩,⟨⟨Z189,(R Z4917 u120 120),Z189,Z189⟩,⟨Z1029,Z6835,Z1029,Z1029⟩,Z1857,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5140 u39 39) u96 96) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2170,Z3559⟩,⟨⟨Z522,(R (R (R Z5365 u39 39) u96 96) u103 103),Z522,Z522⟩,⟨Z1418,(R (R Z7698 u44 44) u108 108),Z1418,Z1418⟩,(R u49 Z2531 49),Z3866⟩⟩,⟨⟨⟨Z88,Z4754,Z88,Z88⟩,⟨Z907,(R (R Z5713 u96 96) u120 120),Z907,Z907⟩,Z1712,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z255,Z4957,Z255,Z255⟩,⟨(R u93 Z1088 93),(R (R Z6867 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1924,Z3335⟩,⟨⟨(R u88 Z389 88),(R Z5204 u120 120),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1337,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z1337,Z1337⟩,Z2231,Z3639⟩,⟨⟨Z555,Z5437,Z555,Z555⟩,⟨Z1441,Z7735,Z1441,Z1441⟩,(R u49 Z2587 49),Z4066⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R (R Z5792 u39 39) u103 103) u120 120),Z960,Z960⟩,Z1762,(R u60 Z2962 60)⟩,⟨⟨Z284,(R Z5002 u96 96),Z284,Z284⟩,⟨(R u88 Z1136 88),(R (R Z7073 u16 16) u80 80),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z1971 u110 110),Z3433⟩,⟨⟨Z471,Z5241,Z471,Z471⟩,⟨Z1359,(R (R Z7459 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2322 109),Z3715⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5513 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z7797 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u60 Z2639 60),Z4275⟩⟩,⟨⟨⟨Z166,(R (R (R Z4851 u39 39) u96 96) u103 103),Z166,Z166⟩,⟨Z1003,(R (R Z6787 u16 16) u80 80),Z1003,Z1003⟩,Z1824,Z3041⟩,⟨⟨Z300,Z5067,Z300,Z300⟩,⟨(R u88 Z1181 88),(R (R Z7194 u16 16) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R (R Z2079 u103 103) u120 120),Z3489⟩,⟨⟨Z502,(R (R (R Z5288 u39 39) u103 103) u120 120),Z502,Z502⟩,⟨Z1396,Z7516,Z1396,Z1396⟩,(R u113 Z2507 113),Z3774⟩,⟨⟨(R Z696 u13 13),(R Z5573 u120 120),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u93 Z1534 93),(R u113 Z2713 113),(R (R Z4483 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R Z5599 u96 96),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R u29 Z1555 29),Z2734⟩,⟨⟨Z176,(R (R Z4868 u39 39) u103 103),Z176,Z176⟩,⟨(R Z1011 u24 24),Z6797,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1834,(R Z3049 u124 124)⟩,⟨⟨(R Z322 u39 39),(R Z5084 u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1200,(R (R Z7294 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2116 109),Z3505⟩,⟨⟨Z507,(R Z5316 u96 96),Z507,Z507⟩,⟨Z1405,Z7582,Z1405,Z1405⟩,(R u113 Z2512 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u63 Z2796 63)⟩,⟨⟨(R u1 Z195 1),(R (R Z4929 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,Z6845,Z1035,Z1035⟩,Z1867,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z357,(R (R Z5157 u39 39) u103 103),Z357,Z357⟩,⟨(R u93 Z1287 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2184 u108 108) u110 110),Z3575⟩,⟨⟨Z541,(R (R Z5391 u39 39) u103 103),Z541,Z541⟩,⟨(R u60 Z1423 60),Z7706,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2552 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,(R (R (R Z5726 u39 39) u96 96) u103 103),Z924,Z924⟩,Z1736,(R Z2916 u61 61)⟩,⟨⟨Z262,Z4970,Z262,Z262⟩,⟨(R Z1118 u24 24),(R (R Z6938 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1948,Z3352⟩,⟨⟨(R Z401 u80 80),Z5213,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,(R (R Z7444 u16 16) u80 80),Z1347,Z1347⟩,(R Z2237 u108 108),Z3660⟩,⟨⟨Z560,(R (R (R Z5456 u39 39) u96 96) u103 103),Z560,Z560⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z7749 u44 44) u108 108),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u113 Z2603 113),(R (R Z4157 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z4818 u39 39) u103 103),Z139,Z139⟩,⟨Z983,(R (R Z6733 u16 16) u80 80),Z983,Z983⟩,Z1799,(R u126 Z2990 126)⟩,⟨⟨Z289,(R (R Z5021 u39 39) u103 103),Z289,Z289⟩,⟨Z1161,Z7124,Z1161,Z1161⟩,Z2030,Z3454⟩,⟨⟨Z488,(R Z5259 u96 96),Z488,Z488⟩,⟨Z1376,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1376,Z1376⟩,Z2382,Z3733⟩,⟨⟨Z599,(R Z5533 u96 96),Z599,Z599⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7819 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u60 Z2648 60),(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4591 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5611,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u29 Z1565 29),Z2750⟩,⟨⟨Z181,Z4904,Z181,Z181⟩,⟨(R u88 Z1021 88),(R (R Z6811 u44 44) u108 108),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1845,(R u60 Z3061 60)⟩,⟨⟨Z331,(R (R Z5119 u39 39) u103 103),Z331,Z331⟩,⟨(R u88 Z1239 88),(R (R Z7304 u16 16) u80 80),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2136,Z3524⟩,⟨⟨Z511,(R Z5341 u96 96),Z511,Z511⟩,⟨Z1409,(R (R Z7605 u44 44) u108 108),Z1409,Z1409⟩,(R u113 Z2517 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4740 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R (R Z5683 u39 39) u103 103) u120 120),Z883,Z883⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u65 Z227 65),Z4939,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1050 29),Z6853,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1871,Z3318⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5174 u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1307,(R (R Z7415 u16 16) u80 80),Z1307,Z1307⟩,Z2189,Z3614⟩,⟨⟨Z545,(R Z5404 u120 120),Z545,Z545⟩,⟨Z1427,(R (R Z7713 u44 44) u108 108),Z1427,Z1427⟩,(R u113 Z2556 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4771,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z932,(R (R Z5753 u39 39) u103 103),Z932,Z932⟩,Z1753,(R u113 Z2933 113)⟩,⟨⟨Z267,(R Z4980 u96 96),Z267,Z267⟩,⟨(R u88 Z1124 88),(R (R Z7009 u44 44) u108 108),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1956,Z3392⟩,⟨⟨(R u65 Z441 65),(R Z5224 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R (R Z7449 u16 16) u80 80),Z1352,Z1352⟩,(R u45 Z2297 45),Z3675⟩,⟨⟨Z564,(R (R Z5473 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1469 29),(R (R Z7769 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2613 113),Z4202⟩⟩,⟨⟨⟨Z159,(R (R Z4830 u39 39) u103 103),Z159,Z159⟩,⟨Z989,(R (R Z6772 u44 44) u108 108),Z989,Z989⟩,(R Z1814 u103 103),(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z293,(R (R (R Z5032 u39 39) u103 103) u120 120),Z293,Z293⟩,⟨(R Z1170 u24 24),Z7141,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z2051 u39 39) u48 48),Z3460⟩,⟨⟨Z495,(R (R Z5264 u96 96) u120 120),Z495,Z495⟩,⟨Z1388,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1388,Z1388⟩,(R u112 (R u109 Z2409 109) 112),Z3741⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5542,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z7827 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4391 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4625 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R (R Z5628 u39 39) u103 103) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u63 (R u29 Z1569 29) 63),(R u126 Z2777 126)⟩,⟨⟨Z185,Z4911,Z185,Z185⟩,⟨(R u88 Z1026 88),(R (R Z6832 u44 44) u108 108),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1851,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z343,(R (R Z5130 u39 39) u103 103),Z343,Z343⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z7377 u44 44) u108 108),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,(R Z2159 u44 44),Z3536⟩,⟨⟨Z518,Z5357,Z518,Z518⟩,⟨Z1413,Z7689,Z1413,Z1413⟩,(R u49 Z2524 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z900,(R (R (R Z5709 u39 39) u96 96) u103 103),Z900,Z900⟩,(R u113 (R u65 Z1701 65) 113),Z2843⟩,⟨⟨(R Z244 u77 77),(R (R Z4944 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1077 93),(R (R Z6864 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z1906 109),Z3327⟩,⟨⟨Z383,Z5199,Z383,Z383⟩,⟨Z1330,(R (R Z7420 u16 16) u80 80),Z1330,Z1330⟩,(R Z2212 u44 44),Z3618⟩,⟨⟨Z550,(R Z5432 u96 96),Z550,Z550⟩,⟨(R u60 Z1431 60),Z7719,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2578 49),(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4776 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,(R Z5775 u120 120),Z941,Z941⟩,Z1759,(R u60 Z2949 60)⟩,⟨⟨Z281,Z4993,Z281,Z281⟩,⟨(R u88 Z1133 88),Z7060,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1963,Z3422⟩,⟨⟨Z459,Z5235,Z459,Z459⟩,⟨Z1356,(R (R Z7455 u16 16) u80 80),Z1356,Z1356⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3708⟩,⟨⟨Z573,(R Z5490 u120 120),Z573,Z573⟩,⟨(R u29 Z1477 29),(R (R Z7778 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2617 113),Z4230⟩⟩,⟨⟨⟨Z163,Z4842,Z163,Z163⟩,⟨Z997,(R (R Z6784 u16 16) u80 80),Z997,Z997⟩,Z1819,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z297,(R Z5062 u96 96),Z297,Z297⟩,⟨(R u88 Z1178 88),Z7168,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2069,Z3465⟩,⟨⟨Z499,(R (R Z5277 u39 39) u103 103),Z499,Z499⟩,⟨Z1393,(R (R Z7494 u44 44) u108 108),Z1393,Z1393⟩,(R u112 (R (R (R Z2483 u80 80) u108 108) u110 110) 112),Z3767⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5560 u39 39) u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u93 Z1531 93),(R (R Z2680 u120 120) u124 124),(R (R Z4439 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4635 u39 39) u103 103) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1604 u96 96) u127 127),(R Z2783 u120 120)⟩,⟨⟨Z190,Z4921,Z190,Z190⟩,⟨Z1031,Z6839,Z1031,Z1031⟩,Z1860,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R Z351 u103 103),(R Z5141 u96 96),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1261 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2171,Z3564⟩,⟨⟨Z531,(R Z5366 u96 96),Z531,Z531⟩,⟨Z1419,Z7699,Z1419,Z1419⟩,(R u49 Z2532 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4755,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,(R (R (R Z5717 u39 39) u96 96) u103 103),Z908,Z908⟩,Z1723,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z256,(R (R Z4958 u39 39) u103 103),Z256,Z256⟩,⟨Z1091,Z6874,Z1091,Z1091⟩,Z1940,Z3337⟩,⟨⟨(R u88 Z391 88),Z5209,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R (R Z7438 u16 16) u80 80),Z1341,Z1341⟩,Z2232,Z3642⟩,⟨⟨Z556,(R Z5443 u96 96),Z556,Z556⟩,⟨Z1442,Z7738,Z1442,Z1442⟩,(R u49 Z2588 49),Z4074⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4803,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R (R Z5817 u39 39) u103 103),Z967,Z967⟩,Z1763,(R u126 Z2978 126)⟩,⟨⟨Z285,(R Z5003 u96 96),Z285,Z285⟩,⟨(R u88 Z1137 88),(R (R Z7074 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R Z1972 u110 110),Z3434⟩,⟨⟨Z472,(R Z5243 u120 120),Z472,Z472⟩,⟨Z1360,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1360,Z1360⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3716⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5515,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z7799 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2644,(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨Z167,(R Z4852 u96 96),Z167,Z167⟩,⟨Z1004,(R (R Z6788 u16 16) u80 80),Z1004,Z1004⟩,Z1825,Z3045⟩,⟨⟨Z302,(R Z5069 u120 120),Z302,Z302⟩,⟨(R u88 Z1182 88),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2083,Z3495⟩,⟨⟨Z503,Z5292,Z503,Z503⟩,⟨Z1400,Z7518,Z1400,Z1400⟩,(R u113 Z2508 113),Z3793⟩,⟨⟨Z714,(R Z5587 u96 96),Z714,Z714⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2714 113),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23258 ok23258)
