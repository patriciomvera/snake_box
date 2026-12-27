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
private def s25453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 7674674287159932289060) (lf 57349)) (node (lf 1368227) (lf 819738702581776408) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1008906379606097974) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 1134996726496591896) (lf 8707908145663846449220) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 1008892086894460956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 138546921832526) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 8560172030501967134728) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108525670547) (lf 963864889196724268) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 100066833449014) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764505) (lf 747682759824424974) (lf 119311441764505) (lf 119311441764505)) (node (lf 1139548160517701820) (lf 8781623034677966864398) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48930482233353) (lf 117653516173379) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094009373) (lf 1008901980485648430) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 882796796832153638) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 9002947939163911618582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3514795) (lf 9003074048749571244070) (lf 872488965)) (node (lf 10847144907794593103878) (lf 954846692342661144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162573) (lf 954868682575216704) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 85766739353628) (lf 9003074076237361938520) (lf 11610988683)) (node (lf 855780147877691534) (lf 7822230222052832739358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 698136016694919176) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 8781713103371979554824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957885309060) (lf 98960878886964) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655861) (lf 117659019493462) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 828747553519894548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 925793) (lf 1044916484389994516) (lf 925793) (lf 925793))) (node (node (lf 828746454143238280) (lf 117658683949142) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 1135002771931398190) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 138002668585008) (lf 843877) (lf 843877)) (node (lf 3309875) (lf 972868784883023904) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1098992666072973360) (lf 13221601413)) (node (lf 101716168319113) (lf 864783497901375516) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629957) (lf 116555749425224) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 9002677715489687502856) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 810737553727979550) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 9298077834343338311710) (lf 12282405043) (lf 12282405043)) (node (lf 12617996333166656897046) (lf 1130522262853320712) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 135805122822326) (lf 9003074034455920082956) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 87421443301511) (lf 963870386754863158) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 94565516771372) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 82471626866710) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 9076680871163843870740) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 702645112269930520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543137) (lf 918833288486420532) (lf 4362543137) (lf 4362543137)) (node (lf 1876069) (lf 1130517868027969592) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 972885277557686304) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134610055) (lf 734173610880778264) (lf 8560226100085774745656) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 864776897878818844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434573) (lf 954875279644983372) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040902830) (lf 738665108900970504) (lf 16040902830) (lf 16040902830))) (node (node (lf 10134659219) (lf 86869874860062) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 94569275195436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 85221546786828) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 6125057700878335901710) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 105564056043584) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7822230230848925761582) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 129752774836256) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 747680004737122326) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459926) (lf 92369178312728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 864791192469504054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1130538759554515012) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 1099008059235991584) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 9002947946860493013028) (lf 1106053)) (node (lf 10773348923200854310916) (lf 864774699795087384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 1135007170112225334) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 734173611149213724) (lf 9076861041537218084932) (lf 9597722763)) (node (lf 26941189316623) (lf 774711505488019486) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 1135023662652325972) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 11275206728) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647448) (lf 1130517865209397262) (lf 119311374647448) (lf 119311374647448)) (node (lf 1040509) (lf 9076870019049658892302) (lf 1040509) (lf 1040509))) (node (node (lf 84628054252200188107210760) (lf 138546787237955) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559213) (lf 918829986730311726) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 1130522264866586662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8781695096670051434518) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1071957873766367280) (lf 1409392645)) (node (lf 96218610196615) (lf 1008889887871205400) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827885064449117683724) (lf 9298167925027583557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 8559928836122088685576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 954848888547205148) (lf 8781713156148537688168) (lf 13758472325)) (node (lf 1071961176664227982) (lf 810734802801426462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 1130485978969063432) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 7969633027961332547596) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836387863) (lf 954862082686738484) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 138549740404848) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 972862741596012564) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 738671705970737172) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850651272) (lf 1135030262339436640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 138004279394352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 101158828245024) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 1071975465952673840) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 92369446748188) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707800064226900869260) (lf 1135024762163740744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 7674521149379438624776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 864777994370547742) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 954849989938020382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1130533257969762312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913369) (lf 9002677718788222386190) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 100066497904694) (lf 118207768879239) (lf 118207768879239)) (node (lf 833265998702641304) (lf 7822338316140471222316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 6420178589958019465240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 9298113875234985246772) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 1130538758749208632) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 1107993268392067104) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 810737553325326360) (lf 9002983986652628320312) (lf 1368199)) (node (lf 33538393350181) (lf 85769423749148) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 1008918475173527628) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 8707610875103090622472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 100066833752118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 95668786495534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 972862741059141644) (lf 53332287348809) (lf 53332287348809)) (node (lf 729145) (lf 8781388847497343172622) (lf 729145) (lf 729145))) (node (node (lf 48929945346069) (lf 117653516124227) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 819750794525327406) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 747687708499165220) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 828744798566744086) (lf 3359007) (lf 3359007))) (node (node (lf 53328528793629) (lf 8264916047727113371672) (lf 53328528793629) (lf 53328528793629)) (node (lf 125358017388676) (lf 1008906378532159542) (lf 125358017388676) (lf 125358017388676)) (node (lf 1892455) (lf 1062963871671484496) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 747687701318516772) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 9076861023945032040484) (lf 1138823)) (node (lf 125906229469349) (lf 1134990677303164952) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101460473106039078920) (lf 105561572573248) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 128108541542568) (lf 1108015258624950299) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 61026049810447) (lf 1134999475678314526) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 117656200806486) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9002947931467330224136) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 95668451278894) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1135019267558703180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1130531059349127182) (lf 761939) (lf 761939)) (node (lf 1040481) (lf 8707538824106122330132) (lf 1040481) (lf 1040481))) (node (node (lf 119307280507029) (lf 116555749425219) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 1008901980485697582) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 1071947981182058534) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 9076870023447705403414) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 1044942872669356080) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 756691609286066204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 1135012667670364224) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 5534689829625983565832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7527046286980775231620) (lf 85769423708188) (lf 9076870070726705397868) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 7527136360068471586846) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 738667307118886924) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 98963563241524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 783720900679024684) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 8707610881700160389140) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 138546787516483) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 138004682096688) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 129749620228128) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1071986461069115440) (lf 2617319431)) (node (lf 1044936279962452104) (lf 783712104586002460) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028331806735) (lf 123153758814280) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 9002686722688942260232) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026907785) (lf 954849988058832926) (lf 14026907785) (lf 14026907785)) (node (lf 64325255864341) (lf 1008893185466564638) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967054551) (lf 1130537656016338952) (lf 14967054551) (lf 14967054551)) (node (lf 974905) (lf 8781325797102559870990) (lf 974905) (lf 974905))) (node (node (lf 100615985488007) (lf 105558351306816) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 954857686519414828) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1071941933532561430) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 828744798566613014) (lf 3195157) (lf 3195157))) (node (node (lf 18144022421519) (lf 774711505085366296) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953551032) (lf 9298167918430513791028) (lf 12953551032) (lf 12953551032)) (node (lf 7852564517) (lf 1130522266879852612) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 1062968266563715104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989884648439812) (lf 918817891968114712) (lf 9076861034940148318264) (lf 1188989884648439812)) (node (lf 59926403915789) (lf 918820093407363100) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 116555749425230) (lf 15101206733) (lf 15101206733)) (node (lf 7584211025) (lf 1044909887320358920) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 11275624560) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 95668786823214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 1071941932861472780) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 972855590743572494) (lf 2072827) (lf 2072827))) (node (node (lf 31337759301641) (lf 112161125417036) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 882795697320525860) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 1071939182068629526) (lf 3490079) (lf 3490079))) (node (node (lf 35736342732825) (lf 6715398552731947221016) (lf 35736342732825) (lf 35736342732825)) (node (lf 1884374) (lf 7896125297933001785398) (lf 1884374) (lf 1884374)) (node (lf 7449927719) (lf 1130538760359821392) (lf 7449927719) (lf 7449927719)) (node (lf 3539279) (lf 882795691481890852) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1107976775717486630) (lf 1335435)) (node (lf 8412490009117514285188) (lf 918817895323631640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128656552321162) (lf 1008911876090347584) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449976939) (lf 1099009161364930670) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 810733699330375708) (lf 8781695132953935151192) (lf 9887652997285959254020)) (node (lf 91277957943850287122169870) (lf 9297933719155262193694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974708232082422267924) (lf 138546921832560) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 8707908112678497615880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822122132367603810436) (lf 95665967882286) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 116559507750996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 698140415546802196) (lf 778267) (lf 778267)) (node (lf 1024113) (lf 81367081943060) (lf 1024113) (lf 1024113))) (node (node (lf 101715094446217) (lf 117658683834454) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 963865985285799982) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095064) (lf 101165472088112) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522863) (lf 1062939679260966944) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1107993268392067120) (lf 11074084997)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 112158642372680) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 7674512142180183867400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 85770363232284) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369155863667154990) (lf 86868935376926) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 738667307924226060) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517546408279781031942) (lf 864791188510081078) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719513) (lf 864785693971841068) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 82471626735638) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1062930883168043028) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 138546921832515) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 1008905279020531764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 135250333057072) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 1071957873766367264) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 7674728341350577111096) (lf 9597689991)) (node (lf 11611234443) (lf 9297969746852769595420) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407095822) (lf 112157702864972) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16040935654) (lf 972852292208558088) (lf 16040935654) (lf 16040935654))) (node (node (lf 13959807112) (lf 86868935335966) (lf 13959807112) (lf 13959807112)) (node (lf 93091568025196665124454420) (lf 1134993975972691998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 698140415009931276) (lf 135804250415255) (lf 135804250415255)) (node (lf 958569) (lf 972855590743441422) (lf 958569) (lf 958569))) (node (node (lf 7895918115861830975622) (lf 105564055928896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 1008900882987483180) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 107756703186971) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 1107967979624333334) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798350) (lf 864783497632940056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 1135006070600597556) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1071964473856475204) (lf 15638241477) (lf 15638241477)) (node (lf 3408201) (lf 1062977062656868384) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10268778631) (lf 963859940656201752) (lf 8560226106682844512324) (lf 10268778631)) (node (lf 130303739076749) (lf 9298113862040845713436) (lf 130303739076749) (lf 130303739076749)) (node (lf 7718215763) (lf 117656200593486) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695729) (lf 7674674271766769500168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657363) (lf 810742501865848876) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 1135006073419169844) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385241) (lf 698139315632504846) (lf 5973385241) (lf 5973385241)) (node (lf 8389566573) (lf 1107963581577953294) (lf 8389566573) (lf 8389566573))) (node (node (lf 48930482233365) (lf 112157702848579) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362575901) (lf 864786791201767470) (lf 4362575901) (lf 4362575901)) (node (lf 8523604047) (lf 1062939682415673380) (lf 8523604047) (lf 8523604047)) (node (lf 3195173) (lf 8560172038198548529174) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 15436791942) (lf 100063074959414) (lf 15436791942) (lf 15436791942)) (node (lf 1908967) (lf 1071975468972752984) (lf 1908967) (lf 1908967)) (node (lf 3391829) (lf 1062939679261065252) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 7674728330355460833316) (lf 155653)) (node (lf 1400995) (lf 819738703521300504) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1008906380545622070) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023655) (lf 1071984265065775208) (lf 2023655) (lf 2023655))) (node (node (lf 11342651529) (lf 1134990677303123992) (lf 8781695121958818873412) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 1134992876326748188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1089988771796639890) (lf 963886876006727764) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129454063665) (lf 8707745983091911983112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86321931657349) (lf 1008900885470511148) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 105564391473216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 85221681004558) (lf 123709622509721) (lf 123709622509721)) (node (lf 9335178535360133824700) (lf 8781695092272004923406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846089) (lf 7516831779) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 95665028399150) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 936839992360697894) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8560262110191096102934) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 963853890657894424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 963875880890449984) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 918820090991370268) (lf 9076861052532334362712) (lf 13758472331)) (node (lf 1071961176664260774) (lf 8264952079822667284510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237829) (lf 1130481580922486792) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135041812513980596) (lf 9003074032256896827400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 123156577517664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 925761) (lf 1062930883167911956) (lf 925761) (lf 925761))) (node (node (lf 972861642219094152) (lf 117656200593475) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309023) (lf 95665968250926) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 118757658394672) (lf 876645) (lf 876645)) (node (lf 3326259) (lf 1062940778772611104) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 1107999865461932080) (lf 11074183301)) (node (lf 128105521160357) (lf 1008898685977493532) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 1135023662652096584) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 675614713043927048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 810734798842003486) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 918821193858514974) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1044920334828765192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985504407) (lf 1008906383028650038) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288604825) (lf 1135001672419442732) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 828744803063103510) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8560226080294565445652) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 702645113209454616) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362477601) (lf 1008905279020580916) (lf 4362477601) (lf 4362477601)) (node (lf 7315726437) (lf 1130531062167699512) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 1044942872669356064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 92369916723224) (lf 8781587028970692018232) (lf 1171591)) (node (lf 1417261) (lf 864776898818342940) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 963882477960216652) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407344877742) (lf 7674584199774221926408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 94569275613228) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1135001675372658732) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 828747552983023628) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852466233) (lf 738668407435853838) (lf 7852466233) (lf 7852466233))) (node (node (lf 18143619768341) (lf 105561572532288) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 8264952088618760306734) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 130852286480416) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 6789149499130388987926) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459918) (lf 774702703623634968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943859833552900) (lf 918834384642572342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1130522267685158992) (lf 16443547845) (lf 16443547845)) (node (lf 3440973) (lf 1108015258624950304) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 9076734923155465437220) (lf 1138821)) (node (lf 10773348927598900822020) (lf 954846689523990552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1008911876090298432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 1071986464089030764) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 711654507528044572) (lf 9076870048736472842308) (lf 11476770955)) (node (lf 61026184060967) (lf 783718704742776862) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610181) (lf 116556689178708) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 7969930263337716285448) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235077) (lf 819750800632234030) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 138549740404808) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687640) (lf 972862741193359374) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523849841) (lf 675621310113693716) (lf 8523849841) (lf 8523849841))) (node (node (lf 84628054252200188107194376) (lf 10939777102) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559197) (lf 918829989012013102) (lf 12953559197) (lf 12953559197)) (node (lf 6510288929) (lf 1044926383417786406) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 9003056025554968707094) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 1107986671322202160) (lf 2483134469)) (node (lf 100616656707719) (lf 1134990677303492632) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947084) (lf 1008911878103760960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 8707502788712033533960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119757) (lf 963856087936163868) (lf 9076861061328427384936) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 819741998432305182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307415701) (lf 85221278220296) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 8559928838321111941132) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 963869287243235380) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 11275321456) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 123156242088032) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 819754095744565300) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 129752774836272) (lf 1892581) (lf 1892581)) (node (lf 3473717) (lf 114354578391072) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3473789) (lf 1098997064119550000) (lf 1105927)) (node (lf 1044928033423917192) (lf 7527046286976412385308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 117656200593480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 7969669054559328321544) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597722761) (lf 86866250981406) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 9298113863140357341214) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1071941932593037320) (lf 14564384979) (lf 14564384979)) (node (lf 7986913337) (lf 6124994650483552600078) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 100064014393398) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495894168) (lf 9298077842039919706156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820749) (lf 1130531059885998102) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 9076861015148939018260) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873420) (lf 711652308840333336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 954862085505450036) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1044949469739221024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 9076770962947600744504) (lf 1122313)) (node (lf 26941055082509) (lf 1134992876326420508) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220488) (lf 1135019264605814860) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211049) (lf 882780298319101960) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 112161461657676) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 918829992770109486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1044920335097200652) (lf 53332287348761) (lf 53332287348761)) (node (lf 7047159865) (lf 7969741115451901263886) (lf 7047159865) (lf 7047159865))) (node (node (lf 18143619768329) (lf 138546787188803) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056371) (lf 7527091332868290822190) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 90170355744804) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 936831191234248726) (lf 3408159) (lf 3408159))) (node (node (lf 35736342749209) (lf 774702706307989528) (lf 35736342749209) (lf 35736342749209)) (node (lf 125358554259588) (lf 100063074910262) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449944167) (lf 1071971070926241872) (lf 7449944167) (lf 7449944167)) (node (lf 3408207) (lf 7674593222366639472676) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 828753594659766310) (lf 1204359)) (node (lf 99517413499013) (lf 83571340017688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 7896125303430559924288) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 1108015261108060268) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7453250302387237781643) (lf 774704902311346204) (lf 9076843033735778336848) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 92369580965918) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632900) (lf 1135030259722092640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 9076734907762302648328) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 1135002774548742190) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 112161461354572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1062934733740933134) (lf 761931) (lf 761931)) (node (lf 1040449) (lf 9002686729286012026900) (lf 1040449) (lf 1040449))) (node (node (lf 101715094462601) (lf 1135023665269669972) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 95665028448302) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 1098969578946330662) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408175) (lf 9076897045045469675542) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 1062957271447273520) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 711654507863588892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 954875276826345544) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 666607513789169672) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 9076897092324469669996) (lf 1171471)) (node (lf 62126769446957) (lf 864777997390446622) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117540287063797563540) (lf 85221278351368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975260759) (lf 76969035431948) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517438318590189256710) (lf 1135006073083625524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974313) (lf 7527082324569524437036) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 9002758786880050085908) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 10939777136) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 864790092957876276) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 134150821412912) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 130849266073632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1108015258624950320) (lf 1543626759)) (node (lf 1400875) (lf 810733699665920028) (lf 1400875) (lf 1400875)) (node (lf 12322920488879407095882) (lf 138546787516488) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 69826438324303) (lf 828737101985218568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9530605704) (lf 963857187447791646) (lf 9530605704) (lf 9530605704)) (node (lf 64324987297813) (lf 1008893186406088734) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1130538755527983112) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986815065) (lf 738668406630514702) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 954868679756505152) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 9298113870836938735660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 90170355646496) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 882787994900365334) (lf 3277077) (lf 3277077))) (node (node (lf 86440483642843358226989070) (lf 783718704340123672) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 565315) (lf 1008905281033994292) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1044942876092203076) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 1071975465952673824) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205143286557491204) (lf 89620398850072) (lf 9076870042139403075640) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 918820094346887196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15034097868) (lf 1135023662652096590) (lf 15034097868) (lf 15034097868)) (node (lf 7584210993) (lf 1071931485487235080) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 138549740724348) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 95668786937902) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130534357749841932) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 1044913185855242254) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346057) (lf 112155421147203) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 819750797209681966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 936838892849070116) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 1107967979624464406) (lf 3522847) (lf 3522847))) (node (node (lf 53328528777241) (lf 783709905562746904) (lf 53328528777241) (lf 53328528777241)) (node (lf 1753222) (lf 918834387058524214) (lf 1753222) (lf 1753222)) (node (lf 7986798631) (lf 1044953871208480856) (lf 7986798631) (lf 7986798631)) (node (lf 3178833) (lf 936838887815643172) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 8707745999584586399782) (lf 1335443)) (node (lf 8412526037914533249156) (lf 83570400542744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 105560633098304) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1130537662861443182) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474035109892) (lf 819744752848519196) (lf 9003056061838852423768) (lf 9887797112474035109892)) (node (lf 91277957943849737030778894) (lf 783713201815928862) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400518164) (lf 10402881584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 8781695088973470040072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957885309074) (lf 819754099167117364) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 1135023665605214292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 738675560972320788) (lf 680011) (lf 680011)) (node (lf 1024097) (lf 828743699054985236) (lf 1024097) (lf 1024097))) (node (node (lf 119307280490633) (lf 117655261069379) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 963865986225324078) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 107762541953072) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178801) (lf 1098968476816801824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 972891874627551280) (lf 13221568645)) (node (lf 128104447402149) (lf 711654511487467548) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 123151745400904) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 7969660047360073564168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 92369916772382) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369155863667154988) (lf 1134993975838048286) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 65426915254295) (lf 936833943771676680) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259766) (lf 8707601870102859120652) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301523) (lf 100060390514742) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107875993) (lf 918828887084433452) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 1098959680723877908) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 5829873772398985314328) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 98963563282484) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 138005219033136) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 1098979471933243424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 15772000427) (lf 819740901605031964) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 112158642389068) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 1044909887320227848) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13959790728) (lf 1134996726899245086) (lf 13959790728) (lf 13959790728)) (node (lf 101716973740197) (lf 783720904437121068) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 85221546655756) (lf 14430134423) (lf 14430134423)) (node (lf 958553) (lf 1062927584633028622) (lf 958553) (lf 958553))) (node (node (lf 7896026205551489900690) (lf 105560633008192) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 1135001672419770412) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 114359611818016) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 738672805482364950) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572064459407374) (lf 1008898685709058072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 864791188845625398) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130534361507938372) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 1071984262045827104) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342520455) (lf 1008895936929988632) (lf 9076734940747651481668) (lf 11342520455)) (node (lf 846771849111306380) (lf 963856089681149980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 123153758814286) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 8560117987306438590472) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516071190675) (lf 819749701120606252) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 963870387090407478) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 698140415144149006) (lf 6510288921) (lf 6510288921)) (node (lf 114852565098911132447113276) (lf 8781532962685419290638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 1135019264605519939) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1071946881670430756) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 9002893895968383074326) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 810731500642664472) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 954863184077553718) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1130534362850115672) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 1071946878650023972) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 7969930278730879074340) (lf 155659)) (node (lf 1466531) (lf 864774696171208728) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1135007169977909302) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309476966532) (lf 89620399243288) (lf 9076843027138708570180) (lf 756688309476966532)) (node (lf 1062952877763625100) (lf 85770363600924) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 8781532959386884407304) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339658901) (lf 1135001675037114412) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 1135012670488936512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 882790748645785614) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523800687) (lf 8781713106670514438158) (lf 8523800687) (lf 8523800687))) (node (node (lf 84628054252200188107210772) (lf 10939662414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 1135002771931070510) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 8707836062781040951318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 936849882931986480) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 963853891597418520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 963875881829974080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 89620667285532) (lf 9076870059731589120088) (lf 10537246853)) (node (lf 1071952929991475342) (lf 810734801861902366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 698139315229851656) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 9076861008551869251592) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044108140563) (lf 98966985883700) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543159) (lf 1135030262674980960) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 936833944576983060) (lf 1810643) (lf 1810643)) (node (lf 794689) (lf 1098959680723746836) (lf 794689) (lf 794689))) (node (node (lf 972878684850667668) (lf 123156241973344) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341879) (lf 1135002772065714222) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 138003205521456) (lf 827459) (lf 827459)) (node (lf 3375413) (lf 1071947978161569824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1044953867785797680) (lf 13221666949)) (node (lf 128104447385737) (lf 92369446633500) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 116556688949320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 6789077433839769534472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 86868935426078) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 1130531058946473992) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974965) (lf 9076870017950147264524) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 100063074869302) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992488) (lf 94566456295468) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321741) (lf 882790749182656534) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 9002947938064399990804) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 756691609017630744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96716463925156082222497824) (lf 98963563331636) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 1062950677531951160) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1062957271447273504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 774708756306296856) (lf 9076734934150581715000) (lf 11208417415)) (node (lf 26941055131685) (lf 954848888547246108) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 963882478899740748) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 8707601867903835865096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 95668787241006) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 94569275310124) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 882790748511567884) (lf 5973401685) (lf 5973401685)) (node (lf 860249) (lf 7674584203072756809742) (lf 860249) (lf 860249))) (node (node (lf 13745439023113) (lf 112155286896707) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 810743597954924590) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 135250333057056) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 8707610882799672016918) (lf 3490077) (lf 3490077))) (node (node (lf 18144022470681) (lf 7527046284777389129752) (lf 18144022470681) (lf 18144022470681)) (node (lf 125358554316997) (lf 100060793208886) (lf 125358554316997) (lf 125358554316997)) (node (lf 16443547813) (lf 1044949473161969744) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 1108016358136594464) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 8707836070477622345764) (lf 1204357)) (node (lf 99517413531813) (lf 1008889885857742872) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 105560633049152) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 1130534364192292972) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 92369916755996) (lf 8560262142076933308496) (lf 13624254603)) (node (lf 61026184060943) (lf 864783498035593246) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972254741) (lf 1008923972731666518) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 8560226073697495678984) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 864786790463569966) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 11275321416) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1130522263255973902) (lf 123159866671256) (lf 123159866671256)) (node (lf 8523849793) (lf 6789077440436839301140) (lf 8523849793) (lf 8523849793))) (node (node (lf 84122774184073) (lf 8456355907) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123837) (lf 918829989951537198) (lf 16980123837) (lf 16980123837)) (node (lf 6510223393) (lf 1130531060959739942) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 9003074039953478221846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 936856480001851440) (lf 4630618117)) (node (lf 100617059360903) (lf 83571340345368) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114897932) (lf 1135012667536048192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 8781289765007005958152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758603405) (lf 1008895937198424092) (lf 9076870068527682142312) (lf 13758603405)) (node (lf 35737416622125) (lf 819742001116659742) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800663) (lf 666609712812425228) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650327059) (lf 1008905283517022260) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639449) (lf 138549740421244) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 8707601874500905631764) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 123153758814275) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 819754096684089396) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 130852286480432) (lf 1925349) (lf 1925349)) (node (lf 3506485) (lf 118753161773088) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1062977062656868400) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 774704905331245084) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854107422429315212) (lf 123152819290184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 8559964864919107715080) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026924173) (lf 918823944785068062) (lf 14026924173) (lf 14026924173)) (node (lf 31339638464533) (lf 954849990877544478) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 1130534357481406472) (lf 135804250415315) (lf 135804250415315)) (node (lf 974953) (lf 7969669057857863204878) (lf 974953) (lf 974953))) (node (node (lf 100615985488019) (lf 105557948653632) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845361676440) (lf 918828890439909420) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369941) (lf 1062934734277804054) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 9076870022348193775636) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 711652311524687896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953567420) (lf 963869283820683316) (lf 12953567420) (lf 12953567420)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 1107999865461932064) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188963496369373188) (lf 864774695835664408) (lf 9003056044246666379320) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 85770363273244) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078771784) (lf 112158642667596) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913489) (lf 936823494652854280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 117659019796566) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 95668786544686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 1130531059214909452) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 8707610878401625505806) (lf 1024123) (lf 1024123))) (node (node (lf 31338296188951) (lf 10939777096) (lf 31338296188951) (lf 31338296188951)) (node (lf 1400987) (lf 819750794927980590) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 137999715532836) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 972859988790083606) (lf 3440927) (lf 3440927))) (node (node (lf 53328528793625) (lf 9297933715856727310360) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276964839556) (lf 1135007169977581622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986815079) (lf 1130534362313244752) (lf 7986815079) (lf 7986815079)) (node (lf 3440975) (lf 8707610890496253411364) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 936839987327270950) (lf 1335431)) (node (lf 6641602578041397330052) (lf 918817894384107544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 918839884616663104) (lf 5302231115) (lf 5302231115)) (node (lf 15638249640) (lf 1108015258960576620) (lf 15638249640) (lf 15638249640))) (node (node (lf 1155085) (lf 783715955829489692) (lf 9076861048134287851600) (lf 1155085)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 123153758945376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 8560262102494514708488) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 1135002771931029550) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 11275206734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1071941932995690510) (lf 778323) (lf 778323)) (node (lf 8523751521) (lf 738671705165398036) (lf 8523751521) (lf 8523751521))) (node (node (lf 119307280507017) (lf 116559172321364) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 954858786031042606) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 1130537658029604902) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 90163174998048) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 1071964470836232240) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 7526983236581629083676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 112157702848584) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630434348) (lf 6789068426640514777096) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 25840603750411) (lf 1134992876326379548) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835161333678124) (lf 864777998329970718) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002018649834406036) (lf 828747552714588168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 1062926485121400844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 98966986276916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 819749697698054188) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 1098963531162615828) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 936830091722620948) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 8456634435) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 918833285130944564) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 138005084799024) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 134148203610144) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 1108016358136594480) (lf 2617368583)) (node (lf 3154485291) (lf 7822230220953321111580) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423588720623630) (lf 8456634440) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69826438094895) (lf 882780298318970888) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358739894408) (lf 1008895937332641822) (lf 114358739894408) (lf 114358739894408)) (node (lf 93089501971846011145191444) (lf 1134993975838375966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577667287) (lf 698136016963354636) (lf 16577667287) (lf 16577667287)) (node (lf 7986815033) (lf 747675606019473422) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 963875879145463872) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 963864885774172204) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 91269867290656) (lf 8389369885) (lf 8389369885)) (node (lf 3162391) (lf 972859988789952534) (lf 3162391) (lf 3162391))) (node (node (lf 86441664234464075638292494) (lf 810740302104395800) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 614467) (lf 1135006070466281524) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1098997064119549984) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989885655097350) (lf 954852741401444376) (lf 9076897063737167347768) (lf 1188989885655097350)) (node (lf 90673421238057828838834188) (lf 85769423798300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 116556688949326) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1098953083654111240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 11275624574) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 864790095776448564) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 1098963530625744908) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 1062927584633159694) (lf 2056427) (lf 2056427))) (node (node (lf 18143619751945) (lf 954875276826345539) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 9297978763947629002798) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 972867689868099620) (lf 8523604055) (lf 8523604055)) (node (lf 3244321) (lf 9076626829067826954262) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225560) (lf 783709906502271000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1884294) (lf 918834387998048310) (lf 1884294) (lf 1884294)) (node (lf 16040927463) (lf 1130531064315183192) (lf 16040927463) (lf 16040927463)) (node (lf 3244369) (lf 972867685371478052) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 729663413244969092) (lf 3375457) (lf 8707836071577133973542) (lf 729663413244969092)) (node (lf 8412526040113556504708) (lf 83571340066840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 105561572622400) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1108016358136594459) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 819740898585133084) (lf 9076843038133824847960) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 783713204097630238) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 107762542403652) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 9003056017858387312648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 864790088998453300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 117659019378774) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 747682760227078164) (lf 1007699) (lf 1007699)) (node (lf 1024065) (lf 882786895388737556) (lf 1024065) (lf 1024065))) (node (node (lf 119309428007061) (lf 1135024764781297750) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 1008901981559586862) (lf 4362592303) (lf 4362592303)) (node (lf 123709958062288) (lf 138001863180336) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 1107975676205760544) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1044949469739221040) (lf 10000375941)) (node (lf 101716168335497) (lf 774711505353801756) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510062301325) (lf 7516831816) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 8559955857719852957704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598982) (lf 774708756708950046) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3691421747) (lf 86869874901022) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1130517864806744072) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 9002749775282748817420) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615582834835) (lf 100066497511478) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 954857684640268332) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 747682760361295894) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 756690509505986584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592289) (lf 1135006070465953844) (lf 4362592289) (lf 4362592289)) (node (lf 1990819) (lf 882806692436803640) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 1107986671322202144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 9076680890955053170744) (lf 11208302727)) (node (lf 11745452171) (lf 864776895194464284) (lf 11745452171) (lf 11745452171)) (node (lf 44535523156041) (lf 954875278705459276) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 1062924286098145288) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 1134993975838007326) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 864785697729937452) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 738675560435449868) (lf 16577650839) (lf 16577650839)) (node (lf 958521) (lf 1071934784021987342) (lf 958521) (lf 958521))) (node (node (lf 7896026202252887867526) (lf 1135012670153392192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 94566456623148) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 127553751547936) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 6789140491931134230550) (lf 3375389) (lf 3375389))) (node (node (lf 855771350710796430) (lf 92369178198040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734143692805) (lf 7896071254737473241142) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 1130537660042870852) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 1099005860212703264) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10268778629) (lf 89620399128600) (lf 8560262135479863541828) (lf 10268778629)) (node (lf 1062952877763674276) (lf 1008892085954936860) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 138546787516494) (lf 14295916691) (lf 14295916691)) (node (lf 7584194609) (lf 7674728314962298044424) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108257235091) (lf 94568939372588) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 1008906383364194358) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 85221680873486) (lf 5973286937) (lf 5973286937)) (node (lf 1139548161054703836) (lf 8560262105793049591822) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 48929945329673) (lf 112161125810252) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 864786793483468846) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1098968479434702884) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 8560226081394077073430) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 810731503327019032) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 9298113876334496874550) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130538760896692312) (lf 16577847527) (lf 16577847527)) (node (lf 3473749) (lf 1098968476816900132) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864774698855563288) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 100064014762038) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892519) (lf 1130537662458789992) (lf 1892519) (lf 1892519))) (node (node (lf 1006739467) (lf 83571339976728) (lf 8781713136357328388164) (lf 1006739467)) (node (lf 1433647) (lf 1134992876461064220) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 1008922873220038740) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525703317) (lf 94568939765804) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 105564391587904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 936833944174329870) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84628054252196339615170568) (lf 7516831811) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559221) (lf 95665967923246) (lf 12953559221) (lf 12953559221)) (node (lf 6510321753) (lf 972868789379727398) (lf 6510321753) (lf 6510321753)) (node (lf 3227943) (lf 9076770944255903072278) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 1044936275599491120) (lf 4630585349)) (node (lf 100617059377319) (lf 1008889886931681304) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344237589254090412032012) (lf 1008911877164236864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712109) (lf 6124958618387998687240) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11610988677) (lf 85767142006812) (lf 9076897081329353392216) (lf 11610988677)) (node (lf 1071961176664260750) (lf 9297969747952281223198) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 698140414741495816) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 7231763265011608305676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 954862087988478004) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 123156577632352) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 1130517865612050452) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 1107966880112705556) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 123152819290179) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 7084369478396991160372) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 127553751547952) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 1107976775717404704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 1062968266563715120) (lf 13221798021)) (node (lf 128105521160329) (lf 1134999475544096796) (lf 128105521160329) (lf 128105521160329)) (node (lf 8117504253868195217548) (lf 117655261069384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 7231799291609604079624) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 819741998096760862) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 86869874950174) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856315822102) (lf 1062934733338279944) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986913385) (lf 666610812324053006) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 1135007172595253302) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 918828887218683948) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 1130517865746268182) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 9003056024455457079316) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 6346391613663047041048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 8265096207105371308084) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 1071957876786708536) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 1071964470836232224) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 783715955561054232) (lf 8560262128882793775160) (lf 1237127)) (node (lf 59926403964965) (lf 1008892084880998428) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192781) (lf 1008918474234003532) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 9002749773083725561864) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 98967322124340) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 864786797241565230) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 936833944040112140) (lf 48934106603545) (lf 48934106603545)) (node (lf 860217) (lf 7969732108252646506510) (lf 860217) (lf 860217))) (node (node (lf 31337759301653) (lf 5235081283) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 138005219033120) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 9076545764274534137878) (lf 3522845) (lf 3522845))) (node (node (lf 35736342749213) (lf 7895981166252251250712) (lf 35736342749213) (lf 35736342749213)) (node (lf 116561924366468) (lf 963870381587365942) (lf 116561924366468) (lf 116561924366468)) (node (lf 15369543845) (lf 1130531063778312272) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 1108019656671526944) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 9003074047650059616292) (lf 1335429)) (node (lf 99517145063557) (lf 83570400493592) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098593321028) (lf 1135012667535720512) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638249700) (lf 1130537662727225452) (lf 15638249700) (lf 15638249700))) (node (node (lf 11476787339) (lf 92369446264860) (lf 9076770976141740277840) (lf 11476787339)) (node (lf 25841409253391) (lf 92369580851230) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 1135024762163953750) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8781587002582412951560) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 95662344003630) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 112161461239884) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (node (lf 1040497) (lf 7969669061156398088212) (lf 1040497) (lf 1040497))) (node (node (lf 101715094462613) (lf 1008922875703066708) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 106389051217826615441096736) (lf 1062940781927301158) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375405) (lf 9076861016248450646038) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 972885277557686320) (lf 2483200005)) (node (lf 127005875364007) (lf 1134990677437808664) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 105561572900928) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 9002650693891923230728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758734477) (lf 89620667564060) (lf 9076897090125446414440) (lf 13758734477)) (node (lf 62125695688749) (lf 864777994706092062) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 747682759421771784) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 8707529812508821061644) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 98966986162228) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 7527055302971760164908) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1062934734143586324) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 9002749779680795328532) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 138549404860528) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 864790092018352180) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 130850138996784) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 127550328537120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1071984262045827120) (lf 1543577607)) (node (lf 1044936279962468488) (lf 774704906270769180) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898083468) (lf 1135030259721961544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 8707538817509052563464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026924169) (lf 918821190502998046) (lf 14026924169) (lf 14026924169)) (node (lf 64325255864357) (lf 963857190132301854) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1098963530357309448) (lf 119311441748119) (lf 119311441748119)) (node (lf 974937) (lf 8707538820807587446798) (lf 974937) (lf 974937))) (node (node (lf 118208171532435) (lf 918839882200670272) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 94565516820524) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 1130533258909286422) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 82466593570838) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 711652312464211992) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 1008905280094470196) (lf 12953567416) (lf 12953567416)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 1044953867785797664) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143286557491204) (lf 83567716098072) (lf 9076843020541638803512) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 918820091125661724) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473473078755400) (lf 1135019264740130892) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 972852292208689160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 123156577935456) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 1008901985317683246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 1062934733606715404) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040507) (lf 882783596853985294) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233367) (lf 8456306755) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 1044917583901753366) (lf 3473695) (lf 3473695))) (node (node (lf 53330676293663) (lf 774702707247513624) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503908999) (lf 100064014434358) (lf 15503908999) (lf 15503908999)) (node (lf 7047274535) (lf 1130537660848177232) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 828752495148138532) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 972868784883105830) (lf 1204363)) (node (lf 8412526040113757855906) (lf 9298077831044803428376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 918839885556187200) (lf 13758980235) (lf 13758980235)) (node (lf 15638233256) (lf 1130538762238869612) (lf 15638233256) (lf 15638233256))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 8707908156658962727000) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 774706004842872862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632852) (lf 1135030259856408672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 8707836055084459556872) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 95668451393582) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 11275321422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 1130534357884059662) (lf 1007711) (lf 1007711)) (node (lf 8523751489) (lf 747678904554356756) (lf 8523751489) (lf 8523751489))) (node (node (lf 119309428007063) (lf 116556688949315) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 1107976778201088038) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506479) (lf 936838887815544864) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 1098986069003108400) (lf 10000343173)) (node (lf 101716168335525) (lf 711654510547943452) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510062301381) (lf 1135019264605519944) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623227781164) (lf 7231790284410349322248) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 25840603750407) (lf 89620667678748) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369155862660497452) (lf 86866653675550) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002017000365523092) (lf 882790748243132424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 1107962482066194444) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84023517546408279848181766) (lf 98964502765620) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719529) (lf 7527136367765052981292) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 85222217744406) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 1044916484390125588) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 138549404876924) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 954862082686779444) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 135247849455643) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 135247849455648) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 1108019656671526960) (lf 2617434119)) (node (lf 11745468587) (lf 810733702350274588) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 138546921832520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 936823494652723208) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13959807116) (lf 89620801781790) (lf 13959807116) (lf 13959807116)) (node (lf 93091568025198314593337364) (lf 86869875228702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384919) (lf 698139315498287116) (lf 14564384919) (lf 14564384919)) (node (lf 7986683961) (lf 78068547059726) (lf 7986683961) (lf 7986683961))) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1008900882047959084) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 10402267168) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 1062931982679539734) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550798358) (lf 819747501359153176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 680003) (lf 98964503134260) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1062957274601717828) (lf 16443580645) (lf 16443580645)) (node (lf 3375433) (lf 1108004263508508704) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1188989885655097348) (lf 954846689523949592) (lf 7969930296323065118788) (lf 1188989885655097348)) (node (lf 130303739125901) (lf 954848890426392604) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 117655261069390) (lf 5839167571) (lf 5839167571)) (node (lf 7584194665) (lf 7231952413996934955016) (lf 7584194665) (lf 7584194665))) (node (node (lf 83418980840614172431630340) (lf 783720904101576748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 954862088324022324) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972287513) (lf 1130537656284774412) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 1071934784022118414) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188949) (lf 963882476215304259) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 819750798149206062) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1044925283906158628) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 7674728322658879438870) (lf 3178789) (lf 3178789))) (node (node (lf 10625756967207516209176) (lf 6715425574329711493144) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15436791942) (lf 1008906378532208694) (lf 15436791942) (lf 15436791942)) (node (lf 16577798375) (lf 1062968269717995608) (lf 16577798375) (lf 16577798375)) (node (lf 3375445) (lf 1044925280483147812) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 8781623047872106397734) (lf 1089541)) (node (lf 10846928735012479320070) (lf 954846691403137048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 954868681635692608) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1108016360619688046) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246859) (lf 864776894858919964) (lf 8781713147352444665944) (lf 10537246859)) (node (lf 131404458745999) (lf 783713205037154334) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771155) (lf 698134917183275016) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 9076842994153359736840) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 98966985834548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 1135024765116842070) (lf 31339772813337) (lf 31339772813337)) (node (lf 679963) (lf 85222083657748) (lf 679963) (lf 679963)) (node (lf 8389533761) (lf 972858889278324756) (lf 8389533761) (lf 8389533761))) (node (node (lf 119309428007049) (lf 1135024762163740739) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 1008901982499110958) (lf 4362592287) (lf 4362592287)) (node (lf 123709823844560) (lf 114359611818032) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244337) (lf 91262686642208) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1062963868517138480) (lf 11074117765)) (node (lf 128105521160359) (lf 783718704608559132) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 8456355912) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8707529810309797806088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 783715955963707422) (lf 10671480971) (lf 10671480971)) (node (lf 92487031301390908245950482) (lf 918821192918990878) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856315822162) (lf 972862740790706184) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1112522164304265398) (lf 1098955282677366796) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879251) (lf 954863182198366262) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 1008900880974020652) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 85222217875478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 9002893894868871446548) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 702645109585575960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35737953509409) (lf 98964502806580) (lf 35737953509409) (lf 35737953509409)) (node (lf 1089999768121016482) (lf 1130511270958104632) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3440955) (lf 936856480001851424) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 734172511369134104) (lf 7969930289725995352120) (lf 1122439)) (node (lf 15772016811) (lf 7527136358968959959068) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412365) (lf 9298113888429124780108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040935598) (lf 1107960283042938888) (lf 16040935598) (lf 16040935598))) (node (node (lf 1543675923) (lf 89620801896478) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 918828893258481708) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 747682759690207244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 1107963581577822222) (lf 7852597337) (lf 7852597337))) (node (node (lf 7896026205551489900678) (lf 1135012667535679552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 1135001672554086444) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 138004279394336) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7674584207470803320854) (lf 3391773) (lf 3391773))) (node (node (lf 999886538786652302) (lf 1134999475275661336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 864791191529979958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1107993270875504708) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 1108013059601661984) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11342520453) (lf 83570400452632) (lf 8707836088069808390212) (lf 11342520453)) (node (lf 1062944631225090188) (lf 9298167905236374257692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 8456634446) (lf 16309215443) (lf 16309215443)) (node (lf 7584161873) (lf 7969876220142187741192) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516339626131) (lf 954857684640227372) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 100066833334326) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 738675560569667598) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054572732) (lf 8707836058382994440206) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31338296188937) (lf 112158642372675) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389107765) (lf 864786794422992942) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 91269867372582) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 8781587010278994346006) (lf 3309861) (lf 3309861))) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 963870383332311094) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 1062977065811017832) (lf 1958119) (lf 1958119)) (node (lf 3490133) (lf 1107975676205858852) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p25453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xada8dfc1fb237d47560cd91a5806e02128d1c5d90f751f3e3c1883f0e7601b23ddc4ab23491d0642987bb06a51b0680391cb23aa018c772805f1cc6019c7af80691fd6012c7f991a3200a05cc8e8800106021cf43a0900b1082206c3e7878b233e168436091d7a3a6400a8d1cff30bf2468c3a0881b0f16467c2f986a520154756033805f00d2398c02580631dca3fac8008f5f02e20bd48e88ff2a3a717e40af51d183f60a240009165043d473e1c782eea33f07ec8cf51cd8d121ae28e5d129200d47261009106a38f16042cd51c582c63e5a8e1c563038d47061b382a0a37f088415c9155a2aa1e0a3aac83f0ea946f630c8632a377037c09a51b98bf2449a8dbc04108860fa28dac52f0b3508ce1008232a36717e42ec861280df456c03740778d8a402203ac61b0c89000603a800100ed46c61e9802707c146be30d865ca35b17d432e51ab812a036a8cbd1970c811b061e9802707c2465424686c120120b94795515ba2b61f3a360c02707c2465424290090bae1b028d4c1fb0be60c0411151a783a23e5a8d2c04507d5468600f8027004646828d1c07500e2059400f802723433cac80184ab0bb20faa8b3c1fb02e20bd48b38074a33f0a24110519d8012004c8cdc4ad05ca0472269c6cd2015133e26984cf0a7d46661458220a32f16e4350519587a6173c24583e0a32701a489051918a0211ec26f518f891a0f828c6c5e30952454a8c5c16b1f2d462640d8740832b065402d80848633180c02f83f6862f0c5c1af83188267014c0e88132a30f175c309514983f245228c1c1fb23051d3e41d874ea30b00340048156a30717bc02b8222a30307ec06f816705ea088c09a8789106e1d5a178c06307e90bb6178835705d945fe2ab857f0b2d441e03491068d5305142c184de8d4b13541f8415f8bb2183a0adc15f0026056a325c6a90b5e1a92323c64b0b5a191a3c8c8390f2145f612a8298a2f7179c10e51798d121a8a0f1c35b06aa16040f1465b8b5a196a8bbc7e1108e1faa416c7c5105908260fc802b04e208228bac0e102391b0634486a68d7b1af42da86c08b3f0ec41e64101820245d211ac2010c0a08d22cec59f0a46167242ec85d0f870d4c3e587c28f6b20f43da51758ac642d20e5c1b1039545ce1018259003945c685b8343022d45be1f4800b083141d683a86e10dbe41aa83ad0750dd6429a8b6c2c106e5419e36586c920cd45ae10086010b7d45a60fd816b060201b48b3c22322cb198439d516381ce133c241516186b614fa8afc08500b2035a8aec0710ef31de48adc8410e791e7e41d879ea2b3183411091578cc220928aac83f0f3536ee3638dba9be31b1c6f847fb907a1fea8a9c03b07d51a3e2df86f30d1e14fa308c5f50c210f7e1e983dea2a307e4104514f94ba28cc0f589be9e1b05d40b5817f1e1945362fa860e8d171bcc345514b87a6171c1fe83de8d171a2c29f5149859a1724017820aa28f1a7c37f50cb876a432a8a2c1af0746049c0eb442d835e0e9c05c81d883c306cc0f044298852144c216514389864506399876c985344fc6158c270e1630a289fd13f192a1c34649513f8e2e1c7c64b47018aca1c02090c6f10dfe1c0434485dd0b7d046e08d800d02410f460ff80390bca0b8c120821a879f0f441aa83ce8e5701141f34729800e1cac394513d8c42106289dc06722751d6e41e875aa277137430183f8a2731724104508f895a141a163c2c706e541962fc83f6a0bf423c82f90610da64192847d08f211a1b5c849508f8dd61b54847513783fe011c00e513584ae09ea3a8c8410ea120d641f8834a267345c68a853ea263179c02383e88fa7206c3e9512f90821de235fc6890d7d44b61658346a257135c1f951298bf20fd2893c4d707ed1e0602182e702391cc63988780812706dc04951258bfe446e30382a28ed3446c3b4512388aa430e39a876e8fdf430c3f751218c0e0fd288fc201046944760708156a237214c40e41118222040400e511981fa042c00e511784ae0a9a0e4c563039144562af84b2a227181c1fc510183624402888c2010c0e08d2887c38b07991d2641d8748a1ff0e341e64831836243fa3f4c8530fd11d4e41b87528f5f20ec41847398e721eba886c55b0726442e3788700a21321043e751078c0e08ca401c853100544163af881e8e6b1cd43f7480b9042202a399c733100d440e40588210f6d43e60d890f8a203159c87fc38b039543f63e9881b0efd43ee3d4883d0ec143e62b490f4a1ef1f3c4208826a1eb0e640e550f38f5220f442450f184ae0a8a877c5f70c1d185e27c8c408c2b18542d58616a1db16d42dc8658a1d716ac2d68658a1d31cdc42650e78bfa1aea872c33f0ec9438e101820506e5438612b82808f931f243afc8470ebd0836106838f04f51e9e42387a6a1bf0af416b50dd89ca11dc24b50db88ee130a86cc06707e9435e1608257071e0dca86ac1ad0aaa06f2869c391020a42d2868c1cb038e0e4408e50cf857a0c1a866c10d0351432e0d9814303c143262eb860ea18f178c1f550c58eee198641f87828cbf197c2d986608f331ce43cc50c3907221623cac8390f294306070801ca17f06cc0f150bd88f612d2422c84710891f1e3e390bb90a61da285cc85b0ee320843b8485190a6214285bc33d0ecb0e1c1e347378e6e1d920e4c1b1020e072285ac1b10391) (q (ReplayFast.packedGroup 6 0x44ac56e44e9938e278c0ef90f50b0627a427489e68b4b021c135802b00a607e406f81bb01321d143a587270efe16948a851e988b6422410390531d8609fc224826b083e27928f2c2470109473624683e0a38b408c1429182a387015414485ef237d46f6337877ca34f10ec84a51a5a25242aa86bc2330462086c86b8218a33b179c10d519b86c20a028c7c5e70431462e37390aa8efb47cc85847538ea61df28c1c6eb20e145fe01983e1041612148f750678bde419a227c7a10f660c1a224c4490a4e113a868d0d110a5129e1da831480ef129c03b413181be059c098427786720f1a045c2770c3e022a8bdc3ad079145a67f786d51ffd195e146865684c316cc320408b8116098205ec053017921062fe8840817b074405e51598ab61bf28abc3590395451e2ab84b2a0cf4024341906690a700b442945cf8b9e0f8289cc38b216944ae1d881dca24f0b0c0745111891a402a2fbc5f7239930ee2b381c6956f30ec87a8ab6a1ef14bc2cb50f58b02077a863c4af218d43b602f83f2a1a343dc8005067a2ae4002805d0010b8e00c4413910907c1402602a919ca00b17bc11050018b8e18321fcc5ff07f13fce2ea860e90a7107c8a54847813e0072420d0ed0d7120fe875914c907b160485f483b8aba0e440e540078ea6001a394c0b50e5120e60279168904706c486848218bde456226ec5c309b9206e026919c903319a48de481780a2467a40ac6c720cd204e0fc91388fff1bc48a341bd835a06f20e9c1af03a507660d781d88df71bb437d420b83f2082a0dfc1ad037d07060d681c087c70f4c1f141db835e076a0ebc1af03ad07560d781d4844b07ec112421f83f6087a110c1fb04411c1e37787068f9710048fb47b98f961ee23b9c7cb0ee51d9e3e587668f7f20843df47c590421ffa396c7c50e591d0e3e287428e5f206c397474b90361d2a3f2c8390fc91f7641c87dc8fb720f43ed47a9907a1ea23dec8470f791e8642387a08fc3211c3f047c190a61f023d8c8530f611fd641d87f48eeb20ec3ba474790821d1a393c83f0e4d16a641185a88a432064290481190261482407c8150a411f0640785208f7f205c29047bd902214821a9c7bf06a51e8e3e083528f431ef41a942bf8f420afa396c7a3057d001e39680068e4f1c9c003472f8e5e001a7f5c1b123853d7e2ff83f09e5713fc8bf4ee583fe45ea104c5cd04111c063788700885b15ec2164d7380ce44aa41bc067224d03a60da80e884c3080c1304231840208c20e2c1b10389071e0d881c6839b06c40e6421d83fe087210dc1ff0435085e0ff8216843307fc10c46238dea188a37fc6f10dfd1bf637886fc85930814164421583fe08520efc1b303bd07760d981dc8e071bc4381478980d244423abc43b07d104ee09d801c8007134c001805b234a44ac8024285847a441a13fc27f06b20a12001c4d30006017489040039ebe3fac7f9800323c904e6200918e8007134c0018d730632067c805918b0d8e402409c8ee5238a3cac17284ad0196046c286864b0aba43d209cc4d30006015c18c900b0602462c8c190010d8e40243c488370eae067c8e28f2b006e466c06e91a70271462e26980570632402c180819f0006460c3c488370eae400409a80dd01be3cac01b919b23154006269805f09720fca7f9c003200247a4800800309a60c647f951f78062463a8fac05f23e717fc1fa431989aa0c628f8c61b0c8146de2ef91b6a1af0ecc86b51ef859604723c6c7c50f1945660fd828b0cde45628f6c6810c1947ae01d8194a3d31bac80246a58c061a923fcc8470ff1479e16580f6a31f0f4c2e3918e8f931f241e251e5a34a401235fc605061a1afa8f0c0672225475e0349112a39707ec14a822087c30f4c1f051b98cd61832111c1fb0445134e26991a58dca000a883c201220d4686011817d00e546660fd91989cc712fc403c521100e20f440944d3a00a398c00184d509a5462e3639008a20f0c2c8834e639cc6462a8cec5ef233d462e805860301b2018c1fc50d98b8e17ac337860ca00f0e1c1e64ff38daa402a7cbc607224d398e3668002905b1d0c416860c8f0720b43a146c18d5e284a26ec6790c19000e80385f90006400c73144bb83324692001d0070bf212ec00191e7200e1b04180900b23ca401420191d689431e342d487c510450fde03391b88007000c7f94077894214fa001d0070bf20fdc8058077200a000c25dd0d91ebd000e8f381fb00a217cc1118789106e1d5c3c1883f0e7612ec0b9800280ef479c0fd805107ee402c2f982230f0620fc39d90071f2e468426e80671ebe01b40b081651e56467403b44dda3ce07ec02883f7201617cc111900723723d7c8c5900723421e0c41f873b23ce014403643f7a00e17e48f3805103f60fdc7af91e5200a472c0318ee50512087c3c18789107e20dc39d875723c10fde03384dd07ed47868f38051200e17e40b991e0a3cb479480351e7a00e17e48ed8feaa303015c8c051e38abe12d28efc5f920053e5e80385f91f2e400e02f83f49f2f477c7f58e6300a2401c8e580671ebe478c2ec9003004e479c80585f322d23e5a8f3c6c1200e17648018403200a47962fc86a4a3c7477c80385f90492184a8f0c3f10972000e09a800300d9477e80391dd8bf2476e03483f4905f2104417474d907e1d328dec26f0b96108c8de51d9a2aa) (ReplayFast.packedGroup 6 0xa1485585eb0c1a40042e085c5211242cc25480bd808e0faa039c0bd00e520b6416807090530a1485585c901323a9402784af07da3b0c01090b10bd620a403844af850a42ac8c58f8f095e40442e48834895f0264752918b1f1e013c1f68ec3050a42ac2059095081a428c20290890042385c70985e72262011c217843707d61d4c2558f4b02ca01b41f9873b0cc212ba8c5c28521560264752840d1ae6428a41ac3ed1d8602647528021009e20d48b7c0bd00d920d604c8ea5050a42ac2029089081a428c205909507da3b0c0108e171c261cf439d912f0cc2082c25783f3106a1d4c21783f50b5616cc8b74835886e128c1f2872b0bc63d2c16990b2895f0a1485590b100d2018c81184af1e0d1d4e26884cb0a7d0fb614290ab01323a941f6840b081a101484a90a32112010421d919922620f9c2e085ab0bc6404424284ab106e42cc0128f4b1f1e0b4c0b280df08d71d4c10543ed81323a94235828521560fb480885c9216217ac829866f0c1a195e4159189000111ae14290ab07da40442e490b10bd6195c2358829a31220ac8dc465781323a9402780511f1e408c7f181812146135c8f0446b88d602640388ea487db11ac04c8ea507da3c1c026807107da3c1c8588285215617ac39d9189106a20ac829866f2002183484485a30b82195c8cc845121290fb603183ed01323a94829918b00a220a28c5d0b101323a947a58fe302ea000439d86610e8a20a6890902287db00fc0ff846b21620a1485585eb01323a944148f070112018c00e80e11f1e013c03891891056033484a866d2002183484485c507da42ca414c03f08d6414c04c8ea5009a42c414290ab0bd619bc14680710e7e46243cf882b056e400430682632112171477282e7216512be14a900488d742c414290ab01323a940139089004a40442f39199212a19b40118f4b003e17ac1f690b30b8a11ac306845110563c1c8c4808900c600047f1913702d6462a235c2852156007c04c8ea5004a4044013908900463d2c1f690b30b8a42c42f5866d0c1a20a43fa846b083644c21f6c5e7095e0b9c1f680af0439480636f90a2a3ff12ac39551fd8bce46628fcc5d9233147de03880211d8547a602290c6a33301043ab480f8fca203a8c5c0e11f1d1d162f89198850b2adc82990b101323a94783918b23d241c48fc80991d4a414c026873b0e8a01c403691f71d86021c14284491e950a168fb8ec301323a948fd8285211147ee8fc85d9008a47bc1f49011083609ac04e51f781323a942248f4b007a47ec84491a3214610242ec91f6a3f7026475282858806428c1fb8284a3f30264752801f004a008c8088f4b23df090c2ed91eb85c2086a8f4c0991d4a414c85891eb1d8647a400f8025004e008c80890891e96176c8d190a3030647bc39d8001081247de3ab9094a3df0264752918b8cc2462c8ee9022a31717c440b42cf859e462a8f5c0991d4a00848f4c0991d4a414c02690b1238a3e3c894817100d201b4811873b0be2198440b51c580ce44a28dec5d307bd462e2e8820aa2bf00840364ab78bf20bc23a9c75301ed1df685181811fc51d3e2ad910a8e9701c48b282208b4b100c85144bb8bf2184a224c0991d4a05940be8f8f07ee428a142c0bd1f1d08f63038230817b05ac7f140998132017c06880cb212a3c1c3a582850132017c01a918b20e2067c04282472156414c11e902301963c1c80487870e9e0a247f180bd156d0266224918b20e208f4811905301323e3c02b8247215617bc12090111d8600ac13588130eee19848cf8f0700b20884145877c8893017c2249095050a462c838819f1fc6033c78380991f1e3b0c82984bb010a3d2c01c85a52021112622d8285231641c40cf84490076457a224cec301323e3c84483d3005a107c2248f07010e014c02f80991f1e3b0c142918b20e2067c82984bb010a3d2c01c80df202207e413587270e8a0272224c285231641c40cf80991f1e016425d80851fc63d2c01c816323d2404204ccec3050a46f48f59089005a016c8c5907120a612ec0ca8f4b0072404413f826b0ba60b343bd8749089242540678f071fc6021c0dd80988893116c20f844915bd46f68c59071050a414c1208247047a404485590230b9209ac16687770ef619843cf90091e0e033c84a8683056e0a2c85891a589ae3d7a8c5d1df23150b36015826b22a100c601882cd0415460e02b82f504452ade7c784d721d927a63fd881093cf179410d49e38a46137a274c5ab07e90a16829805f23be42ac8de84e9050a2c224e3c0af08910a1602f91a500be13a41429011007202148518401080e422484a85e707d6034410d8219021a0e3c876828108f60d9c8b987f3827e03a2274c2852022091485590a30482460a236d12f104e1832142d0a3050a033c065820704fe414c761826b00b247cc8949053212a42c433a90ab080e2d02142d0531e0e13a47c7805b08da42540688ec31fc600ac1359129215646f440987770ef619843cf90090576408c1df828488db13a47c78f07214611b42c48fe288db016c3a5805b234a428c82984070d0611b43f9866120124712142c28520e113a627491df215513a678384e9212a428c7f1858903a2048c203805f156e1d2e228877c89d3048c78382072146414c0688ec304fe3f8c135816f03a216947a584e90106066483883bf1512))) (q (ReplayFast.packedGroup 6 0x20f2851c5570b3142261a183cea0e313fc2cc47998f321fc2829cb5b0e122d72811c7e50ec5404601c80849fc7202c42d4f8f8c06400a4eecae1161e27743178fd103ca29127c1cae1163218bc34990a09d870eb41e683cf071a0cdc7614efd9dfa3f3c0e88f829e0f2b543848ad69d872cac3848b289d4b106429f4e158156072a30bc75f0eb113d630b8a0f09ea287a30bc4fd0c2d384620a8c7c90630eb43b2c3310ec91e8e3178b288f1f089c1504781866e18523bacc7d01722e823a3c55d10611cfe5a78c59012e29d2394c0b915e118460f28a688b9f15740e545a580ce0fca13bc3ad04ed16862e982cc8b1700e410c4449809a01b2018c17b00620f063bc8000838700f408f81b1038614fa17fc06121810b268ae82cc84cb038c16441f7895a1e020fac58303c10646904878a82ff17bc028900504460af41d0813985321e543d140738bde1724341860c800b001403980e180c647ca04dc0232342456c09c4099807e036a010c4910b9d001604d800501323a94783804d0042422401380710e76198422490b120460384808804323de42ac40d905281c3026475280212112009c0028f07009a01c439e910901361124070819d21464654308818f1f1e058418e912f01d642c48118e111c2a4544105837b20a609948e882fb05fe1d0409bc7a505ad038600280991d4a3c1c02680212112009c038873b0cc242c481187290136001404c8ea51e0e01340109089004e01c439e912f2212112485890230b4217bc85592032022414c1668ec3007a45fc0099128813741c400280991d4a3c1c02690b120463f8c0bf809b1f1e0bd409b409b8136026475290711fc605fc0c8878f03ee073c22480e1000a3c1c02680212112009c038873f0eea019c0ae84d72146162c19281f483ef001404c8ea51e0e013485881372045064604c8ea520e23f8c0bf80051e0e0134858902305e604de8e89052813741c400280991d4a3c1c02680212112009c038873b0eaa42c4811809b1f1e0bd48b385e91fc605840e8813709720fc204dc16120e2001404c8ea51e0e01340109089004e01c439f87750e7a442422480e103223f8c85191952166184404d85a50b161d1c1e081f6a18f16e43534747889206e43a3811e8f1f1124070806702ad026e308800501323a94783804d0042422401380710e7a44bc22482cb01351d1e04c8ea50042422401380051e0e0134038873d22120f7c8978449008600f48088ec3012e4542308c00501323a94783804d0042422401380710e76198485890230b421ca204dc20b05ce4042002c07301323a940109089080a42ac2fa83f10972100c85183f71f1e42c48118f07009a026c39d874d0eaa3f8c0b581d10266001405d828920a5026e010908901323a9420190a3080a42ac1fb8f8f004e3c1c026916e80431124858902301323a94783804d1c2238540108ec30136428c8d184ab215618448088025052601c420591a70e550a4e2e480250bde013439e873b225e1984409820b1036401411182bd06f60a3c14987410f1e09ca308c449008a026c85184ab0bce0faa04dc449008a431c36d90b28043112402286112156431c85992010c2242ac2248045218e42cc2e290b1204617bc04c8ea51e0e021c25583eb07ce179c20d901100421e1440b90528043026475280210e8e44bc04d82cf041606e483882cb1e97067408d46118892468c85180731e0e026475280870042013489480671f1e197c0b9828700da414c39e873b0e8e19848fd861120e11126858902301323a94783804d1e96008c224907102f601b40988f8f229a17bc8e290aaa307008c20191cca29b3c1c04c8ea5009a42c48118f4b00461124838817b00da1cec3308729a33e414a098c73b0eaa198439e81fb23060bd406f85a7043e1ca40984611a162408c04c8ea51e0e013410f82f5240d11267a584492156184482940bd8bce02f2308d0b12046026475280231e0e013403990090f164624036816502fa3e3c8d290a28893112404c8ea50c2240440118f07009a481485985d7229a01ca308c2430bb618440395209a31201c2903d1c51f1d48162e882d300da1de41055203808647ba8bfc5d322fd47de2c190be8b4b02647528027090a12b42d283e0a3c31a3416450d78bce011c86b51db900a12fa8dcc04107cd462e2e482cca16301cc30091da8efb023489e44af8f3e0ada1f6c5c910590a162dc85ad0d4d01ce14280731f1e12bc1f68ec301323a944159189212a3c1c030877d01323a941f68ec3095e20ac8c48828906b17242f5866f08da0b32142d0b1095e0a148558835202217242f591b8a12b008470bc04d00e120d68588285215619ac70b90a3212a462441588349c2f425439d8661216202647528e17204601443a290529c2f385c84a9189105612bc8588285215617ac800860d211217042e286eb008e42cc83882e3046e086a883c237220d42560398f8f095e0264752909500961df6028902300023e5c3be5095895e026475283ed23ed20a6010807080e712bc04c8ea507da3b0c010804f00e64624415873b0cc220a480880991d4a013c25790b1050a42ac2f590952146385c30690010b8217143759089216641c402382e3043608dc82987452045385e14290ab1c2e42c284ad189105620a48088285215642c441a8e178cde414a41ac4af2162) (q (ReplayFast.packedGroup 6 0xe24238845b07360ebc1d882d918da326463f8ad71746105437f910b01721a443128b41192215fc2cc84e10a06430216cc3b1075e0e6c13383890e7e385439b847108b60f3c16c845915aa2afc55c8ac5221610541ed85790c4a2d4421242d98712414c50f84f50dfe442c31e86910c4a1dd432a8b8b082a0f6c21287df0fc6200c3fd82d9173215fc2cc84e10a06126c07889f28eeb12141f28c5907b612143578b15067a0d0c3538bc502361a2407a8f4088b3099c1e78389075e197c242873f1c2a1cdc2388459187a316463e8a7507b6442c31e83e51f8e079450d8343162911662be8267079e0e241d7865f07620e6c1b18361090a1cfc70a87371d8611c422d8b4f012a033405383e708b210545aa8775221618942158b518fbe21445a84b55882a3bec22b83db0fd6314c3f0910b0c4a10aa22cc65f14e211645c5857f0172166476e850303ca28525a7c57d090a09ec14085e1169e2d54209841518d6116437f857f05c62d6e34586a696ab115c39a885916a31abc3834b4f81661dd406983d10dfd1cfe39b8267071211c422d85410aae156c2cf8f05079a322463e8c6b18a6326456a8a1f06c215e420a83db0eea115c3f587e1084a2d44213473784ce0e247618b4f0a82155c2ae83cf079a0c741b0873f0e122f5c5428c0719160af41bf869901ea0b5c3d687a90e6e21240e086fb16a302543128280969f1cfc13383891c2a1bdc761847108b63c142cf83cd07361c245eb8c6d150a301c63f8ba315ae105405c8b41192215fc83885991916192c281869501ea046c51681e51e492d062bd812f2246076a3f7c7ef08a52cd607781bc909743cc16b44f589ea29d223ac26707123b0c238845b1e0a167c838845884cf099c1c38ec308e2116c78284750aae1ffc838859f08b2212c63e8c0519322b5450f8c8f082a15e41d187750d6a2c3e22b87ef8fde1c1a22ccc6d17e631645c58c63157e0e8c2bc86550d6a02e438387ef08b1277608990b49097099c39fc3cf067a1c2459544f58caa294223ac47104ce0e1c23a85930aba156c2cf83cf067e0cf427a8647151e2774594447584ce0e1c7828ec308e2116c23a873f186a31b239fce1d08e2116c7618267070e3c1423a8647161e1cfc85a8105079e142427a833d05ca3e0a39fc45b1d8611c413383871e0a11d470e8b0f0aa21bb43238b35070618bc39f884b17f6320c35890b0966b2cd45a08b4f16aa2d4452684e3082a15cc3588477035a398a425c5510d261bec42587e5085610a420a83db18791cfe39f8097082a29a452d8a7b14ee0f6c27185730d6211dc21284bf10061f7a587cc7d18a630145ad8c89191e10541ed84e30a9615cc3588477097e2c3c4024e1d88b611c47618267070e3c1423a8c351932099c22d84711d860e1c7828475186a322c133845b08e23b0c1c38f0508ea15fc2cc850309c230d470e8693218218bc5ae4e1d88e231b261acc351bbf1c246354c358d3a1c2463e8c0516b6322450f8579082a0e94357854b07b61c1c42a8b0f8fc2109c04a80970e8e2a0a50fcc7d0caa2e8234ec70918a511d61c386f10dfe442c34d869d0d22189432283e50b66187430d86bb07e215fc2cc84e10a0643043778a1f17d630d461e8c4120a60e9435784150a9615e470e8e1f0e0e14fc42a84750f79287e50f8bf918b231c450d86af07b60c9c82e833d1629287e50f8ddf17e62e2c50a86af0caa0c9c839833d161d377e20a8dde943f2e545fd8a1f0caa1abc1939073067a2c626efc54b07b610943f187fb092611d429f8ddf0e0a3762860cc5518fe31b46458a2d082a152c1ed84250fc61fec24d80eb01e242d454247bf8f7e216a859c7fb0925099e133838d08e2156c37f910b0bba19142dc86a704ce156c8388267071a156c37f910b0bba11c432285b307e1217642e8706a0a730f432a8b829e0b0ebc1e6449f893e14fa133c47104ce213663587e78e1231b216cc5790d6a138c23b84be85ab157489c4267a0a611c43238ec3216610548608c0517aa326415e837b0af2099c541855d0716072c85a80cd01d60b643d2837b19320f341e783af07620c745d0865f15aa0b5432a80b91dee09b478242d9874a1bbc1e683af07622e8456a8255035e1d02133cec3180a0e94377837b08b606e42a98097109a32242ab87e70856109c1ec82670eba070407580ef14561414259852d0b31099e2ab81ad1d8630141d286ef06f60af43d887c10e8211d413382d90a0a13fc1e78a2b191e0c74357812b060d0b6625984b101d61a440e090fb05b11f9e2ab81ad06f63b0c60282bd08e21f7c3f390bb0f821d043b3847504aa07045d080eb01de28ac28284b50966178c8cc83e900fa034c0d180b3018e048c0ed8ad4a18342cc82990c122cf1c245eb50c1870618bc2a8841508b6430434a86fb10961f94215809722b71c24542514d835a06bc51b50c1870618bc2a8845b0aba0e2c0e5809508561f9442586950df542ce829847108b630f45e28c7d06f6154431790b318e20f6c34c86fb10961f9421480950e8e1cfa859cec320a631f423886470aae42cc838c57f20e142ce5fc8c7f0c5e31dc35a90b18d7a0012407c80f084921362a5837b216618bc34c86fb109621343f28737084a42c41ed8a68a167152c6298a8307b6025c8589023084d42c61bd854b012e03d40e050ab818e) (ReplayFast.packedGroup 6 0x292c599883305161f4c1ef83e301ea3474652823b080a34aa917c669008600e40db81b5226e007c6728c9f19ae172c8c18cdf047633ac2f58ce2a30706dc0d9828b0be2014411087850f1644248c4918319d2032466a844902ca35cc66c4cf5a45e33d4677522f84d609bc6bc522da45a0a341448d90a45b14f4299852b0a7234041459132a45706dc0d980c8a45336041448d04884306d40db8420a44f06dc0d980c9050e1d2a210c1ff003910769138421083a3392913cce70846372a912c1b5036e488e00e900b8b6e0fd2236c46d102533d61368cdc99c706dc0da913719ca00e40218c9f19ae1014805860d092220ac67a91890bca00040bd8ce3046e48820eac12903a91ffe2b083930ffd435e303806921ad48861718216a43f025c0df521d8a922cd290dd0f9007a47ba90cc14f02a600720aac3b50b0605540f052178b6a16ac3534143876a050c0ee52158b0605140ef521388aa1cd440452118b0605140f0520f876a05440ee520d88ee139c24b51ef8ad247ba70ec35906aa3872905c56907321bfa8a7c569229d0aa62f2821c854b0aa41b082a4a413041c7f5410587220412903c4770f8148162ae859aa2071ab488152018aba434a133c2671c2947ee05690f89c2b474470a51ef873242d28e8c7130e4631528d3c39921f210fc380511d8e3a1c4c62b4b818afe140c2cb4b098d2a1a5c621426784ce2e048448b08a18f0ce41e746998d320b5a860c38d04ed3d361c6910a986b166429284de967f15f41d586b5167d2e06133870f18691e66390870f18a1041608281c4853302e414c879908ad2d161d790e48eeb1bfc88584f58bba431c3224267970213d483982670eea07b43878b44845308a41168348968b31441c5855d216a1d1c5a28f4d21731c6462b4f4d8dfe3c148608c3f0cbe2e1c066865101720abc77b4bb98616019488e4b8184ce1c3c5c090728c230e1c7824267a0e6099c3084b8194da079450946118c22283a59fc12f089f1c1c85c81da84cf13d4839844f0716157485a8b3f0dfe099c8604b3f8d3a3152506c0b91e99113e8e891a7141a2cfc628844f0e12313a227c38b18a20eac37781af0ad21bfc78283cf079a42d45c0831d05ca0eb412a8bb917d20dec3578127057a113a8e8c1ed0e22284a8e6c7970531469e8d389bf03d228328d3c1e503da299a8d2c7b506a51e5e3b88796a3430c741e75195870e09da8bfd16f21d20702838c55720e1440619e83ce8f8b17942f087028f5b02b4880451f85ae1e943d687410f8a147c24b516f8c5e154437d514f8732442a8a6c399039110ae20a842aa20711dc27284c2a1ef1424879c57f0b3543062cd859d0afe12b428450b180fa036a27ac4f520e542ae1c483cca0e7414c55e505d866e0f1a829c70f15711cfe19f83ce89eb13d439f8e14a02311c42ac85969f8f029c050801c968311c4057863f16811cfe0f38f93072a1cfa39cc73910011cfe0f781e70e7d3e4e3918a689f0710542124f4d874615dc09786b103b60c1c7a0c7b50ed938761148e1c93971c246074395872a272a761c47d01d1387606282a09c2b3034647c70f1821314e2bf8598989b1d9c40049cb8aba385239fc9cb21f21c7462744f589ea1cfc61ac3cf06862c3227ac70f09e9302e1c48f0489eb13d43888c4c97db1c243888c4e96ab02ac87c49cb8156299a27ac73f13961c3c27a838904ee0f3c19f8b5517cf0a442ce4b558a0614140cb86bd0c961c245aa4b938d5e2f9a5aacbed177a312462186af025e1a5c7c944f5871209dc1dd86f714d22fac27a86af05220f3c2ce833f0a0606742828bbb0d7a3104829865f01ea3d325a8c57f0a0616625a7c41508ad2d0687b844a940b1a4c34a8bb68e7f1cfc5024b0f80b20322502ca0f0eeb1c3c509473f82c207ac0f281ed0eea281439f4a1f84824042502ca05143e1c3c4e58a68955f1abc1834a1f94ce313470a85690e16313a3f8c2e50c951cfe39f87f10aba302a502cc5114da272e055874690bb0eb41e647f18eea385439f477587120e5439fd14f0e7e07c40f389ca8e7f28140f28aae8e6f160486545138dde1ad415e885c89eb314c60684bd871a3c1223ac3b72155116630183f085b302e42bd86ef0caa115c3f587f10e6a1ef43b9885903b612f4383429188e2116c761826707121cdc39f8e1505222fac5fc8bf3180a301c52d841522161bbc2bc81ad0aa63c142cf83cd0c4a2dcc556839b0172195422b87eb0fe21cd43f087bd0ee6216421281db0e0e0f6c25e8bfb20e22ffa148c47104ce0e2439f8e1505220b6424285130e6e116c782859f079e0f3418e839b08ea41c422c85530ffe29d43ba8a3685b30b64538854f18b90b662a5855314ed0a46133838908e2116c16c8f050b3e0f341cd829118e231746458b95159210542bc80b909e90a46133838908e21cdc39f8e1505b2116c782859f079a0e6c22c83cf063a45343ff847520e2287c63f8a75158a2e4c5e28c770dde1abc2be837d057a04bc18387b30f6e1ed43d0877110ae076c1488706943f10543ba8ad7153a1abc2bc87ef8caa1fba3bac57b0eea02e45d18b8316ca2e6435782bd025e13b41839103098d1dd62bd877509ea2d045cc47759682324227ac6af0caa2c3a22ccc7d18d632245d08ad5082a41c405c8b41191d0b661338389079a121439f873704ce)))) (q (q (ReplayFast.packedGroup 6 0x2d340ff8bb9807200725a6cd5b19ce08dc024836d036a0d6c0db827b000609ac5a68b61010600740d881b3117a22440f2886496c306d40db88e300392d360d8803700fe34945a5c1bb1479060e69481831a411f3e02887cf0e892d26151922a85a30b445b04b3b8366099c6ae4b33966610142058dca966732ec1fe8cb68ef31de451f4ae586da0d8c0db81b30192446c1784237a3e60db41b181b703660fd430382a3046d292e68a8d311aa2206c06f81651b2204d4179911e93cb37e486c8dce937701340278d0b106e33ea3bcd12104951afe25483e4884705646a2441d883a4002177c1b304ce32aa167c4d50d7d045630d916a8093012489486e51b4d01268948da7244a0b3c024801f1b463384037836d06b614ac04082ef196610142058d9b1b3e011c022843904f635ac68f83e50952108c105877f231204542d986ff0c910bbe01d80371b36347c1fe8d5703760bbc681807d036206cc0ac8d3f02c607444dd42ef819e367a0acc1b503660562167c5c70b92366c0238d6a8137084c13d4049a44a007c0078da32252369c03781b7036617042d585df0bc217746cd8d6b1b660bbc6598049080a1de4242911907c21f543a18731059e36640388051009e026a3bccda7196610146b581b10ef21dfc10582cf05963d2c6cc4779a31201c402788371a7d0bbe6d98d6b1b360d6c29583690a7200dc68f84b705de1244169807f15ed11be2ef844d88720fa2211c4ab0952347c1698db2878307a423742098e7601c204dcd3f177235fa040c1b304ce355a037c35b06da0a0491280811b5633840378d9b0136011c0228d1f0076007c1e08d6b04121dfc8c48cb30846045641b8114884735ac10487770cc209c465985e90c0e180c6bf824b1b72014411186af15c90f060238ce1008a00ec659801f1ad636ac104877f2312347c1fb8115a45e34fa04dc03b1966368c08a840d0135083e3bc806c822b00ec65980451a3e368c0be80471ad60f04104406f810233846d592250a7a14ac29c83d90b96108c226806f04e235ac01c80431966347c08a8da30966100c2468c32822b00e4659801f022a0f7c3ea87430086347c01c8cb3036a06cc000816102ca056469f4115880a026e8948da680df14ac29e83d9089a02046708dab084648941ad836d050201bc01c80431966347c04d8d9902f6279408a8b33041e2b7a08acd1f0362292c1ec852b0a7203d459d8b49080a12cc28090651b4d026e04d85e52442090c6b78da68137347c1ec852b0a7236cc25b8b4c80df14ac29e83d9089a02046708dab0846489400f835b06da0a046b5809b19660124671806f022a0b945a48703169636ca671c42315be44a4128406f8846172c6718161033a063c6d18d3f0806013c03783de99c7108c2e581b1023612141f187d50e62082204dc1b1149600dc68f81bb1aad02068f98081244a026c66380391af233d47cb8dd719de382c2d0829d0ef61e7c8948dff07fa19bc6f484dd019e344a14ec1b3013b099c6b0409b810248947cb8dd7003e44a46ff840501360a7470590d905e220943038661013a363a14ed22b053a338c6c7409b810248947cb8dd7003e33bc8c18d79008644a46ff84050b8e34bc689804d212a026c39d91891bee198441590091b1e47b42f68e1309aa444a8c1d183225237fa8c1c5a10efe4624202909500e220d468980511c1648ac14e8d8e9f2f007c023803b008a35e46638d2f230646146fb922f1a9a48cc03680511f2e363a919c1b5036605840acc4d702b148be027816500d946160be8001089210346898ab71bfd460e677873d225e462c8e98dfe810347cc0404d6f880a2cea671c0510bde489a5a5c6931695327e2fa815e969b12445a44b47836e06cc14e80c8906701ac06948198bb612ea3ced12f0f3902061b6836301020a8c32b82a68e930c2c8c246578c0e0bc2319c1b5036605840bd81651ade34ec1858156883b1e0c0384081810206dc0d982378192034a04ec0510e8902061ad836d0502489411b808119ea027466e85cd007619a430c801f22a21dec3d7879f0c66107406784dd19a90276295853d244a00ec226835b06da0a0411b80810cd2186467a809d0b9a08243bd87af0f3e2064319841d09ba033c68244dd851a0ada04ec03b1ae2108c03f8ade810333d46bd808119e214f40d8852b147a02746988045089a37642118ade813b137467840818b9a33c400f82090ef61dfc3a491890fa6020401d8045199634c429e85330a5614e40db81b3013a11240649132813b05d46b1408199e2007c29e81b10a5606cc2268dd908462cbc5258a9507be0f8c04e8ccb006e020469880f113c9027629e85330a5614e4202809d1c0602d455b9132846f48941ad836d050214f40da81b10a5606dc89b8043089a08dc6ec8cf11a62108c1378a4b09bb06ec6b142378a5614f40db81b5226e113491280430072007c1ad836d050219a411b84dd19ca327c66b85cb2306337c11885e90bf6338c67544dd84de13742118b2f169a19545a344dd84de137411e8d8089bb0a2c56d42378cd2010c01c81b7036a44dc00f820f245e09bc4198cb71a4608dc6c0828b0be2014415b9155044108de0db81b5226e08dc11d8dbd1ba605ec2f592330cae1372919c36306d210346e787892226181c41b923189aa0c52419c26f0362108c2e58819165e) (q (ReplayFast.packedGroup 6 0x44b2010d0d900421f2c70c82cf13c9060e00481b3104e20ac884912f23120f840388001009e05840bf8d190e9205640c1417f82fe18ca1f6c1b31ae2348c2e48dd90bd61834413882b225e46248a48001245e36f40b087491a890f0622d806b01b105fe079820a80e711ac103803d001229bc03980710002014402781611a3a34f40ac817d1b0d01ce2358207007e00f4020800f14de02548c4882b078205fc028807282ff4624415873d221201bc6bf8d810e4e3474341861b0bfe00848008d930bda17746cb86890b7d01ce2e4873d225e082c409837b231220ac39d8661035601cc1f69005193619b412a829302fd0f066b88d6b1ad2171c34185ef0c19081e537846b00de06d40db84510fa6106c2218207078201c439e873b2212198441c914b1ae236040ff881b003a018c40c43c1836a06dc0258051003a07fc6b4420788d629bc3e9806f0886106c228806b040e092c3fa83c100e11fd6037844308361cf48c49109105620e48a580731b010f060da81b1036e06cc0258051003a35fc6c0888d11761a0c8a587d11aaa1fd41e047d388a229bc235806b00de06d40d881b70162098c13c824b12e2204c3bf918900e20004025805102c200743e98d5492e301bc0db81b1016209e42288d6b1ad21a0c02885ef00e21cec8c486611056206c802900112e129be235806b00de007c0138025004611448db88a492e320641438bb8914b35c469185e1050609e410e82e1049d20e620d843f0886367c8a58d9a906710fc2218dca903306c40db8d0519fe110c13c80b08eaf369c2028d9a8e9b0a5468147279b16364486c8d808d7f186c2e8c5ff0cb911ae024806310650f7e21c9130850700fc14142d38e2231fa141c5e104f20862098c009006a012204ec35b0a56191c32285dd0dfd01be037809d00c6344a06ac5d105a611aa04ec06f013a019c6a6409d850604c404e8dd700de002406a8de900f60f7c8fc87570bce092a1efc06f050601ec1ef4283816604c46c7836d06c606cc6d582a105120a0c545413180d201ba04ec1b3013a04c46638027080637dc03780671a9a00242288d8f0d4a358400285a78be620e225dc2430975112e144817105ea11248b2821e8263017c037c13100dd10862f186be826344a46ff80d51bd20db40da835b036206dc0d980d1198e358413384051bae44dc020843b084104b6862915081ab04c406a8cef008204b402f9224825b04b42254451836a06dc1008069003904c6098845b0a5614f4222812d01aa33bc06c836d06b606c40db8035084309f4058429d8ba600cc8ae9150825b36ac0988d7901aa33bc0da81b70196331c6b0802500c60a7400e82011b1e2d8409680e11a9a2d24705429d81aa33bc0658cc71ac206cc0208dd707fe099a098c29d08a2363c210804b0b4e331c20583ff081204b46ff8dd71bee353403191a31a2634bc0118819048648bc0988dc48b4f017c210c0d519de00fc210445188a2331c02e8aea88a30a740da81b707fe375c03491368897116c06c428383a2358206ac29d01aa331c04a85a681ab0354689809519a9035606a8cc7050611448fa8e0a85070354663805f01aa331c22d853d0a56025422581b5036206dc1418dd7083e25c43934283812a0db40da835b036206dc66f9137114a25c4141809711f91c9e537801d1ac200dc0dd8d2e8b4f116c29e852b0896102c1ff8dff1bae17641f4800900dd04b620584091bfe0fdc6fb40d580d602cc04a845b01a902ee0fd874d0cc2088410f80bb0b4e04b43934cd78a060fc21f6c40b0bde0fb266ac05900dd2ee6031922a969b00240644b4b8b86183220ecb33083a372a5a4c16b0f9d274e202840d1b9d08f6034823c93a301241ef80631941111e33480f7851647643a24007800e03da1efc0b301a508de01985d307be1682024c237088e01bc226804900fe4892429d0090cde455426e444d8bbe00ec2264049a0162d34223823700920db41ad81b103662d2401c803704f62ee44e8885313a6337468d81bb1462033c03e8cff04ce07442008d3b02b235d24e9c23716920d6c1b6803904f62ee44e880370092274c1358cd693a72ee41ad836d046e2d2401c827b009206c45a58ce5169a111c11b804906da0d8c0d980cf00fa3354133840119d247cc0ac8cf1054e3364146816313a527460d881b3151228f40f2807d13a12d2e1358b4a977308dc5a48b4d00922ee466d826b23161dec3cf91f315ca358c67e866f09b92ee601c8d5296c306cc1334b4d969a1854675804906da0d6c0ff800f04f635dc1358b60969b18546758237036a06dc6ae8b4d037634ac01b801c969b1854675823700920db40da835b036206dc00e803904f635dc1358a3c87bf43f41ef44afa31612bc3bd4447a242111a5a4c1b5036e0072575c0390841214e6708ce4888f111c5a480e1088d1f4e0d881b31176218c0f2888c888f0db45dc8b4d046e0124037836305422bac223922d19c6339c67a918b0efe1f4c67d8853245133ee01d922499eb343c1448d8a99cf35a41448cfe99c7186c8d64447a0162d341b1836d054208dc0da81b7088e007266fc1b5036e00ec00e4aeb86c60db41508b4d046e012466f8cd505124894223c53d0a5600ec223807f15da2ba422e8aea96930db41b18b4899c309ac6b84bb9836e06d40ff8bb9046d2d3611b81b5036e) (ReplayFast.packedGroup 6 0x158c2c446358afa45122d1c6370b4618d2398c7231929010602084b28e5b08142f64141a1d206aa09dc14102751c9e07f810f0039196e2d5865a8c6704ac0c2462381f600722fdc9a50b7d17b6161801c8bd710b41d391cc8b13044c0e642358ac608d22b3c25b0c450da61c883688a6704bc2bb81d6894f0b0425344d3872242d214ec5650539112e028844a88d717bc5a544438ab62d02220c3fd21a110fe1fe9066886707cc90e41d58aee0752211c023245d10761be8b3487db01548cf42bf83fa0afa1f0c1fd0e590a0e1c0828283570e140d543d9806646f21e0c38322dd0da62b189dc85df0ec441e42dda0ea1b1c36a86d320d107261c581c882ff17840bf40e385ba038a168c047231d0b3e1c6874e8573011c772429d8de210e4217916122150a4e1d892108507154c90f42518b0214142cc423ba26246dc13d4235a16a072c04481108463153407883850379041605581048053450c0eb4007810e00a400342078aee04a40eb41b787661e3a0d5c555037d06462b381ca830718fc380417f807e09e410e41598866110429f41338ae611dc90984c081c7038c8f0413180a2401204ec61b010317fc32c40318bba465a00fc4390c810006098813301b204cc1b68363010200048f982a680030204099801f000204c44e8806f013a05642fd8031235e17ec118823f13a232846598ccb051a32d48fc8cb70bf632fc1ad852b06d214e4228803d2192329425982e9199e12341684159813a0004098801f197e32cc4e8806f19860564665866f0bd611440bf803d196e3294200911082b302740378601235d027600081310266328400f8cbf00de32bc02a8caf13a232cc0bf8191196e332c04e85c708022082040c00102622744037843f0266007c65f8cb306da06c41b181b70012012c058826304f232b404091b7196e10040398cc30eee11443308caf05421d146718cca810304c4040413380c6007c0008131197e2744299852b0366033465d8cab0b2e16240998cb707f6099a09ac343049104ce0da81b1036e06cc0209137003a080447788ad11aa09240f381e512ae0d0c43d401f803e04c602f8131244903b60578640803f0004037801f013b0084661401f810200044e8806f236e32dc65981b1036e2ccc21f80cd1942007c22880b1195e098c13c9009195a1e14019912f1025007e00089d100de46dc0408b33019a32846558cb70b8e1824659836d03620d8c004801f007a00fc8f98ca5195a332c153866f051a1de404e820b01de03b41e191c3057232bc3cd860722261d5441b84b90266329a04ec1b30eee1dec330879f20120ae465783bf03e2079c3c4823d196a0cec4e4408180020bba039c0330ba64542018c23b05050006000806f004317e47f9400180d601bc1b681b106c611ac00091b70eae008420584051666274c41980310012007c01e803f23e6348c6b88dd915ca0a9c2e48d05009a0a343bc807300da1f3c39e873b1b0244bc3aa860722261e24105883709720bcc07681351a8901ce0b08165084500c603781b1036e11440588d81019a098c13c85ef1a0a35c440b8025218a204a010c00108d601bc8db875700d60db40d88363036e06cc6e9802707fe379421f802108a202c46c580cd04f20a8467a8d5d04961afc51f8a8b1c0607943e74021880637cc013836d06c6002401e91f31a56380c5728d0f054e0134010806d0f9e1cec6c587550c0e444c3c4883709720bcc8dd8d48804305840b281591a91000659d846b00d601bc0d881b70042000400f8027004a008c2288833114a02c40bf827909a50006010846b000201cc01891f280e711ac000807308a2010401e803f1b36376433783ec80e711ac0108001006201bc0da81b700e644dc0bf80031bd6367c6c185c9010101ce6cd8d8100e6014404e807082ff177c8cc409d9b3648b404e403180de20cc04a81ab036206dc004804b00d2018c058817f04f211bc6b88071193a36041498d0480030084235806f06da06c41b181b707b2000401880090096018c150817f087e1afc058826304f201c414e8d6b19ce02720bfcd9f0306360a018c001004211ac03780310322360c028817e83230db41b186bf019a0a820bfc5ef02fd060e6838191103505fe037836d06c61afc91382a0806300042e383d9004211ac035836d06c60a8c0188d7f1b3e36b4028817f007e092c572874d15d105fe037843f036a06c40db801d016207fc131829d1ad500c6039922d00620134038809d8e764624330882b200a1c9a018cd0100620206028882080e701ac0598031019a17ac3378d8300a21072000c46b08a200fc01e80690b8e008403781830002347c68d8d2521b210fc698861b168e33e4026829d04c60272000c45108d600f401f85c7030601a401080010e7a1cec884912f0cc21d541f087cb23e601a4228803f0b8e05fc01e806b06da06c41b18073054e08f43c4825106760c2c0408d6b041603d44df40818c0e26ec03490d9149612e48894073816600c486c80cd1b3d0006228803d007e171c0c1860700d201c4000804d02fa05d44dd8b47006243646ab40318a7a14cc2958539226603346f5402188d629bc1038009008200f401f807301021a0c1e08b4707da171c0c190d9200235ec69885ed0062387c6e3830d046a0a1c01087d10faa1e7c3a187310572000410583bb02c2))) (q (q (ReplayFast.packedGroup 6 0x33146ea802701ee2dd46c6821f0f16462466c421f80a21bd410f8e090be6088414385d0843f1bd437985fd21ce198c1798287043d03de07b8b751a46090c1228cc51b1a01446d48e050e8a1e2c8c48d251baa34be0138cd89a4b36340288da91c0a1d143c59189105247f467640f796ea348c1218245198a36340288da91bce34ac70287450cea1e2c07b918904c601c401380231baa34b417082b896eb348c1218245198a36346d4836f06ca34946ea84031bea34ac1518e05051636341b286f106d635cc3528d4b063638241808b749a571bd41b783650bfe038415086629a4b343c69182431b1a09146628da91a4a17fc15c8e0505c234b401187cf02ea357a694d1fd08de0a02692c2631a1e01446d485ff1c0a34946768279088e3802692cd0f0bfe381413180511b520dbc1ae8095050203dc1ef86751bcd348e6158245049d30ae0ff85db0dea1bcc6154d218bf2093a68ecdd11bf634662ff8d0e8d87135436145a38df2168a5bacb750e122dda122cf8f04892d9e5b38dd107fa378a5b3c401080e37321dfcde10daa36fa122c241048a1b9c3668dc8862736a46c6836f06ca0a8c702828b077d09161228da90472363412083131a3236346e18d4b05ea0dac1b2831106de2d9c07082a3077d2d9e6c68dc31a960bd41b5836506220dbc6904313848a08e46c682411b860dbc1b2836b2276382418982f71a3a2d9c690c2a1077f36a46e1835d06ca0efa5b3cd1d048a08e46c682411b8644ec70482f706d60d941898da906de0d7407082a3077f0f1c6af83bf16cd34761228da90472363468cc28b051238140708d109a2b180c1784d138cda17fc6d84d0f8dea1bcc0ff85e70b7d342e2e385c51bb9216e1c686fe8f3b09b48a842bba2a21e7415d46018b261d4a2fac5f50c02092a3b8c57d075210b432a877110b5341e07889d1103117ae05c85ea9a0b07841334d038b020ec40f04d01824e451418f89d299b301440384a15871633624f5ca1513d6025c4e04aeb80262baa571c62d15c533fe2ab84ff217933f62fc83f099f70df40de44c38aee130a572c0e115c9076e1d181da84a3155c1284cdb8712167a219c37d08651dd61b680010c4a0d6c14040bb8ab61dd2029c0530175144e1d2851285b30eac16c4cab9cfe0ff474a4acf959e3bac780828b1de12b3e66d8cab202d0b0e0088009016103ee07d82c28adf15bc2b8856d159d33e630385be99eb0e4c3814cf181ca0462674c1ff19d133be2b487028b130e442c44ceb880a41da672c28b19c933a6101827c99cf189400042c389020b0a176d13107ca1cac2f182ec99cb17c48df4cdf8d623e1a3f9c1ff19bd02a6054801c894b16c42dd864885870b0c3f9449f894a127a671c7f9092533861af80e899bf080412445df8bbe0f92311c0370c460212544ca8915191da63b481d68bdb438c2f6837299bb017c06c428d851a0a247d24cdb851a0a2480f4cab852a412262fc5b50b561a820c8c0ad03212bf62a385450a86317a545c52501d12a2654582ad15112bbe0098009023d074e1d381af03a5076e2bb812f03b50a5e577829715f91e4e34b8caa860713c409489d3040d0a3e5148ad303ca2a020e9d0bb0f621d040e9828f06050a5e327857d035e0af41d286ef055e330c12a88550ed61e4c38381d706020a5a642c2bd19851ed61d187b497a317943514bc7978e32145e84bc78d2a2f1a66cc56303952cd61d18b3494970e945254bc78d262f1a66ac59f15a1212e4258cba8d1f180c3474ccf999e18d23dac76d0f6a18da667c76d0f6a332e3578636998f0e8c1d58c02998709541bd87a0997f0e2c2cf4637857a0c7c31b4cbb86fe1bea65bd1ef2436047265ac39706e532ce3358fae8c8309ec30d85e10c8132ae1be8cab16810c1e18f8306990b1a5c642463389e218ca657d0fb0839089e11383b321e132b62db85bb0cb1060e1cb8182949715d45254cab81ea2cca5c8c64d1721329e34486ba994b158437f4ca1875a417264ec0f519371a5c16b4c2b8bf216fa5dccbcf16c31c3c5e949d193a21d825acc337079d2d2e16283729693176c10d4b478bb609fa34cc0f50d312d061be854f01ea06f2299c3a30a652cee023919c966b04bc2bb83071e82075a599d0fb05ad1cc62aa83850e6206aa575c00902312ba62be83ab03ad29be1c9869f0ac21c0a3b2c3b30ec9292e35a870682a305440a6801c93cb08cc03282a084670a9c1508601046512de8db84b693bb120429f49d38eda27463ad81848a371f843fc84270a36124a2f5c2550bd527263878ad293771c3c5ac49a581d647ba3cdc57709ce1e6a4b8c5510c521bea42dc85b0e0d255e77a82711dc5235601b811880c301840ab48178c2e205a452c54f01e213e424d483987420ea460145eb8ca217aa3c7c70f14f9130e358847709ca04bc26147318ece1e3a30bc7130e6100a635884770aee00a20c5c617031520662a78818906747bc172920a9037153c1bc881981e206f240bcc2710271c3c61547f581e2483201ac38f042600d23e9cb270fa31c3c59147cb870a43523cdc47700510bee160831085370bec14d478f909e1bea3bcc1e100c242fa3abcf9f1dae0a547d9436786ce09ea3aacc4d24191d3e3d8875c806b00d413d405d854e0a84300805d04651d3682490450cca411a3a4c4e721b518de09383068b13) (ReplayFast.packedGroup 6 0xa5482a428d851a1d5a2e8c381103112361d5820686df0dbc24645c3875a43fa2cbc5810a770ed40f0453186ba0f32294c6931d8113a61c3859e896b482c25691ee8943140c13b86bc891b001c13e43c787160f1a237c54908dd062e40c80f1031511be0f9858f220a10ca235c0ef030911462a7869721b9111e5a08c4d092d10ae230842a839b0e640e6441f866245ea175c38705d50f7e15e83210d622cd2175c2c106620baa1dfc2ab04cd0dc61d891f686d7091c30943138aba1662188c26b0e6101ce1368072854f186c30f82a685a316ac2d9864480e30134205807085730e2c78242ab8b021662131c1e703e2271211bc41f046d09163058a8e844b17343ce421f8aae165a10cc55b10b50856023800708a2435a0fdc051088d037606e91e2803f14c4294859a803b0a2c028874a800f001c00f86f10039065623b89e92419041638c870f1659037602191ea803b2c343848b0a800f065406e801f0072017c042836f0a7607fc00380d1019e024c00e810501f643b2082c01f06de0d7410a821b0bc20a02003c007032a0374082801f0072017c04281fb16ce067c18c83be83f7001c0ca80dd020a007c01c805f010a30ac37a853b06e20d7429883650a520dac29b81ff05a2179c59d8d0f22a611ac34785ff021a43c40fd84b507a2417c20382451b4a34746c4828b15e107ee8c6821e820b007c01c805f010a30ac1b7835d06ca07fc6ea82d10bce2cec68791532262041423585ff021a02bc6c68e051a5a33b46d482a305020a2c2268de70cea29440dd8d5e832b065461580071baa14c40ff85290dea14ec1b885e70d1e382400f8b3b03f637d410c86c91c0d086617186d11b8507ee0ca8c2b000e37542f381ff0a6214a437a853b06e21a3c05e84a91c0e1b147044195800e10340ca80bd0d9a14c40ff85290dea14ec1b885e70d1e37f425486d91c4506563798dd1032a0ae46f041958daa1b1c6df87831bb903760ff80071972179c29885290dea14ec1b8868f19a630ac662819501ba32f20cac0bd080e330425486c719a1037600f83df05a1001e37a836f0a761bcc1b8853106ca14a41b581ff07a6001c2e3840501ba11ac34785bf0bd217fc0ca804b00ce018c02f83ef19520c6c1558ca31962334c6668301052a07ec5b78b6d16ee089432986b309410656003840503fe0374235840107fa065465886f30dea16fc2ff8ccd0a6214a429d83710d1e334c660801f06ca0dac6b98ca906360c043828b00832b07fc37986f50b7e17fc2f4846b003e0dbc29d836b0a6e00e4042821904c60c440ca91d5033e03a400e8fc70126033c8768d851a8e349c6e084b923010c466f18dfb019e34346d288531b11087e8ea819f05d503760038401080a17942f085ab0b8e0f4c17884e90096019c034805f195232c46608cc919a2328c2f78d2b199a186414a80dd043e334a06ec1fb0d0e0c042d4878d0449001e6158311198a017c274801f18560c44662805f0072021437a853b0de60dc429883650a520dac0ff846b0d1e16fc10d8d8d1c1217fc0038de707f637d40ca819f1a960c546e182f90625001e0fd82cb010a05841e9836f0a760dac29b80cf01a23444676809300aa007431180dd01d234b40038195091a37d2188c4031bea0c4410f8e090f061b1470343119ae6370c00f86f30a620d94378836b1a9605c42378d8d06220bd44eb8b010b86382436586ad1c0e2bec2f291910d41170e37986030d8511be8e4923123ad007e8c9801e88d71bd43798cf8848b1a0c3368db081ef181435c401f9a4603dc00f87830db2365210fc6f30571007e122801f01ee087c36c8cd08573180c26a86b8843f1e0c69142118b8e10148d8401f803e1984412878b231203dc2f78d2303fe1e0c10880470bce343c10f846b057211bc19e85d10b8634ac33c836f06ca0a8c5e8828b0b8b2e8c3898b7c8b871bd429d83710a6214a4707868f0d8e001210fc0510b86171410f8e0f081620a48db8cf688d711ac205860d0d06344a235c6f50a760dc429885291bde1a3c6f842119a461e0c00f8661104a03dc2f78211080a40043408b7484231b646ee401f80a203dc691801f081610143c1846b042201440ff85d10e8a34ac5e8c6f50a760dc429885291c361a3c3638e208ba31bd429d83710a6214a46da868f1b7511ae2358d9d05723682235d0090e8a11ac15c8d2b1bb50ae61ef82b888d737b40708d0887bf011c1b7835d1a51087e2e185c51c1e0f7c6f7401f9a461bcc378821f1a4603dc00f846b17a220ac8c48d2f00a2348c07b801f08d61d1409882871bb61bd42e84bd19a1601443a285ef04460bcc09882870c1a33cc3638d17004e04c41588cd90e7a44245e891b09a2f1bcc6f090e71bb533ce32f8e1a97a31bc434b86930e1e30c419e8bd896eb1b646da47838de61bc410f401f81ee348c00f846b8de61bc436c821f1b69007e02880f70bde348c3a2801f1a3237b4341846b05c60b8470d8d330b8a008c306878319b111ae02887450bce1bd429d83710a6214a40ff846b0d1e3882235c0510e8a1bcc37886c708d5087e1718bd0803f01443a280f72012343c00f882b231220a42ff8d17019a33ca00fc0510e8a343c02380f7043e007c2fe846f1c1911ae5e88e1a803f087c2f386f50de21b3400f8004843f19e423540f781ee34646918243048a)) (q (ReplayFast.packedGroup 6 0x22ba0c4c1891e7509be0cc8b4f03561be40ff8933116609bc07785570622079446d82ef0b02033c2cd42bb879e09c40a0834311e618ac478424984e20f3c0ae81410c4a16c40078203002a16f4102801906e614e429581b10a7a012405880d1088a0aec0cc86a30492067c8f183ea849307fc2e685b10b7a1a8c0d88199002a06cc00d82490c86055c2948b4e8c870cdc44845cd9aa609b46ab45298a5209b468d81631a7514a668f81631a7d0aee0078015067a0cfc0424271920a1c244834199801e006c0cc811684df07fc49988b3135203bc0f98310837f06fc138826f1ff906fe75e826d1d7d05760a083cd079e0e2c1c381bf0b62003c00d85bd026a0cdc8b886a3077607fc0ae82bb167614a47da826d1f3514a60ff85cd0a52399a2e6c26d1cea14a60ba88810e12221215dcf2f1e7639042e6867d04da009415d415d802a006c0ff8b67169e1be449988b30d2e03bc4c9831111f607944d488db20e2057468143119e3209b478a4249803606c4007811703fe36cc69a8d7d04da2cea0d5ca050d2a27a20a0c00121c606ac0a08135037f23cc38488f4828305041e7838b070e16ec2d8800f003616f408b884b0d4606fc44b885f135e223419b8249138a19247a481751d45092644d885f002a006c0ab8889024e39440ba8f12837f0e1c425801b0716003c08b8141079e0c741ba80150d1e0cdc3988529062206fc4408b4f10d6155437d82bd108621243d887a90d3221d4838815d10f2340c4ea8860837f16ec2d8864301de16c42de86a3001e00647a48f39037e09ac12445298b6216f4351801b001e045c2dd8015003224cc47c886903ca230468189c502ba1924058892319fe025c29489268e63006c00781170b7616c40ff80190e62079447188c111f2271432480b11246025c75d473183fe16c42de86a30b762d3c39848e38b6216f435181ff01de3cbc79681bf09491a3e1c388e711e6238c34788629097212c0a048ad818e0a82425c3cf063a0e2c1c38375123e0cdc475892d10f6060445689a9128603bc2aa82bd1095247e1c588ef111a07cc43148fb969e07cc4d748eb91d607cc38d88b291d71c6c4404891801e0054042468f83ca03bc2aa869511761a3c4e288ea8e63190c80743119122241459d88fb0aaa0af434a884a849302c475741bf83ca07cc0c089c50d2a236a0d5c5b7200506267a38f331d921a048e1414187160e1c2d885bd03fe05040c4888d11ce23cc47186a30d2a09220c4c38b079e2f44035838b070e0dd41dd85b1001e006c2de81ff063a091c1a1833722e21a8c0df893311f221a448d891f09fa062c493824916da06ac3b0875b031204ac38d86d9125624b427f8fce84933ed41888f9a837f16c42de86a303fe06fc1248fb51e4a3e6c077826b0e622202124c20103fe2d3c0778f191e2e3c54790826b0d023ab48e180cb1d8d06fe59d8f250db23c820a0c38b070e0804007801b03fe050447c88e31122092409a9171173221920a0c38b070e0dd4100800f003607fc0df8249026a45c45e88b6d02812f464598709116d0506602814117a130164408b9912652db62dd85b103fe2db25e8c5550df62d3c5cc8b9b8e1224d25ccc5bb0b6203bc3218f22837f0e2c1c38375111a239c4798555037e1d9c4278695197506fe47985550b7616c40ff81bf16db190c5844135840207fc09a49af8d2a22ca497c92f0d2a26ba0c0c92d0d2a26a20bcc3b1071a438a0bbc1771c6105be0b7817902d605d4787417982de38ec0b18e4a82df05e40c0816f1c611c363868b6c971f22cc31588908e3f1a4416b470d8e1a1c7c4d9439f8aee04a41cf4b7785161c1a5bac1b10de20e648714b6f926618ac4974b6d8e4626ba5b3c8f90d2a24125a7c8690d2a220259dc8f910ca03bc4484b358ae215f42bd8c7a90fb21f4315888096132bd47cc826b1f612bd6138826f1f2928164998697132527a63498926860f0af418349d988c22d3a3e5c9d10f95275e1d890fe93ab04bc19086b10746433a014c4e5005104ee00880090275274e376854d0f7927162c086f2937b0edc41e485390a62f7c3898c068277160409d80c303bd214e42989bd106720cc1e749bd90b63004429838b0f5a2d545f384b50175214e6028709180d1de61c5855d0b9e214c85a4235a17e1de411a485b8e22301a429cd03104a0bba111d20d0446081a08ac257222e0a84870811504f5211e2ad8598873f07ac1cf882993a6075a3cdc3930dfd111e2a780f5088d1db6094879a84471fec3b6412d804a0144096822285f30be417a901885ef3dcc17b8f60904b022401e82fe8f3b42fc3c1c35503951da62ad8581073242d42e7921b107a078404482fe8e97018c1f946f5a0124594224404d809a457a379c55908e2166a36ac5710ed2163a365c61d011a10622e5c3f50b6610621f3c03b07cd08f619b823c88db19e42e5803304da11b2361c69704151ace35986c3173219345cd46c38caa194464846b398f22e3c3278c768d432c245028bbc896311ec27f84b08d1f0e1404b917e895f09ac25740a9814602a2329c0a5108d188e3118f511ca6059478d46239e1a38d40b18e448c3f187c4ec832b13a9187e196832f15e917864e289d903ce26f208ac5e102290c263888725182d06a60d483090345184e3fd87e28c0b1ffc283428d81660a3214acef92032) (ReplayFast.packedGroup 6 0x385c7f285e908060ffc7eb8fcd06a60fc43a98601087a11ca029c0330512168404380530eed0826012820886ff032c75b436f8dd63f5a1b5c6eb1f790d4e046843122790c461cc8cee860b077c0ee85230f050bf61f483eb086e10bc24e853e81bb0f4412080dc858f06d47e3877484c7098c583871d1659098e3848713160908b62f0822d1462098c546422d83ca07ac52041158766095c150822d0de20e5c08a8fc7036a2d2a08ac3970de20ecc12b8775058e0452014c3a300510be607a845085ef17f432c42e9855e17aa16ccb750ed10b260f8881a8577155c258428d80c62b92138c85314b509be21a86ca84d30d741b74007800e35b205dc38d017509262ba8512840b06bc16c42038746333a100c3270c6500ae01582c883ff0e8c31b41bf8e421c4459541998a062f9a0c6c6f1196903b62dd85b1040607fc13d80ed19d105e60bc870d0e3225720bcc70d12b1006614687571dba0a2c76a4015837e08040c68019002a06640bc870f11bd006638789aa802b08142ad86f10b76006400a857f0de6166420c8752840b156c1ad8ce7221500562de85b70d7232b40c681cf0de2005400c870f12c2262c4d0838d097a438c0648917075a194405c89490d623c22100c18d0b7616dc2d880150b7a00644ac85fb097a05e42ad82910cba244406488d7130a166c05c89b30afe19544cc86b904dd0736312914e837f1c8438889b282f306cc378817883331c3c4b0418d8e261c8c4d9418986f2154c0de41818b0207820accb091d6a2bd4758826d1d65055e15683c4805304bc01441418246130209ac4f1073d012627c8d06803715a40e6400f8282012400783af075a0ec41cd83550b6e005400d85bd0d7606244838917026a056439f815682b308040c0833d11e904d646f81af04aa080410281ff11ea0cf43f9813505d201ac0ac888512da03ac093832709fa3d8c7ae8f751a86061c17e82690eb60d4a0c4c5bd001e0eb42db86bb028201241d783b10736080400a801b079e0cf419f8157031222ec2be88e510c61abc0938f6705120a2c22741899176218c35781271ee506060c0818905ee3da20c4c30105f2404a0c0d02b05f23dca0acc015003606340ab41418092003c1d6910111d104de0f2818a8093012409b88f48093003c1d68049026e2522024c049026f1c2409b4049828206bc09b86ed0092003c1d7839b126a241c48b837f057a095419087c306a6213c3d4813507820b5c442897d01de1eb445b4141826e1bdc024800f075e0eb41d8839b117a230446f88c5117e050446288df0b6e16c42de86bb0d461abc82b4141857a09541c1813510c20c7c0a086af02b105061c187a510860b5c1e080ef119a1eb444441378092003c1d783ad07620e6c00a801b028222f446d88c111be231445f8255057a0dec45d813502ae218418f81370d5e05643d282d701d603bc8f7888882b31bbc42887b10e820c1428c8b76826f0ec41d688c5063e237c37782bd073616dc2de86bb0d5e36dc7db8f730e82058c09b4141828226dc0ac813511e9056600783af122e241c12a893506f601240ac82af136505661d68949110a0c7c093801b002a0ec40ab82bd035e0e6c6a087410f4a3d3c16b81e501d647bc45b41418092003c1d7814111ee244c0ac813511c905661d683af1216242415e839b10ce049c18f81590f662aba0acc3ad075e242c18f82bd06f61e9c16b80eb01de47bc44a41418dde06bc00783af075a0ec41cd8159030206240a0819900360eb400a83b102ae16f42db86bb073606fc43486af024e3d620dfc6ef035e0af46618ccf10c906260c48946828304d40c0800f075e0eb41d8839b0282066648d8249033104d604181348283003c1d683af07620e6c47386ef035e0af412481408313241464289328303003c1cd857d02b21dac0ec83af0b7616dc1008663051905660ac86ef035e003c1d783ad07620e6c0c081bf031209262de85b70d7616ec2d880150032086435390710cc60324124893d1282195405c826f8d5a3c22124c6ef035e0af466188fd035624020dfc5b10b7a24cc48d82190d4e41c4492892b0357195405c8b3e830316c42de81ab126624b40f681e910d2060444b41ab8dde06bc00783ad0736066415e8141998605020ccc711128506264828c85128d05662be800f075a0e6c42a815912361abc38386551249056600783ad073616ec2d88159031206644a3886b059e079444d87ad0c8906663d988550afa1abc38386370caa21ca0c4c00f075a06243d9870f13aa42245f3850311d906262d885bd128e0864353850502bb1c3c5f3415982b21c440ae418183921a9c905415da11223ba0acc7b302b2332c388887a82b3250c0f6886a82831c4448140498092003c348821906aa050437f85610e2224d434b899482831a444968697194a263a024c691001e0ebc1d683b107362d9c0d58049094a05644db893311b6251c48986ef057a06bc66187b30e2227540c081411339056634a8b9a8283157c1b2836308f612c42bf8158809316f41d685b70d7624bc0a0862b0091050638789b68093001434a89350d5e246a007c531001e080c00a8205003205041c68b7506e6000402486250e0202c20a0c5b10b7a05040ae83cf04e209241c3838b05761a8c0cc83bb0b6e16c40ff826f037e032c1b5820110fa06245b780ef171e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac079817509a6104449042f385e61322288c4250c26124a236c90f08da259a280c60b081d11b605c846c89bb06b43de44478d2e111a264c6bd0d6a007225dc2f5100a1302258c9d7116912be3fb8492894b238410a88b886ff1534272837e8947160424ec55b0b35126e40187f6893326244c6870b130d11b61ea857b22460762228c3d70d5a1322227c70f130d10fe2bb81af07ae0f5427389d3087d11361eb86b50991112e0d783d707aa14843b981d6888b0d4c2294441835e0f5c1ea857709e21ef421fc80506dd10f62a08598886b15ec2be898c884715542a888a287d7227c2a780f109290f164a791fb113d0f061e982190d220c1c07582d511610e7e349854d09250e0e387899a86ff0f4c1eb83d50dda1a4c859881086df0f5c09484c086d71a4410c435388b61672192c38722d90c1e24c8511093504b6180812c85ff30a43928c290e361c4461842fd883a1d3c18342f587aa0f5c3de42cd8a22143c35684be858f0c94193832113f10ade2ad8702856b084c8ab809284d703e410942438b0205460a881e0848310e42ef423996aa47ec168914e822b045411c89bf01ea282a11cc0ef01e6299208aca5313f603c45db400f801e045211bc00f058d08d600788248277003c09d4221801e08d210ac00f0ef1084e00786528153003c0544211801e0bfa104c00f0e4d0546007815082f3003c90c4131801e4462088c00f022104860078fc681db003c09040df801e16fa02bc057235103760e281c706aa148c0f040d58a0a2f9a017c02f01a9032e2c09204802b1ac400e400f802a05e4007838901d902f62ab8508813b0e4c353407187220642023c6af0039008e23d84ff09bd0086109872c803b011c7ef8237008e3f7c00e8fc90046101472f83fd1f9a47d47f2805f08023f5c2e3819f01a23edc75b866f143e3e74166802104d61dec7d3879f0c0e13741788ede8057464c1274023808e3f7c11b80dd003a3f240238fdf013a00140118f9d08da3eda011c0dd003a3f240238fdf0b8e02f40158e5f00463f9c03891090c1a20ac8c48211090a009c17180de813b008c7f380dd017a011c7ef801d1f9200ac72f80270b8e02740658fe51d6e1b9c7de8fb7106a20b47ce8051009e3e9c8838f588047011c01140cb808e3f7c0988f9d019608da098c01d1f92011c7ef85c7017a0374306882b231200ac72f802700e244241088485225e082c16580dfa42e0bc470b8ede81bb011c7ef85ef0441032e171817e817b011c7ef86811f6d021e0b0850880e33edc413873d003a3f240158e5f004e011c7ef90d91c2e0822015c2211f6e011c7ef85ef003a3f240158edf01c23f9403880cf0cde3adc2208fcc805700747e480471fbe171c02a8821005501c60238fdf003a3f2406880cb1f9a3edc21f8ede80a716e43224047808e477c72f4047a3263e9c0238fbd1f6e00847ce85db0975011e02391c51eb1011e8c98fa7003a3f240138ab71f6e112c76f401d803a011c7ef91a300a63e749018fd71f7a47a43718fe680a7011c0988fde808f00748f48fe700a63e7405e84ab008d014e0438220808f1b7c7eb401d803a3eda011c6d91fbd007600e82151f3a179c0388edf01be3f7c79391532262008c8768fd708f603741b540238bce400c3038fa722a617a402c804700a61d2c04284b909ae09047ac91811f79007610a8f9d00e23b7c06f8fdf1e4e35946b38e5f004608e400e840b081a02f48988fcd1fae128c21787530e9500767d38e5f1fbe0bc400e85ff1fc900762f7801c847301c432b8ede846f1b9c7de421580e23b7c01086571f4d01c60388f9d00420882038c0b31e4e01c40118e5f042a08da038c0711cbe090c10ac2390429090e0388e5f016608de7d3828901be3f7c80185ff1fca0a9433782371f7a090c6b9836e84873ef47d380df1fbe3c9c7ac831702ce0bd437089f11fce46340d2423784822bc2038c5e7008e037c7ef8f271aca359c11b817b02ca05f47de8f591fae441c7d390090f1646240388fcd05fa13442d242378dea08868c98fa681bf3c9c55b8edf1f6e477c72f802323ba3e9c0108f9d008e44a405e8067090a3d640b280df0896108c7de873d04861d448f38b488263021c8ee8fa681ab037c06a408780423eda029c5010e9500860108e5f23be3f7c0438fcd0d06014c76f80e11fca0a2c06584af1d6d014e0108e5f00a63f248ef8fdf010e3f343418289201212bc3c38eb70f3e46dc15b826d0009021e0108e5f00a63f248ef8fdf0b9247d42268fe5000a0a2c337826d0c32021c76f90090f0a1e1c417879f0c621c7415a40878042033c72f40538042397c0298edf010e033c7e6408780a63b7c0108e5f010e08dc1bf40878042397c02f83fd010d014e0108e5f00be014c7e6843f010f44a47ef40538042397c02980d11d6d014e02a80211cbe16843bb86610e8a00ae8fa8fe4804300940438fc902623f7c2fc802b08063f5c41b8ab71eb23b7c01080531d6d00ae0988fdf010e3f242e9802500a200ac75b8021156e3b7a098c0871f92174c02885ef080a11b40988821000a0a1c35f8fe4810f01448e98fdf010e1d1480482099fca038476f4087804a1e14897918b044a3adc8db800480430a240438225000a04c40108fde8263014420281310cc20822043c28900a235946b387770efe19848c487450442) (q (ReplayFast.packedGroup 6 0x10d40d683b6886b222c1e2c1af076d0dfe065815d07a60f5c89c838b01d609dc24a87f710060aac25f81af0d6a231a1a7c1bd1302118c4cd41c9837a156c1bf834f0ab2116c2ce84e106fe15740e483b686ff15644c6845d12fd0dbe37686ab08a107260d688a308ba1112065c15d037a144c1eb83d5129a255427181c910da258c377857506de23242c0873712721ad425f880506fe116c065859b113e150426e437f8a2625442898963037a25540e4886d06de232439b893902ba253427183d70aea1ad425f873310ae292c404873507aa115432a80b3137a24321b7c513035e06f44aa89630aea057421a837f0a96153c1b741c98a2606f44aa81c9113e06b40ae854f01e20f4c4a684e307ae12543fb896305570f5c1ea86ef0aea1f020e4c15d037a144c4aa894d09c60f4c1eb81b903920aac40287f9092a152c2a6836f878a257a155c1bd0a2625544b1857502ba253427183d706de130446481230256160421e41c98aba057428980eb01e6134c48e415d8a2607240ae8962839305740e4844b11720f4c155859d0a0a221c22089b90432275c3ff84ad0952238449b81e501de3c72220c557055616742828887037a268c3768555088214a2155c96f037a268c2ab84a5110e141427684ab1372430415586bd12962384358812f0b4a3e1a255c4a5110e116c0d686ed0aaa12ac12888e0895706f44d1896f09da0f4c1eb83d50aee11443e087d70d9a103a252c4a50fae1f643f487e108b606f44d183d307aa11c4148897f131a154c21285730cce114a252c96f037a268c277845b0a020a42228c3d70a31112e0ae899683930574225899703920e2c2ae81b907aa11442cc859d094a221c4b7856b08b613bc1b7898d10121cd422a80b91e0a2462228c3690392157489c81b9037a0f4c25684b5095612944438937137204a434a85a51ef5112e0ae8411837a268a0aec38308961324258841108a20574387899082bb1c240e481bd02ba237444185310d5a0eac1b787330572215c4c489150caa1c1a0aec4b502b913262588411089611440de83d711522284455888b09da1ab425f880d0e121ee445a838d0ffe22644ea889d1942223a258c4110896085438484b088a306f42ba857d11560854469443d8a7624e2208c513082210f2225c513087b1c3c4ad44118e1210f420883830d5a15d40de83d70896430435e801d04ce13b425f880d0f721c3c4c888d9128a1ffc4ea89308897112c27684f110dd112e356857507ae12fc40687730e1e236443f83ab084510f638789b0884707941034411870606e40d68d03024610444eb89c508450e0e0de8382886b06f4289894d12aa13b41db44118dde0f5c1ea8575100e11421dbc6ef07ae0f542ba86ad1cc50e7e377857509750d3e384899e837b10f41db81bd09ae340a0dec39f087a140c0de834f099203c421a434f837a0edc1cf84110aa610f428184ff10ee234407781e51252265c377857d0756112c0938831127d06f61db839f0822154c0d6843d0a0613fc1eb83d5069e21dc46881e5132e1bbc2be83ab0f82112c3ae812719f606f449f892906ea107a1a7c39f0822154c21e850309c20f4c1eb84950fee20043b384c9086a0d3c46e870911c110d621a8882899310442bf855b099214f221ac709110d0d3e1cf84110aa606b41eb834e88230e7c0d6843d0a0613fc270857f07a60f5c1ea86f312ea21c42a780f1092a1fdc4b9897f0dde15821a7c3d503ca20641a78434873f15fc208839f0b6116864588463114d0e7e1cf845b085315fc9024411873e116c2bf9205073e228422e88a6873f0edc21e84ff09c20f4c1ea85a1085222a4450853d0a960e7c3fe87dd0fca14042088427052201ac8d5446d8a96109c309849488530e541db8747012a0e2c10a855d087a13fc270857f1e0a166c148910f073610a43f187db0a02099c236450187a61402214c3d307aa109c214854b0c5a23fa2d0c3b7087a13842bf83d30b421ff43ee85b70aba16ec4b2840f0c160a442cd45bb8f5a0eda2dbc57f0b6116862bf85a10b631bcc45145a1876e10f427f85a10f5a25d22d0c3b70aba44e4075843d09c20f4c1eb8495060e153434882190f5a25ea1cfc39f116914f62a583b7087a13841e983d707aa0b3c10c86250d2214421cfc3d307ae0e7a264c45b0b350ede28983b712be1c244b143b7876e116c1f5c57f09390ede2898951087a144c2bf853d11920fac26481551272258c1db86af03c2136400e44c98a2613221f5c5130a7a232421e850310da13fc4a984e102aa24e41f584c98af2258a1f5c51307a60f5c1ea83b7107a02cc22a87eb0fda13243fc83ea8993144c2ae82d912be153426443b787aa0e6c1db8963121a1abc3f7453d8a2610f4270894d12b615ec1ea853d0fae1fa4229864d12c512661c6863901d910f62bf83130afe10f424c8719108e26e224ccbe70a26256a21ec57f0a2610f4423870912bd10f65f3857f087a15fc4238498888b06b4453443d887a11140d6870b0b32156c45a44458c9a15e437783d505ea1fac2224423884622d42a9897a8ac315e43e044bb87ae12ea2afc4711e5514f61e9860b08c6103a011c57f004514c64cf84ef12d514ae1f883f30b5600241f4446d88da232a21ac4350f8114a68e388e08a330bd48ed45138e261c8c4da44c987a60f5c3ed87fb092a) (ReplayFast.packedGroup 6 0xec42c18cbf074207841e683cf0a86048c1ba8387063a0a0c2a3876105fa0af4077875b0f520b5c36481848a9b14f4110871104ca336c2a6456382aa099229ec4a504421c4429e83a70ac2049c38d84fb0daa117c64045618e36302229ec3ad1062443c25285430a7a151a2a6c71b16bd151e38d8bd88a871c6c543453d883a1d7485d842d0a7903d62c1823501ea2bf21ebc65507ad14f638d8c808a770b0c06945338c5218b44f645318c5218b454c45299f5a3e841458fd28a33284c1ed8a208a270cb4235450193b2193432889f489eb2a6c3268a9e89e72b5c2168c7e878311ec1e044998aca1262081c37d020505fe01f817e864b0eb419242f389720bca0dbc257036d114619e864a87ab029c06d425b84b2096c20c42218e4a114210ac17903c1043e2c18221021e029404f81c902f2077a087c5830442043c10a817903920f52273c1210501043e1c8810f038913763888a08862309bc18844c98c9e306a1ead0bf06c20f543ce401b843a010c01f801a89830b7484d423ba26208ec13e44b78e2212da25fc7210e221c6c64c44bb8e221c6c59644b78e4228b2258c72115ad12ae8b9827a89531c6c63744a58e361c4451744958e222e8a249c5470a8a1c44637447f8d2e2b2a236c5d5168d118e0b88e3284c316ac1304453881a100473e44518e221c84617444f89f62862226c7111915112e63080f114310f061cb852508fe1bfc1e0910a888b34543544441836a2772096c5f30ba604b2188c285062110fe310843d81221062163c43f058e10f221fc2c7065e0cac4fb443d93fe0cb45d344358a4a278a160c2c10635108e8b980928823172c29f43d78c9e31621eac52701250f4e8c980e121e10f1600b84811d490dfe0a4837e878318f435343bf89f628721dbc4f309f628821c1c54307050e7e162818c87071514630437f827e488a132c7110e362b62071c7111385014e0718265062216bc029411d8026002408e42a98e421c44648417f855205fc1884371a41613d48a740df8c7a18ec06f436f90820a8a1b5cc250d5e2f721afcc910d5e2ffa1a7c2bd06421e4a182cafb0d5e2c8210fc505043d0bd663286af17e1032e06585a885d7032c39742cd9726312a15ac5550839090e2ae85cf216a00f41da8243011220f20a0c57b0ca202e421690c313b104ce3da914481970504065813313590aae0f3842c820703bc19690de81f3175c2ea831081bb037490a810301f2072206ec1452422485406e835f06aa030c85a8a8b042505063888140822711ec2b1869f14de044c25b85888267032c0994141819605044d642358b060dc41d890f923de08d40f042218902053c07f9126828f04f40a38212842b0c140e4c0c3017e488a0dec15d076a158c0ee90bf029a14bc10982b502210576061920e82831c844da411182223faa099c70f134d03d61c583b10441032e0a0813301ea06f4065815d117215743a391390716025407581c9032225fa0e4c3d307ae0f54236414181ea05740a084e312dd04ce099814181ea1042099c0f5026615dc0a081c9042a04a44434215819603d409981410aee0724097894b075a048c0ae854f035a0ce413b90c106ae26e41b78314839305742a781ad01960f4c1eb84c10976201437687f913720dac249414189ca0572099c15d0282232c27281328283057407a84e311c204ce07a81bd019605741ea82ef1a0602cc0918133131903d6065815d07a60f5c37783830aea05040d6854f05561fdc0e4821509c60e7c22884950926048c35a80eb01ea1a4468188c705d6230a10ac5750dde0bd440280cb02ba232c6818123073e1134273893b0e6e21ba0e4c3830aea1bbc0ae81410a9e06b417a876b05561d7406581cf0756108c0e4826710de14cc5a0893b232a24820e4c141070605742a781ad09c60eda0a0c38302ba07240a082151142138c1e289c5111508560a087ad019505060e483830aea06f4065815d059a0d3c0a089651146138c2ae821506fe233c21f8870828307241c18575019605741e983d7077e06bc1e087df0fc6200c3fd81410aba085489c88cb01d6138c24a4141819605741eb88a11116138c0a08d02878306f406583d307aa1094213862f012a1d1c4498cdb11150efe0e48383037a032c1e983d505561f7c21284270c4a18bc04a874711260e248cd90aa869f032c1e983d512f622d43a38215012a237421381af05561f7a166c3830aea1bbc0de80cb02ba12141e983d707aa156c16786250bbe0b3427084e3077e25946ac880e859b032c10c8691059e18942ba815d07a60f5c1ea84930fee1ff440182ab0fca13040d784250246340c46741c9889e05742a583830aea06f406583d503921fdc3f484530c9a22c43d6897883930e0c166815d0a9a15d40de80cb07aa0724404873508a619341e089b0859b05742a6854b09c2138c2ce896b1142469c4b241c9859a0e0a0dec15d039215342a7854b019606f445a897b015a1d1a0dec1c902ba153c0de85a1114106f606582190d22116c0e485410b3a13841a7815d0a9606f41e9913901d60c1c3fb880323f60b344bb434f839205742a6854f0a9626e44bf91fb1171072622d81bd0b3a13840e4896912de0d3c2cd8581078a232a1a7c55b0e1225aa0e4c1c9131a118c4da41c988b607242cd85810ad61674270815d090a06f41a7850906fe))) (q (q (ReplayFast.packedGroup 6 0x151c63d45198c9e2e4228bc70f173e0ba463d44578c2e115a280c6171025115e22b8b7a89cb049c1938048890f1e9c081445785d230621dfc45715450be617c8739077d076e05c865103b61e5c8be4135865e04d2230cb7105d22fda22bcb6305d22f0a223d1c10635006e1cc85690f8a006a222c4c32282076a139c4452429092632a8248839b095415687ab0f220734139415782ae10b2212c0a102420dfc03c81a6877f0df464e43b780f2488a126c3170bee09321b8c56921a645341b842398a2e075a11ac47709ca111a0f1cc0b0c8d054e20a86550a961bbc35684770f7e1c1a097c3b70ac604bc2bf815303c60a4424e858c83c71c3c0a9c12f076e158c0a98a2d13ae078c66d89d708ea191c29989ef13ea197c1df82af20a1054e0a983951386286451689cf143a154c20a84610af608d451782390fd6302c2bd89f50172140211cc3850c521bb42a981ad0fc221143de842512e2121c8388a20846b28742bd8461082a12f416789f50c4a41c41df80b90a32115c8bb8f8282a728b450c8235097a273c4f7856f13e904be1db812f02a6336c11c84bd21fe0eb43878a23139a286c4f985a1835628020a9c12f076e054c1cec9d70471054e09783b70ac6054c1ce82388b1b1c24515439d897a0b3c10c82d10bba19142dc86b90cbe1c3c51189cd13d6286c4f986ad0caa02e47628f0905860224064415382a608e6384839c82a708e41f8412f876e054c66d8a2d046a273c5128a2d097a43fc4fa865f075a0efc0ad8a030d7a04bc3588f9082a70edc0a984e793ae28b411ac719145d054e1db81531431078e38c8a1682a7054c38c8a2c82a728b44e78a2513de28bc50e8577097a118411a89f4829f20f40f190f506c2054c0a784e68b1315cc903442b8a9610aa2c3c723141115be2b68a1c842b160c10a45638ac6289a2b6c4610af608d2235c12104fd084e13c824a839711ac1f840ff8722134c07f82130395158e3878a288a8f154c31680970506408c21545458a8a19cc65945459f661a047ed43b7876e28b429ec713140d147e83c908d08063a32254c3f505e23372235c74b07910e7e12b83b3073d119e738903108064112225c40321050f262ff919305490efe328864f14390ede391870f14110e763878a2a870718147aa437582520a9a194c31f054f158c20e429983aa1c441ba41d58e4a07520abc7c706ee0e740ab4207865211aa0eac22103aa32fc22580f50a8e081c2a282a9078e0f5c2b682830ebe207c1db858e84471c4429e420799b6075614c83bf0706088424980f5097e0aa490586910ad2151c2b7854503aa119c56b9139025212f40758ba3074e088c4148c8b06d20cb429e41d581ea12fc154914f2416177432285470ade15142c7881d217611bc10381d507360e9c05982a706490e0e14c83bf044203d425f82a9229e482c2ee86450c3616e416885690a8e151428f858d01ea161435c9139003a423c1c143bf897e2d5414cc0f5097e151c2b783c905520a64233858d0e222b5c6178a85071a0efa14cc5450b0e0a642c7881f0ebe12a414183c68b0f151428fc46f03da04a41d586d4879311bc07a84bf0a8e147c11080f5097e119c2c682a9072e151c3888a85077f04a41e484f3077e00a43ff8c8a87930eb441883c90a7a0c74219856381de27422a3c4eb0551147e2b782a908de15140f681290b1e1b5440e83a707560e8c85d81d5016613cc007832483bb04ac35a8748837b1c442a3414d876a42fc0ee852302ba06f40a682131046034c01b81c6896318b4616445f864e0dec15e80f31935113e3908725140d11062208cb684a7094c28f43c78e22113a12fca970c5e2b520bfc0c1018a488a089c3db1f0503d607a8220820343e41d783c702260d240bf83af078e0404114807b018a0a9415085f504be1962080c38b142a040410940f5897e12f407a43bf83da151427983a3077d0a660f981ed147503d607a84b6846b0abc12a83a7082a194414c40f58442117c07a8235097d03d607a849383da11be38884b088bf03d425b844b83e60f5e38884a887071c147e940f581ea0c96390849481eb117c19283830ffe1504110838d22161bfc2ee85450b0e152423784b70896191407a91390c3603ac2568fd307ae2b0c2b18bc087071c441c1446f8a8a15245aa844a88bf124c192444f8e422d72225c72114e10dd63908c6c864b1c441928a1906ea08844eb8ac30ae20e9c227844b14e6443c1d691ef079e2fd4075831d024e20a2225c71106ea0c94227822113ae2b0c2b883a71432117c225846f10622fd42b5c127064e20a2237ca19178210743ae90bb085a316a22fc38d0ffe2f040778d0117ea328458943bf8ae20efc2338bd7180e03bc68043bf8ae21b54237812717590c961108375071a1c44192859f09610ede22f846705a50c9625b83750de21c441108571074e0efc25481b1229e482c11c91ef21f203ac045856b0ffe0c941db84f3194e049c00e86d1105115ae8f780eb0a7a13ec2b1c5711a0213cc2a6c3ad221d12a63908a84877f0e9c2b884b7077e1ffc41883b709e6049c36a84670952322a279c721180d0efe2b881cf096e14f420e875d217610b427983bf08dd13ce23384f28a7b1c845eb44a9864e03c4414437586ea1c442544375894a088429e85630e220dd42a6454380fe092a1bac2650ac2) (ReplayFast.packedGroup 6 0x8e410482d30a3e0ffc83e42d3881633aa160c54b0a350afe15f8b1b0d2a2bda15fc6930d2e2be214ccf891e0607447ed42978e122aa213bc6d92139092638c8c0883eb1c740fa42218442088e3878713185908866188723193107f63898ad683eb1c643848c2e83e718ac3148b3683d31c3c55941d5857a0c8450640b588c202d20dfc6f1088102d65be864d16f100b61a483ce802b0054110802d044608840df9089097e0a5c25b838d0f5a159465083d70dfe02d41be843301de1a4415e831f166506f61d881f4805b184401640b589e61c5442d40158b0a00540fe84bd097d005639081d507ae005425b80b5044612fc110838d037a217442d41db8746076a0dec1f30a920a6200ac7210442005413b838d097d00560ea84b907ae1af442d8249037a11bc0f480148493216c0ea83d7049211bc0f483de8493125442d822103aa0f5c0d6908919b60b4c1e3824916550a66275829885531ab43588be0853304ac194428fa1da0fcc0f7c06301a507560ea87ad051e0a5a0eac1ef23f60754147c1ef04eb2d5413a41db855e076a0f7c58505fe1eb40f783cf094a0d0c25d41d5861207542274275a3f60dc2089c4150b121f7c08942658c7e271a02dc05b01b1075e1d281d7153906a62308406831b095c1d9800f031a03040628131035109760a281a280bb0174069417382de05ca103c1f1040d08d62a787f4845f15d4881420989c20a3a0fec221102d026e053809a836b06d41cf40b5859602d2016c2cb0059075620d81d483df058414c41ed836a0f120ecc0cf00b9075e1d284f4838b18bc258413d827a08d205bc2bd06420be2054c2ad1479024e04980b7018a02a48589222814708bc160409384ba030420b80a30125060e3568b0082cf059c23141258e9a0494334866f212d049684f86792131038e57f86af1655026e12b838f013502d60de80e3016903d610481c481c7124c2528493024a03d40f4883301c5049607a81ef09b902d601681bd044202d425287ff01ea20c43888a210052280a07ac711139d02d61108387083e00b40de822101ea04a427584b902b6049435e80b5097216142858cde824b06f401684b902b6088407a812909d616141c140f5906209943ff84b90b0a141c0ad84eb1eaa04ac3908aac805b0aa4110802d08361cfc07a402d805a1cfc11040b781b2035c03c80a8805b121c01681ed096d00b6110802d090d02d63888560805b0c9407a87ad096e00b427d84b6805b00b43ff84be805b0e9c2b881af070e12fc1eb856503063d3437f854904aa0e04312869103fa03c42e8802d0eba1d843af90bb0ff6207c21681d903ae451418384970b1e02d405b812507ba147423c84690e820afc4c182ea83fb07f4174844c83fb31c438a8c74805b0e0412a83a7035e03c42e8875d0ec61d8485d87910ff607640eb9145060e125c05a80b7024a147423c874107c20afc0fe87d505d60f640168274876f01f41db43a5874a19543288ad6874b0e945634487837a11ba1d2c64f15890bee06b8b0f01b503de07b82fa837b0e9424389d70379121e1d28725090d032e3c680ca890f1c445d944618caa13221b5c6ad06d5114e6718804880f194460e43a5874a08841c9859e874b161427482fe8307060c1e34297853212da084cc810ca2326201ec3a502120e940a2807d034500de01e803701a505461da8150847308e4147c28f08a6147a147c3fb080e102474041739e3e3c2c0b98e32847332ac7454045808a0fa20eec00b1699014e2d583f0809301240c1805283a70774099cfe31495014e029881722021f4a029c13317721184024881716aa0a5c0298cdb03a5080e00e8f1f0da63c820e9c78f0e1e300456881e50405014e14b846100a6012440b8b55173e2a046348c031072154c66d82bd15020df40b0828f15a61074093875d217608e40e944618092205c1d683970799115e12d853e877f11dc40384c2852f01240c18817052e04bc84487d0852f0a5c097881721122c9a1d2d21501f6072214bc183009107762ba81dc84a70eac356876c84930dec12a824880830b0c02040b187920fd2020c0b10262010211ac2c501fa3b0a0ffc1e7046901260248b2303fe012430b9101184d07fe0248b230c2e0124613908900922c8c0248bcf144e2d5c1bd8c950dde185c613838d1942300435783a5097a2e7412a8cd5057a06bc8d281fe80930a5c0249089102d012640b838d0b3e0122029c31f0ac50126024881700a61eb4387828e80a7205c25e881713ae27244dd870f173e31ec2b68c688093205c4eb89bb1392014c0248253168a205a129c253052f1c3c59342538092422422b40539392014c099c4bd102d014e029813316c20a5c593413380a6012422b8343077e197c23083211f523ee41578519173d014e02490c108ad01264dd89c90e1e140428b80530a8e28a46018127064e04cc3d68a81070201243ff8c86826731a415c853280a7151c28085170e1e28a46018bd300a61eb454080ef166a04068a281331a021dac364848680a731a4316800118d22f4c1bd8a291806049c66383df191a014c54082830aa615ba029cc6917a6300c15e8a29063e0ebc1c686f123de486c08080eb00a645d464383731a7213e42a5869704a515be3b082fd06521ea436481028ac70cb45d445338a662a022a3c5010e1e0f3c19b8b268a67)) (q (ReplayFast.packedGroup 6 0x318c05d8c6d05b2305404382f310622fca043c275157e08f405d82d9182a0354097838303ca29c41b4808717cd08f66368ddf047a0bbc1c1423d98da377c16c80bb070613fc2ad830681770b6460a80d5025e0e0c19181231a062afc094812718c62fcc1d687e718d6156c10c8f4d0bba0c9427f80bb0d4e302c344868d063608f418a432587060b6460a8323024603540978d03157e04a463187e705de31aa191c13d18da0354097838304ea2afc1d587e718d60c8c53880ef06fa0794574876b0ebe206462e907118c60cb4181432385b230541c182d504322f9c5aa84ad017509d616c8c1513ae21320ccc49b0e91035619180d504ea04f206ac2cb064a0e0c60a8199182a03545f990c11099035663180d5157e32fc53880b706d6317206ac38313aa1edc40584c301aa31721b5c25107050c961c1832514e215740328b5118c50c961dd81b9001e0e0c281857f0e3a211c6354323982a0b663898c6c84eb0e0c63683bb04ea1c24635855b00522f9a13ac38305220cfc2828f2b21da4332061c0f10269019603280c283ff00540e6c42d0e120c92061c0c3039a04f403881fe839b12e41dd82cb039a003c4e041cd839a47ec13a812e80e34804038812e80cb01940ff82d923de03ac09a81fc85b30eec1104295827a03cc53b40658186073403283b505b207fa032c1cd00ca09c40ff832302c213c414a871319150a5635884b90d7a0eec1b48347096a41aa0e6c71d0e263262061c0150865019603280150e3a10b2032c713077601941da8a8505b20882032c4750e2612e4138871d150a2e8c64c86bd0aba0e5487c8b5d012a0ddc15681cd08be04f407f80c321ea01945d186b10cbe0a5218fc01508590bbe2ad8c52855315fc281884684e7156c3cd425d8e1e005438c831e84930dac1548c24807b140c01e41398f320414084403d82aa11d409d9215028a00f413980bf0f12120491183b704ba069c0218345156e150a084c723191d041638783b1020a42dc4eb81090e322f62084c70f06e6275c124839b06f606fc12a82af08ea197c38782ef0166275c65f83a1057a1c645438109035a36bc09c439b99b6275c1cd437396b204164eb8104805b401c01643118e3231ba0dfc1bf13ae11d438c8372837f1c8c23a8444821f043c2ae85810de247ec65b81bf21f20c440f644458e1e2dfa221c50300790f2e526870f149d0e6e387871916bd0dce3878ba482f705ec598862f171505ee3158629165d05de311817b02ee390a0bdc17b1e1a3c2a1b3c531152a18ac560425f84be2afa1afcfb31dee07447b843299d1e05ac7bf42ed8e120ca2010c38f06e617b401080a7045f0d5c1b3411387e2475c69040a387661adc051402989c20e4c37f86912216189418380291836307c60a8c2308ee044c606418d8a961fdc90682350319054e401822f185d044e20a854b07b61174288402989c20e4c4eb8087025e0cfc90090c109420f2c176839b075e00a45648c711906322c5fd81ab172900a6221815300522afc55c8a3702262b5a0a9c65f18c60d7c62386b307b6422a014c57b035e00a46038bf302a62dca014c029088a099c05c8ba314a22e2c089c45d0225110e5628c59187a31dc5fc854b07b611dc22984c287bf2e540d58270860f13841c986ff0d22442c312857f0a0604bc2cd82f988b60a4460d8c1f182a30342a583db1f061f8c3fd88a5060e063653080eb05b904f609e8aa522ce2f540c689d7175d04f622183df179a04f452b844d03ce2ebc0f289fd097a43045eb82f917890f7e09e8a57089a079c5d781e513fa06641ef444d809206345d740498092110e8b38bd480930f7c5eb8291097a12745e28b650afe1dc43568bcc802b0054024412f802a04ba220c015178d10ce00a913e885b0054649441f802a29fa20bc01517d1101e00a8c8687c3005461343df802a2f3a1eec01514510f6600a89da87af005459243c7802a299a1e2c015164d0e9600a8a42873f00545914383802a319a1b8c01514f90d5600a8c4e865300545694325802a325218fc015192d0bae00a8c50827b00545e7818d175e0a442ae8bd705720bac2cd409fa412041c09e8505013e051c1db81a285f32d940d58baa85d72f142bf8b65179a06ac2a68baa844f426477e81d6836f089c0db82f905d50c2653081eb146d06de0db82f9871208860fa8220858b088c0f581f1147106de11381b704ae0ecc062823702420b141b990eb23e209a2175c2570c82438204dc00b0012026c0644223844630c2164c3790f920b22174c35523350b762ae84d285572e1c61c8141187d055e2d283f321da2bbc0d14113835a154c3778415022608140ab41139706044c5ca41579572044c564400f802a205c007813b07e5003e391800f03fa06340ff832b03ce1c4c63f815703962e8a0ffc713150906363898bd6801f1c8c38e871319320b7400787130e462f5a007c71303fe003c3918c90801f06343918015009214142218c7f18da2b5c542841503ce0f7c603813d0556003c5d142ab8ae60aac05c876f0e6a167422d845483ff06343918c9115ae322c0ff8a84831b0054024873704a21c8c6488c07191602dc542400f801e05fc062807d046e063216ec7130e462d72169c2d315421a4c55342d38d2a11fa11cc23909820b7483686d7215d08e6348881505ba4274371906e8413) (ReplayFast.packedGroup 6 0x1b948534189a0e2170c0f14049839e099c02441478e1e1a7209ac01517d904565c2802d181d030e5da8b411865019607582d50229006e0a38c11223a312c0328a13003606bc0a38c11013e04d40618abd05d6065c0c489c51871065e0cb8bbf026a0bac0618abd09e21d843ad82070402048c2cb8104832f04d4175855b06f20e4c3ff86ff188a1a442a78755103104d607780f1032d030e38e81350186315c0778197988a1ffc5df4147803606bc6258065142613c404f82eb028e2efc077837d065a065c55e81290606144c3e583510eb2315c3d3871f0431065e0328a13028e2efc196801b035e03bc62584f1013e0bac4eb8d03032e315a0a3c09f021320c40f1409f80ca284c1758267003606bc0f88c1102720a448e380bd0b390196032810904ce027a084c9d72172315204fd0c703c501960848c54803706e4625801b04ce32fc608813900c9006e0f1801b18220e2c6508b0c8037447462582eb0732090c55e801b0572284a00dc2eb0732090c1338b0d0aba0e54869809f0676020c87c91ef00362efc622814704d60cac34b822b049a3eea15cc9a5026905de0b4812e82cf188c0bb816d02cd08ce2978598835f3e4c52e823314d6170c15c8a33046629ac1e38f9314ba29b41d5857d0dde156c7a681af04ce1bc408281e30d5e15fc15490f320e200742cc89bf0482299426c84cd09c24514093856b1ea634dc29f87730912123c2098520857304e453442338e1229b2082c10517b608cc5f7410597d604e41338417005a2da40828be302720b32082c4170ab211c408282670571041620b810517d50b36555814117c90ae687981e284671c5c5f541e38d7a007416686ad0d622fba0ecc3c50e1e07fa0cbc1230f95042e0f1813c8133140c0d14021846e0082049ccaf02050176196813c80b701fc04c402d80b60ebc8878c0b079e0f341ab8359005a0d0c049819703b203f4085817f04660b0c02e41d9875e0f340cb900706b2443c57782b8832f0f3c1d783cd005a0d641a1805b032e279406282b8832f0f3c1d783cd005a0d641a1805b05da07640cb81a285db00b42ce81978a06072a049c4710de6024c2ce852d032e0674074402d875e0f341ac805b005a387415cd12507e90a8e3398f88818f1c3c38c8ad880b70ebc3b2805b018e431c88783cf079a0c34187835906b60d7415182b90afe210215cc2a10572033c18c859c857f0b4c0f286950d2e29e215cc2a305421bcc21f8229025e05a426a836e845b19dc116429782d638fa114c11b00ee428a0f1c6950d2e322202dc05b018f0f3c14b8337002a0f5a02dc765079e0c7419b833908ea0ebc87f80c700b60a444ef8b2d15222be415c83ab148e07940778303163e3cac325811b057e3c9202dc3cf018e0ebc87f833903c6016c1d7870f221e2a1a0f1c3af21fe1c3c517405b875e43fc063847500b607943878ad880b706e41e78337075e43fc06382290c2a0ce43b281e300b63cac08d8f2101de03c45e441e39f5e078c33e8fd880b70f3c19b86151f5e016c7e5867507f23f6a114c60b1615031e3b283cf066e0ce417c80c705da0c220f1c3af21fe11c40f1405b818a016c11443098e122782183c55b00290bb68388475063a1c643848be722ce324456b84e101de04a40f287ca852f0f3c19b87090789031e17c83cf060e0a5c0638709080d031e3b286f70882192c0dc8339023603c479283b303ca0f341ac82ed0766031c895830b11590a5e18387650dee0f3c32582f903720ce408d833708ea0c2414b80ef1e4a07943848a92852f1bdc325829701e21c245e542979e4a079414b430988ea0c1c17c87650dee0b4c0f286c500390c1e1e78339025e0c1c238855921ee1672183c70907b90be615c83cf066e1c245244229879e0ce43b28229018a0be2182c305060e2b8c58843078c5618a456f4305810e1e8c57042f98766111a179c6f104410b762f891ca85b313e46224295827a03bc14a42c98cee19ac75042758b26133a11ec1f1059108b679b81751ce106a60d48b1483af075c1168aed0c9e2c5a116c0b90c9a2bca0d4c729151d05be0b78a3503e22ac205ac1a9016a30ba0bec22d02f908167ab8e5d02ca3c8a0c1c129184905f635e801d060a1ac40c14173861207c40f28ab282df07ac0f28a5e82d305bc0b9816902ca05f47aa41699cb205a472141cd839a2e343288c5a839b193c3268b8883931c3c55a41a9816a06a45bf41ab9566306c043841514c2154c6118b7d185e0d4c1024195839243d20c6c36d08ad054e29391b481ab01e403e80d1019e108c1db40bb8b1212ba014c1ff01aa02ec0f581e5010e0a445308c23181a0da42ae83950afe307c2cc8b39005213dc0e282230d260be206ac0bb03ca054c1b88a7b0afe127406a415383ca07ac05d815322022c740f281eb0176054c880818d0ad215740e6418da1e60e7a0a9ca6107c210a461140d5a2b62a0a05dc12903d60794043819501aa02ec18f81ab185a2984905869102a606320d5c31f032a0e1c41891011e0a09c45f38a450aba00a464c8c7d03562e820cac36914c20e1c4188f0514ea09c452881ab1509035660f838710623c1464583df18e102ee04385510dda15dc0f581e5035e02ec53083e105ba03ac60d84150d26065205dc1e5010e20c413885510dda15dc0d78709077e105463f4087847a)))) (q (q (ReplayFast.packedGroup 6 0x24613784190122034a010c307072e026c00a910b0c4a000423885910de200841b0825904b60634045849f0d16458c06981e1027100861838397013600548858625000218f42c880610de2008408a826f0c0104561838397013600548858625000218ec2c884710de209ec06982e3078210f429f4021851e189400080cd04de00840ef853f093e1a2c8b140218c4a0004050826f0a7e127c345850909061a9c009833507720082030c015013611c41ca8307072e0a4401689d7059e08641e790ff0c7a0d841b1823b022a018405380cd04de04d41548343067e056c2c8850516b5056e30a801b0b4a056c339866b08cd056e30a801b0cbe056c122868106bd056e32f8e9b0896089a09ad0ff075a0d8c10c89d7025e04d42cc857f02b605a41728117028f004c1f9413584321bc42c8849f0c021422030c3970136005410c83cf21fe0d8408a83ad005a275c238839504f6034c171813503ba279c1a1812f022e01840b4828f09fe485c178411581a20f4413d400d801a004c04241038c16006a04dc09b0206045428483eb0029026e00a809b060e2e048764129824212aa08ac0151e5643b404d41098d0a19c4814409b8136040e2ce80148137036400a830707aa061404d8129018a030400a802d013e040c1329223036a04241a381890229042609480c50182488c0c18147046e0e5c12b810304ca0c1c37885ed0e5a0a7c08481ed0a11042609481b5028e030412b809f0206099400a83970c760adc13e85670212062626b815a8137060c0a38129018a08dc0608257013e040c1328015072a0c1c1cb86f10312046c04d872d24460844678853f0832187415b810904f9062600a8307030b2e043a54183802a15fc3a541478252005427f81ca825304a405080da825304a409cc063019104d600b8013019104a62518014822b068409782c70c45042629a841901d20b9c1424105814e44d40ee410382060c1c1cb86fe8207178c06d80af014e0fa2076c209003503ae391870f03062ad2061c465003502f605e86810cfe409205ed0610d0a409a05bc0b70d020a8a05bcf710cd63dba04fc47500cb09740ff404987b6006a023c4c70a2a131200ec4fd0037385400d801d008e00541aa8709013d011e00d826701da04e42c0801d016e166c05e8be6803b04d400d82670762160c68284d70036040c133401b826a006c2ab804901da471a00dc1350092160400d80b7040e06bc032801d0462011c28490110185011e032801b040e06bc00e82310092011c061cc330506336c59e4047809204d40aa8105003a275c68185810036404426c80470211007609a80491a06160405b812f202214240aa84d9020a1b0400e40658092275c00d80b7040e06bc5088c430ba2336c5a14049822a012409a8219059e17742ad80eb016e081c0a380650236485c24c860f08e243dc1014049825203ac839801b040e06bc0a380c30aa610745df870f0091051e08a818902690456094801b040e06bc0a382b5083a154c61b8b4118860cb40779073026a474408a83a70abe0c0c624414781d60ae2094c0b701d627ec05b8207035e006c5a08a0b026a284c507870b03122842075c0b7028e284c0a39073025203ac00d8109840e06bc0848c56828f41cc0a38129826a156c25e883103c615fc87986f305221c3c155410984623112075c8310212078a00dc0eb0036275c839401b826a03ac10c86910ec21fec3ae90bb016e081c0d7801b0ffe06145098c4505b203c42a784970a2a4514094418580361d7485d80b70e1e20c40828635141d006e075801b0eba42ec05b89fb177e18d42e18104825320c408240eb830a03ac121813481d704a4075801b040e06bc0c28abd18ae2efc6228385106213940824185825203ac00d875d21761c245de8abb106206e2094c0eb0ec21d6c09a85810252166c2ce855709c204d46818123016e081c0d7850902aa1364082801d064e1abc0c280f1188904a6076813482071674076c139052103ae05b8a110e32283a00dc0eb003602dc12680eb0ec21d6c08180ed0036275c829875d217612343878c46820703ac3b0875b026a02dc10381af0aaa1c645078c47065a13c428983750246340c55c40ed826a02dc10381af142231242788513024604a46818aba81d704d42bf8207035e0df43b087a9016e03b408282bd06420d3c128820102060b5c5078a0b01d61c6427f8f2b08f6445414e8a10840304d410381af069e0802128c105016e081c0d7812f020608063488695043241c462140ed826a15fc16580b7040e0424032811b0de604bc1968f1b0f023c8436686d9003a3c9435b82850c960e342ad80ec821341c409a40b78e7e02dc1498267026a140c15490710c961a847ea86e90dca3eec7ee83430c2902de8638109020a04d410381af03c6099c4eb825104d602dc1008c4082130b34133810917760b54860827685ab0b3413381e2859b0ec44eb90e505732eec13bc719177909ae09c8c46849b1c3c5074243a0e2006a103c2430f5a081a121d1d11822474410391fb1395081e8e8824304ce32fc1034243a3a2090c103c2071819090e10381350522157488790f3075a078a09ac13505d508ae33e86771f5d081e8e8813904ce08043878c11157a12f415542018e1e42e20dcc6350209065e0cb86db0d8a09da0cbc197215e1b3c84d41978d9a) (q (ReplayFast.packedGroup 6 0x176455b91c50bae1754032904720961be467e857f22b240bc0498f6d1de23eb487a859903a215645604117822e0d941b185ad19fa2adc12381b900c9045e2d68cfd156e091c0328117079a0d6c1ae81b98c0202340694141956e08fc41f82a4822f17542eb91590441020604082a48127024c19e85d70baa03e608b82208127024c055c2470b560822049ccfd0836091c2ea85ad0b562adc04980ab08e60fd48e28011083203e40a041b79c56062477f41418282053e1b2835d079a0bca0a0c57f00de180461a40f98afe1a94189853a81571754123826908da02ac23985d500de17642eb85ad0b560aec1fa91c5011a2bbc3008175034604ba049c247083603e455b8cfd03fe01242ec85d50bae16ac314862d08e60aec5e48b5318e60fd48e28395029e2bbc53c81b90126026409740f9956e16ac01080f90a760fd2049c41b03ca024c0a08bfd036e2e5a106d159002907fe0ff80490baa175c8ac820d03fe175c2ec82bb19f908366448709191508160ff829107e20aec1028c8884130bc406c42078b56116c25442058e3a307a101ce5502fa396a100c203040205fc0be8e7a8407416473c818520c1080673b810f20b507de0bf8fc283e73df40bf8f7883931c8c0e441ed8e1e30720f4c17d030a3a420eac1e9156904f66118ab318362f7c5be81d50279078e0f18e971d06060c74c41e383c641fc0a6908083c706140c4909683a72f7c05a8c1f1846074c61741c5844607cc0e28b3882eb08140f1817502c6393a0f1c2971e21071631581c5010d07861bc8377079504060808e5681df29e407781db979203c452c41bb9cb606ec72c40a3814603220e7c83102ef0c1c1104129a3720f9c06d404782ee011a057c1670206411202cc0170e1e002a00bc00b0a7a04bc0ff80170afe1bca00bc1ff1436288c1ce89cd005a27cc2d083ad21fe1632005ca2d0b0e28b450e84e7139e002c0ed89ee8017139c4e7812f03c20e241ee81cf08e202bc06d82fb01ae016400b81e3001604a20f1c12f07ba11c405780d701b6016450f83ce83c300b41ee41db87ba04bc2ac8471005a0f3c87989f5144a076c501833713c1071e74281831d3506ee0c18e548337064c1e7415f9d4e3aa40c18eaa8137317c11c408d811a026a080cfcb030a3efa04dc4310831014e029809b020239aa029ce6d031240b2026c1dd07d1001e2fc80072366461c801804d03121b6c81b40078bf2091c003860f0bae013636d8e74800f062436d86cf23a640dc81c85d721dd000e0038ff502be39840a6809b031200747fb80031fe247e455b8c9f23663ae47718ffb009a1ba439d8fef0cc208fc02a8fe8807700ec029415fa006001c7fa85f90c063fdc3698ffe80a70fa42d59002800f057c7fb81e3000e000c08781f6800f078423881e104023fc421b842f000e35ac3a9819b00a61eea0cdcd6b04023fc40f0842f086e001c3a991d702be066c125843b1e523ae47ca81c703760e920cdc2011fe2078421d81e3033607b2100c1e302be3fdc0c281f79cc2067c0fb41e183c60784730819f02be3fdc0fbc31922d107860af8ff7030a3fc42108ffd02be3fdc36381e083c707dc100815f2326092c7fb8e61021e000c0f1820302d63e52101c47107b1078e0af8ff7040239840c28ff1025e47fc0f1420186323ffc0af86cd1fed07de6b98f5a83db005475c8f291f2a06ec21c8c3b1ff209fc0ff841f0c560f2a0f1c1651e5107863528ffe82bf17e41fb8f5b02be3fc4352919320063ffc7f48e61004e169c7ca41d98e1e1c8c60b41bfa1da1d2c06c41b9959a1c3c5644193832643b20dacb511f1e10d20d7c38f0501064e7c7819f032607640d5c43516a106862938232831b040c547401b881e006a0c4c40300350616202801a8307100400d417f87fe006a0bec3fd003505de277801a82cf13b400d415b89c6006a0a6c40d0035043e205801a81bb037408740f5872203d2007c3bb001d050e0a1814c80ab015416e413984e6005209ac1bf04b9045e1838cf48227029c212410187f6006a073c2b305622b6a072c4f70035024e0f280ef0746049c049850f0201024e1968093054e1b2417e409da216027437e409b8812006a030c47100c900d61b3825e80430054183802121da15fc2cc80150136008480185ab0b6a43b402f80d10eea11c418383970de21d4c28184ff0dfe096c3538035041a0212010c01501ca039c0108061072a044c8c9874b0b4a116487a81a7062e05f2082c17f054903960738021002a026c2388307072e1bc42c8910b0dfe189431d8001012214fc24f868b22c6120c07281a102ce04ba073c021002a026c2388395060e0e5c378857f01ce140c27f910b0dfe04bc312863b000207b4048827502ce07dc08c80a7020a09ec1b0818081cf0bbc00a4021860e0e5c01086fe8117039407381688043018400a809b060e0e5c010813902ee1a7c09a857f2216045c12b808b051d045e2c0857f08e208ec2598105028e045a082c043020a00da08bc57f08e208ec2c08395022e003c8c9828f19fa1d2c0e582790356092c0ad4177802a026c2388021026a15fc1f8921705ca16940b4c1a302ed04e6296813580420456423801481bf197c05a82492149008600a809b08e20c1c1cb86f10b22442c312863b0c7a0004048849f0d16008435380df04ae0b8c13d80cd0791) (ReplayFast.packedGroup 6 0x69c1a08343001216d42d585ff0c06181c022824b03c6010c10e802101261a8c00880fd006605e4082874b001e088c09e80810c52013c0578c128023055c08f812b0116137a004c3f50076069c1a08011002600240368069049644c41f8812b0082054408f404f83c602ac3348298808304ac07a810708f6010401991910042013a03cc12500f218a40b38b1e80f307340b3810305ea42b2032c0a9151100ee03c800702560fca003c08300fa01e40ae80650136033c068912907e6400c0588007242a16ac059827f07d2035c01d80e715ba0abc573403ba3ea400c059812502be00ec0eb904e8077060c01d415f9de6060c77740d784fe06a45818af115c2057c15689568137020c8ef80d7060e05940c984a90c06026a054c1e7015228fa0cdcc1f0092021a032c0830335001e0038064833f4434032419d907601920cac44300c906468a38064830f0684032418184520192016c02d00c905fe879806480e301c40324179832a01920a9c15300c9059610f806482bb4044032415b893a01920a8c31300c9008e011806482971bcc03241439a0601920a0c60100c904ee66b8064826b0a440324133a1ea0192096cf2b00c904ae2bf8064823b1644032411789fe019207fc50500c903ee281806481eb155c03240e58b02019206fc59b00c903762cc806481af165403240d58b260192065c55d00c9031e2ce8064817f06940d18083032502ee05d902f030a39ba05dc14d030639aa059c2d100420982048c61d012100ee032847123ea00ec8198665206902ae304812503c6053433281c6812f488c10a817919c1011e02380971d2605f474f4097830a05fc8494047a10a3a24087907a807b00f404c8065007a308c0b38097002e30bc3568575013e2df41d480b501561c1c5ef8857076a1ccc0c08123008d025e032809f0b02432c28286bd01bd00f60328097002e04ec1f98065012e00f400b409780ca02ec611815517be30bc60d8579013e02d460f8b7d07521bbc07281f5185a008406e8b3914c20e0412a86af064e06b42a780f10e0e215442b88590ebe1e843ad87950382025404b808708e2036c06b806b01660a6c0c340bb813e12e40e9815d07e502ae61786b5025602d40998046813341c4032401f803e0192049c39500c902065588629156501ce2ff806f87ea01b602f81ee80ab015472b4057818e3c1a02ac16d1cf100560a580150afe140c838831316a206ac0da8099039e1adc57783f4802b005486382fe80a715dc3a4405188ee056c05d404f8bca45e2025c25707a60a82017c09f026a2bc2013c34d040100960ae814301fe02fc29180f5014a054200dc19f23c9000e30a80030c1d001e80185ab21da017c01c858b0436021407d850303420352001c003079e175c2ea820d044100167168f0103123bea001c025000e006c001823f048e176c2ea85d7238a024c025802705120012013d1c50b560fd467e85d5004a001c00d823f048e176c2eb85c11cd240747b290211fda009c0178f31033a013c165820b0efe4624224816b1f45013e2ec85d7023a00ce15d8064800b175c2ea85db048e08fc00d8007004a4714049804b0b8200cc013804f21423e3435280050b4e3f82027c01b0b82175c2ea85db048e00948e28093047e000c003804b0066009c02783e30f9a1f54330874307da11242f980050d4a3e140b58fd0809f175c2ea85db048e08fc055801b000e009467e91c5012616ac1fa804b00de16b42428491009e353c7c28f11033a0474575850d05be180404685ce809f006c24884850b82175c2ea85db048e00948e28093047e001c2d583f5009600cc0138051009e403479686a50282067408e8aeb000a0ccc16f830103222daa028c7770efe19848c48057089200140b586a51fa1013e01385c10d8500ce7328e4f1d463a5c01986a5000a015c3c29109225e1b0c1f1404b8b5a17040c48e651cd2393c751803309160f8c3e6866100aa015c75082f70009009600d80ab0006019433e809308e2021a003c01b156e001c0c480251db200940278007156e000c11f85db1da63b5413681fb0095013e55b85d51db5009600d8007004e2adc11f82470baa009477681b707ee3b3c2d386a50009009600d8007004e062455b8003047e176c0128ee11dd601cc1fb877f1d964624027816b00d9009600380510036009c0c48ab70006176c67e91c5004a13440a0804b03be0a2c33487cf19ca07ac54e40259dce3b340b5802480974714003801b156e000c2ed86a50282196c7748ed11e1209b4096400780362adc001823f048e176c2ea85d70b56389c7128e2b1c5e01cc3bb866107ea012c3a28141000d0096012820f0449006e02980ab156e000c12382070bb217542eb86090b5a16ac032867d22b20a44102847119fa034c17983f5238a021c2bf8095011a004c2a5808100361f643f082c1084e1be47084081890a13840728599002e14941a081c30345014e55b8003047e091c2ec85d50b5a3a0c80d8fc500a20f0c02990870102196a029c67319c9001e00182470baa196c750826d00e61dec3d780930cfa168a001c23f048e081c2ed85d90baa175c2e08003000e40b482080532076405473683f71ed600bc79a819d019605ac7d540cb87ee3dac81f902d03f2005c35290430d0e17cc09680570c4e032a017c49102ca00ba003c117000e))) (q (q (ReplayFast.packedGroup 6 0x840f0818b07860ef411e4025825600fc02c800302b606f4594818d070a04da00bc03f069a0d241d683cd21fe0e24323400b863a0f3c012870f002e01540054025804a005c8d08055007e281a012c32f0e26002a00bc017004a4684197832700ae1c3c5ef4025a342088436e86d1063a014c00b832f00ae017461185750ffe04e460f869b004a0124129802923f605ca012cc23004a01440278a60802f014c01f801680a746843878053001700fc005404f8246013a02ac0570e1e0c9c1978bdf0256015c384832d065e000c02a815b1761015e1968327065e2f845d9805300ab04ac00181cf01bd014e02988050ff21f84197832d17661b746128221185e067c3ff8625184208d453191fb033a076460e80950855014e1978c25064e2f841968bb30dba1b4418e8221185e04e434d87ff1842014c012805114c6048c027857303d9014e0e480eb00a501461da80f7094d013e0cc8234809307540e481fc8077004401d403980be00e4024404d85e2018c051402f801e04ac0a54023804600ba024c03f01090106043870f062100fe0118004807b1204034403b8a120012015c00302fd0066080802b04050056100817102da080c02a4013802619fc33d80188027004c00a4035806a076a01bcf430d023cd201ac2cb01e603ba019c2d3057e079452a869314b100be0088508805b013c0f98185021e3dda015c101021e07da011c00301f606fa00ec0030196037a009c0030cee004a00cc68520990056001903f0d024242009c67d20790046001806c801f000c0df40098a1205dc0bf400780923cf2002c0c700070044002800300c2003c8ef8009051e47d400380b3022e00ac092400f8006034c008800300c20024147828d0b6610f400740118022000c8ef8ab701a5004600280130032004400e80152099007600a86732151006603080b30011004e0308013000a007431280b3003201848f8802100e900760088005002a0014340866b20a10066340866b20a2090481a8185200639ca00ac6670cfa19dc82740138b560022002c0050023000c0394005800a0026001806e800b04d403080b3000a035400485ab0b6a01da004c0050006045c1474005a32600cc0088287000a016400480cf002500260198011050e001402c8061016616ac00180d3001206cc026802c801301842d9800301a610f40198011050e001402c80b30b5604d41478009001e0f9401f802d078600f2007c12b01ea11ec03c4009803a14a2002c061016616ac09a800302c200ec14783ef01a600540078009032a01c40ee80c907d2023c00c803f035e01940024011806604d4008806100060a3c1f7800f0166067c110401180c202cc2d58033026a000c02c8023019e004404f80c5018200b41f291310222092c13f817302b22b82016c1350006078c00c817321f200d2008c0cf00c202cc2d5813500062df401681e3003207c4528809321f20042016c0cf00c20fa489881dd049600ba015c01d00b1008e152808a802700745674005826a2c0a001c003025633f4001811d0256039401580d1019a018401f801907860fc47af81cb0166078c33e81351566306c5be80b50009000e01580d1000603540098033003306ec01b8185029a3f02009c0030066035407a80cb060e034403080190166191c1f883f5014e0104009806702d204645778113067e098a00cc02b01aa03440f1803f01ea032c183854100c20f0c33e8087026a066c53081c5044600f460d8c1f035a029c05086ed0df205cc20a8051025e308c1bf8169005a069a001c0d1019a018400c808d01221df42dc85ad0b66061c6b986a507e204ec099802300b20274001807d0442015c09a80b702d607441648e2880fb151409a822080ef02741104019803200ce2fc80028033020403e85390a6e0344066808300b203740198d730ea6464c1f883f31ebe072c2da80130032120c03b81750456022e09a85c48067037403e85390a6e0504019403580c200d4049816f02e618a4162403381ba020c02c808100fa14e429b80d11ae60fc41f985b50026120c24f80770dfa05d411081350cfa08b2016c033005a003a041c07d01ba020c2da813a810703ec07f81470905020603e80610166037409d80610166020404c83f0810314e429b81410a1101f603c80010c4a01e41ad910b06c60f341104079829e14fa015c061005646e2036c12d037d009e30f802680d311f4284404f9c92391c0be8e4c80973a740f48e86808b19b434190348087042c14a8f44806f00dc0dd404185e2464c10980d2807f02ec8189045031239c201bcfcf03123f0a01ac03503d60712002c0b90009001e09580fb000d00b607d812b029202fc0a88aee801f03ec0958151001d00460bd8ba0801f03ec00a83f50166003c04c8145027e019c01d801123260fd42d580b30012086c10b803f01a60ba402581dc802304ac8c983f50b5602cc1f2846b03c6092c08a8304801f0104004803b017e069c00783f50c06004401b8345028600b40ee4041829202fc0078aee80670cfc17280f8801f00ec00480bf034e003c0198107021a02641f981cb1ebe116414782c30042078c1a28079026900ce395802b813214aa007c03b01b2036c0768063011204c40944009801e002405f400f807600ac0c7913b00ce0d048c983f50b4a092c26d91310322485c0cb40098076) (ReplayFast.packedGroup 4 0x25c010800700b1004616d82e101d1003e0018ab701b1003630a8001000a000c6b980230022002c004803f005a036400c80e109aa011c02c816b002a058c006815b001e3a3471e8e711d361fc433a804b021620c4071400f800a000c6b9800d028600240ad800b003200b401f805902c600540b580d901c200440c681e5024e004c73683291c7219bc00740138016000c0be80451c6e003e13887f10662042c025400d8006002c0028d73005a00fc02c80150046036c06c8089004e0d2c0aa804c801700bc00180110251002601f812b0075001e019800702c63cfc7a2817d1e8d001e7c58f7b02fa3e02000c011000200fc0028003001100060008007007e01640028003079e01b488082470a1204ac00e815b0296046c14a84510086042c1f38f4702fa3cfa000c007007e016400280030016004c3128001001a01b48808153003e1424095801d02b6052c0c08041018600dc38c8034801701ec03f800b0006006c41f8109204a19cc831400d84420c1c01f802b0075001e00580030c2a001c00980bd002200fc006800f0256007446a800302b6052c0188647002e017c01c8121045e473a003c005002200fc006800f0256007446a86151ae60164270800b00d62c6452280f10052052c01283e7000e021a014ca45007e016400582631606)) (q (ReplayFast.packedGroup 1 0x18c911803d0821001e006800b000a00fc00180db01b20224031800f003206fc6b984a92326045c26585b50b56092c127805b2446004408d821d0d4e) (ReplayFast.packedGroup 0 0x10012001401f8003000e06c4065801f01b603640568089014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25453 : (runProg 6 (evenMask 217) (s25453,get4 s25453 0) p25453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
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
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h80 h88 h99 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,Z7514,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4998 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R Z5698 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z4114,Z7754,Z181⟩,⟨(R Z1145 u88 88),(R Z5186 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5837 u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2858 64),Z6842,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z492,Z4346,Z492,Z492⟩,⟨Z1380,(R (R Z5362 u20 20) u127 127),Z1380,Z1380⟩,⟨Z2272,Z6118,Z2272,Z2272⟩,⟨(R Z3208 u128 128),Z7154,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z583,(R Z4627 u103 103),Z583,Z583⟩,⟨(R u29 Z1508 29),(R Z5546 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6410,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z7374,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7624,(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R Z5041 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1940,(R Z5737 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4151 u100 100),Z7824,(R u72 Z276 72)⟩,⟨(R Z1195 u88 88),Z5240,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨(R Z2993 u124 124),Z6874,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z511,(R Z4431 u100 100),Z511,Z511⟩,⟨(R u60 Z1417 60),(R (R Z5407 u20 20) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6190,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7196 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4690 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5582 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z6464 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3560,(R Z7416 u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7664 u88 88),(R u65 Z68 65)⟩,⟨Z1029,(R Z5077 u20 20),Z1029,Z1029⟩,⟨Z1967,(R (R Z5770 u100 100) u120 120),Z1967,Z1967⟩,⟨(R Z2781 u120 120),Z6761,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4202,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1281 93),Z5283,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u35 35),Z6004,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7028,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4490,Z543,Z543⟩,⟨Z1453,(R (R Z5469 u100 100) u120 120),Z1453,Z1453⟩,⟨Z2329,(R Z6247 u88 88),Z2329,Z2329⟩,⟨Z3357,Z7255,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4917 u120 120),Z696,Z696⟩,⟨(R u64 Z1625 64),(R Z5624 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2522,Z6504,Z2522,Z2522⟩,⟨Z3594,(R Z7446 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,Z7706,(R u65 Z125 65)⟩,⟨Z1091,(R Z5144 u120 120),Z1091,Z1091⟩,⟨Z2033,(R Z5801 u127 127),Z2033,Z2033⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6794 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4251 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5323 u20 20) u120 120),Z1347,Z1347⟩,⟨Z2242,(R Z6054 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3067 60),Z7082,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,(R Z4550 u127 127),Z565,Z565⟩,⟨(R u93 Z1490 93),Z5514,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z6330 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R Z7320 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4951 u20 20) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,(R Z5662 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z7480 u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7543,(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R Z5011 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1836,(R Z5707 u127 127),Z1836,Z1836⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4122,Z7761,(R u65 Z221 65)⟩,⟨Z1154,(R Z5193 u20 20),Z1154,Z1154⟩,⟨Z2145,(R Z5848 u120 120),Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4370,Z499,Z499⟩,⟨Z1389,(R (R (R Z5378 u20 20) u100 100) u120 120),Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u124 124),Z6140,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7168,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z590,(R Z4643 u103 103),Z590,Z590⟩,⟨(R u93 Z1528 93),(R Z5551 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2453,Z6424,Z2453,Z2453⟩,⟨Z3503,Z7384,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R Z7639 u88 88),(R u1 Z40 1)⟩,⟨Z968,(R Z5050 u127 127),Z968,Z968⟩,⟨Z1947,Z5745,Z1947,Z1947⟩,⟨Z2748,Z6742,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z286 72),Z4163,Z7833,(R u72 Z286 72)⟩,⟨(R Z1199 u88 88),(R Z5246 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2176,Z5968,Z2176,Z2176⟩,⟨(R Z2998 u124 124),Z6894,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z519,Z4443,Z519,Z519⟩,⟨Z1425,(R (R Z5413 u20 20) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R Z7203 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u80 80),Z4702,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z6472 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R Z7423 u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3876,(R Z7669 u88 88),Z87⟩,⟨(R Z1036 u88 88),(R (R Z5087 u20 20) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,(R Z5777 u100 100),Z1973,Z1973⟩,⟨Z2785,Z6771,Z2785,Z2785⟩⟩,⟨⟨(R Z352 u103 103),Z4211,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,(R Z5294 u120 120),Z1304,Z1304⟩,⟨(R Z2215 u35 35),Z6012,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3055 60),Z7050,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,(R Z4510 u127 127),Z547,Z547⟩,⟨(R Z1463 u124 124),Z5474,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u80 80),Z4923,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5636,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2526 49),Z6528,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3615,(R Z7451 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4070,Z7715,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1106,(R (R Z5153 u100 100) u120 120),Z1106,Z1106⟩,⟨Z2047,(R Z5810 u127 127),Z2047,Z2047⟩,⟨Z2844,Z6813,Z2844,Z2844⟩⟩,⟨⟨Z455,(R Z4266 u20 20),Z455,Z455⟩,⟨Z1354,(R (R Z5330 u20 20) u100 100),Z1354,Z1354⟩,⟨Z2247,Z6074,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7091,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z569,(R Z4567 u100 100),Z569,Z569⟩,⟨(R u93 Z1494 93),(R Z5522 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6350,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3460,(R Z7332 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z781,Z4961,Z781,Z781⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z5667 u100 100),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2575,Z6610,Z2575,Z2575⟩,⟨Z3680,(R Z7489 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7559,(R u65 Z24 65)⟩,⟨Z924,(R Z5019 u100 100),Z924,Z924⟩,⟨(R Z1840 u35 35),(R (R Z5716 u100 100) u127 127),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6681,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,Z7803,(R u65 Z233 65)⟩,⟨Z1164,(R Z5206 u20 20),Z1164,Z1164⟩,⟨Z2156,(R (R Z5859 u120 120) u127 127),Z2156,Z2156⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩,⟨⟨Z503,(R Z4406 u120 120),Z503,Z503⟩,⟨Z1407,(R Z5388 u20 20),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6148,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7183,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z595,(R Z4659 u120 120),Z595,Z595⟩,⟨(R u93 Z1532 93),(R Z5561 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,Z6434,Z2466,Z2466⟩,⟨Z3531,Z7393,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7646 u88 88),(R u1 Z44 1)⟩,⟨Z985,(R Z5057 u20 20),Z985,Z985⟩,⟨Z1954,(R Z5752 u127 127),Z1954,Z1954⟩,⟨Z2756,Z6748,Z2756,Z2756⟩⟩,⟨⟨Z298,(R Z4175 u120 120),Z7844,Z298⟩,⟨Z1210,Z5259,Z1210,Z1210⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨(R u60 Z3009 60),(R Z6932 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z533,(R Z4455 u120 120),Z533,Z533⟩,⟨Z1440,(R Z5427 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,Z7222,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4715 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z5606,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z6480 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,(R (R Z7429 u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7678 u88 88),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),(R Z5111 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1987,(R (R Z5782 u100 100) u127 127),Z1987,Z1987⟩,⟨Z2797,Z6776,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z392 72),Z4227,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1323,(R Z5303 u120 120),Z1323,Z1323⟩,⟨(R u99 Z2220 99),Z6020,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7064,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z555,(R Z4523 u103 103),Z555,Z555⟩,⟨(R u29 Z1473 29),(R Z5490 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6278,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,(R Z7296 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z729,(R Z4937 u20 20),Z729,Z729⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5645,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2531 49),Z6544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R Z7469 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4087,Z7725,(R (R Z164 u8 8) u20 20)⟩,⟨Z1114,(R Z5161 u120 120),Z1114,Z1114⟩,⟨(R u72 Z2071 72),(R (R Z5819 u103 103) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u64 Z2848 64),(R Z6823 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z472,(R (R Z4298 u20 20) u120 120),Z472,Z472⟩,⟨Z1359,(R (R Z5336 u20 20) u120 120),Z1359,Z1359⟩,⟨(R u60 Z2252 60),Z6086,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z573,(R Z4590 u103 103),Z573,Z573⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6362,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7339 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z789,Z4967,Z789,Z789⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),Z5674,(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3688,(R Z7502 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7576 u88 88),(R u65 Z29 65)⟩,⟨Z932,(R Z5028 u127 127),Z932,Z932⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5727 u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4139,Z7819,(R Z268 u8 8)⟩,⟨Z1172,Z5220,Z1172,Z1172⟩,⟨Z2160,(R (R Z5871 u120 120) u127 127),Z2160,Z2160⟩,⟨Z2965,Z6869,Z2965,Z2965⟩⟩,⟨⟨Z507,(R Z4419 u127 127),Z507,Z507⟩,⟨Z1411,(R (R Z5399 u20 20) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z6170,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7190 u80 80) u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z605,(R Z4678 u120 120),Z605,Z605⟩,⟨(R u93 Z1536 93),(R Z5573 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6450 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3543,(R Z7406 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7650 u88 88),(R u65 Z64 65)⟩,⟨Z1018,Z5071,Z1018,Z1018⟩,⟨Z1962,(R (R Z5760 u100 100) u127 127),Z1962,Z1962⟩,⟨Z2768,Z6756,Z2768,Z2768⟩⟩,⟨⟨Z320,(R Z4187 u127 127),Z320,Z320⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5273 u100 100) u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6947 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z538,Z4471,Z538,Z538⟩,⟨Z1445,(R Z5460 u120 120),Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R Z6235 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7233 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z671,(R Z4731 u127 127),Z671,Z671⟩,⟨(R Z1604 u127 127),(R Z5612 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),(R Z6486 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,(R Z7440 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,Z7689,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z5125,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2002 u35 35),(R (R Z5792 u103 103) u120 120),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6786 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4239 u120 120),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1332,(R Z5312 u127 127),Z1332,Z1332⟩,⟨Z2225,Z6038,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7075 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z560,(R Z4538 u120 120),Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z5502 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6309 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3433,(R Z7305 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z748,(R Z4941 u20 20),Z748,Z748⟩,⟨Z1712,(R Z5652 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6554,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3653,(R Z7474 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4098,Z7742,(R u72 Z172 72)⟩,⟨Z1140,Z5176,Z1140,Z1140⟩,⟨(R u45 Z2089 45),(R (R Z5827 u103 103) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2853,Z6831,Z2853,Z2853⟩⟩,⟨⟨Z486,Z4318,Z486,Z486⟩,⟨Z1370,(R Z5350 u20 20),Z1370,Z1370⟩,⟨(R u60 Z2258 60),Z6102,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 Z3169 64),(R Z7116 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z578,(R Z4607 u120 120),Z578,Z578⟩,⟨(R u29 Z1503 29),(R Z5534 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2396 45),Z6382,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z5683 u103 103) u120 120),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6638,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3708,(R Z7507 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7523,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5001 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5701 u127 127),Z1833,Z1833⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6658,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4115,Z7755,(R u72 Z184 72)⟩,⟨Z1146,(R Z5188 u120 120),Z1146,Z1146⟩,⟨(R Z2133 u97 97),(R Z5839 u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2859,Z6843,Z2859,Z2859⟩⟩,⟨⟨Z496,Z4350,Z496,Z496⟩,⟨Z1381,(R (R Z5369 u20 20) u120 120),Z1381,Z1381⟩,⟨Z2275,(R Z6122 u88 88),Z2275,Z2275⟩,⟨Z3209,Z7159,Z3209,Z3209⟩⟩,⟨⟨Z585,(R (R Z4633 u103 103) u120 120),Z585,Z585⟩,⟨(R u29 Z1509 29),(R (R Z5547 u100 100) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6418,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z7377,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z7625,(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R Z5043 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1943,(R Z5739 u120 120),Z1943,Z1943⟩,⟨Z2731,Z6704,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z277 72),Z4155,Z7825,(R u72 Z277 72)⟩,⟨(R Z1196 u88 88),Z5242,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2173,Z5960,Z2173,Z2173⟩,⟨(R Z2994 u124 124),Z6875,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨Z1419,(R (R Z5408 u20 20) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7197 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4691 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5583 u120 120) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R Z6466 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3561,(R Z7418 u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z7665 u88 88),(R u65 Z69 65)⟩,⟨Z1030,(R Z5083 u20 20),Z1030,Z1030⟩,⟨Z1969,(R Z5772 u100 100),Z1969,Z1969⟩,⟨(R Z2782 u120 120),(R Z6764 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4203,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),(R Z5284 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R Z3051 u127 127),Z7029,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z544,Z4494,Z544,Z544⟩,⟨Z1456,(R Z5471 u100 100),Z1456,Z1456⟩,⟨(R u45 Z2330 45),Z6251,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z7266,Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z4920 u127 127),Z715,Z715⟩,⟨(R u64 Z1626 64),(R Z5627 u103 103),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2523 49),Z6512,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3596,(R Z7447 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4058 u20 20),Z7708,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1095,(R Z5147 u127 127),Z1095,Z1095⟩,⟨Z2036,(R Z5803 u120 120),Z2036,Z2036⟩,⟨(R (R Z2839 u103 103) u127 127),Z6798,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z5325 u20 20),Z1348,Z1348⟩,⟨Z2244,Z6058,Z2244,Z2244⟩,⟨(R u60 Z3068 60),(R Z7083 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z566,(R Z4551 u127 127),Z566,Z566⟩,⟨(R u93 Z1491 93),Z5516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R Z6334 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,Z7321,Z3455,Z3455⟩⟩,⟨⟨(R Z774 u80 80),(R Z4956 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1737,(R Z5663 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6604,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3674,(R Z7481 u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7544,(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z5014 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1837,(R Z5712 u100 100),Z1837,Z1837⟩,⟨(R u60 Z2645 60),Z6674,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4123,Z7764,(R u65 Z226 65)⟩,⟨Z1155,(R Z5194 u20 20),Z1155,Z1155⟩,⟨Z2150,(R (R Z5849 u120 120) u127 127),Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6856,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z500,Z4374,Z500,Z500⟩,⟨Z1394,(R (R Z5380 u20 20) u100 100),Z1394,Z1394⟩,⟨(R (R Z2293 u100 100) u124 124),Z6142,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 Z3266 64),(R Z7173 u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z591,(R (R Z4646 u103 103) u127 127),Z591,Z591⟩,⟨(R u93 Z1529 93),(R Z5555 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2454 64),Z6426,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3505,Z7385,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7641 u88 88),(R u1 Z41 1)⟩,⟨Z970,(R Z5052 u120 120),Z970,Z970⟩,⟨Z1948,(R Z5746 u127 127),Z1948,Z1948⟩,⟨Z2749,Z6743,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z287 72),Z4167,Z7835,(R u72 Z287 72)⟩,⟨Z1200,(R Z5248 u100 100),Z1200,Z1200⟩,⟨Z2177,(R Z5970 u80 80),Z2177,Z2177⟩,⟨Z2999,Z6895,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4446,Z522,Z522⟩,⟨(R u60 Z1426 60),(R (R (R Z5414 u20 20) u120 120) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z7207,Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4706 u127 127),Z618,Z618⟩,⟨(R u29 Z1569 29),(R Z5594 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R Z6474 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3568,(R (R Z7426 u80 80) u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7670 u88 88),Z88⟩,⟨(R Z1038 u88 88),Z5093,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1974,(R (R Z5778 u100 100) u127 127),Z1974,Z1974⟩,⟨(R Z2786 u120 120),Z6772,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4215 u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨(R u99 Z2217 99),Z6014,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3056 60),Z7055,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R Z4511 u127 127),Z548,Z548⟩,⟨(R Z1464 u124 124),Z5479,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2334 45),Z6272,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3378,Z7285,Z3378,Z3378⟩⟩,⟨⟨(R Z721 u80 80),(R Z4927 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5637 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z7462 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z4074,Z7716,Z141⟩,⟨Z1107,(R Z5155 u100 100),Z1107,Z1107⟩,⟨(R Z2053 u8 8),(R Z5812 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2845 64),(R Z6819 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z459,(R Z4278 u20 20),Z459,Z459⟩,⟨Z1356,(R Z5331 u20 20),Z1356,Z1356⟩,⟨Z2249,Z6078,Z2249,Z2249⟩,⟨(R u60 Z3072 60),Z7100,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z570,(R Z4583 u100 100),Z570,Z570⟩,⟨(R u93 Z1495 93),Z5523,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z6354 u88 88),Z2382,Z2382⟩,⟨Z3462,(R Z7335 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z783,(R Z4962 u120 120),Z783,Z783⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5668 u100 100) u120 120),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2576 49),Z6614,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3682,Z7493,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7567 u88 88),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5020 u100 100) u127 127),Z926,Z926⟩,⟨Z1871,Z5719,Z1871,Z1871⟩,⟨(R (R Z2678 u100 100) u124 124),Z6682,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z244,Z4131,Z7806,Z244⟩,⟨Z1165,(R (R Z5207 u20 20) u127 127),Z1165,Z1165⟩,⟨Z2157,(R Z5864 u120 120),Z2157,Z2157⟩,⟨(R u60 Z2958 60),Z6861,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z504,Z4414,Z504,Z504⟩,⟨Z1408,(R (R Z5389 u20 20) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6150,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7185,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u93 Z1533 93),(R (R Z5562 u103 103) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,Z6438,Z2472,Z2472⟩,⟨Z3538,Z7395,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7647 u88 88),(R u1 Z45 1)⟩,⟨Z986,(R Z5063 u100 100),Z986,Z986⟩,⟨Z1956,(R Z5754 u100 100),Z1956,Z1956⟩,⟨Z2757,(R Z6749 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4182,Z7846,Z300⟩,⟨Z1216,(R Z5264 u120 120),Z1216,Z1216⟩,⟨Z2184,(R Z5982 u88 88),Z2184,Z2184⟩,⟨Z3011,(R (R Z6934 u80 80) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z534,Z4462,Z534,Z534⟩,⟨Z1441,Z5434,Z1441,Z1441⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7224,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4718 u120 120) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5607 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z6482 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,(R (R Z7430 u80 80) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R Z7680 u88 88),(R u1 Z99 1)⟩,⟨Z1042,(R Z5117 u100 100),Z1042,Z1042⟩,⟨(R Z1998 u35 35),(R (R Z5784 u100 100) u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2801,(R Z6782 u80 80),Z2801,Z2801⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4231,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1327,(R Z5306 u127 127),Z1327,Z1327⟩,⟨Z2222,Z6024,Z2222,Z2222⟩,⟨(R u60 Z3060 60),(R Z7068 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4527,Z556,Z556⟩,⟨(R u29 Z1483 29),Z5492,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z6294 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,(R Z7297 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z745,(R Z4938 u20 20),Z745,Z745⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5646 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7470 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4090 u103 103),Z7728,(R Z165 u20 20)⟩,⟨Z1119,(R Z5164 u127 127),Z1119,Z1119⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z5821 u103 103),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u64 Z2849 64),(R Z6825 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z475,(R Z4306 u20 20),Z475,Z475⟩,⟨Z1360,(R (R Z5339 u20 20) u127 127),Z1360,Z1360⟩,⟨(R u60 Z2254 60),Z6088,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7112 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z574,(R Z4591 u103 103),Z574,Z574⟩,⟨(R u93 Z1499 93),(R Z5528 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6370,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3467,(R Z7341 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z790,(R Z4975 u120 120),Z790,Z790⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R Z5676 u120 120),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6630,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3689,(R Z7504 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,Z7592,(R u65 Z31 65)⟩,⟨Z933,(R (R Z5032 u103 103) u120 120),Z933,Z933⟩,⟨Z1924,(R (R Z5728 u103 103) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4142,Z7820,(R Z269 u8 8)⟩,⟨Z1174,(R Z5227 u103 103),Z1174,Z1174⟩,⟨Z2162,(R Z5907 u88 88),Z2162,Z2162⟩,⟨Z2979,Z6870,Z2979,Z2979⟩⟩,⟨⟨Z508,Z4422,Z508,Z508⟩,⟨Z1412,(R Z5401 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6178,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z606,(R Z4679 u120 120),Z606,Z606⟩,⟨Z1553,(R Z5576 u127 127),Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6454 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3545,(R Z7408 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7660 u88 88),(R u65 Z65 65)⟩,⟨Z1019,(R Z5072 u127 127),Z1019,Z1019⟩,⟨Z1963,(R (R Z5763 u100 100) u103 103),Z1963,Z1963⟩,⟨Z2769,Z6757,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),(R Z4190 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5275 u100 100),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2199,Z5998,Z2199,Z2199⟩,⟨(R (R Z3047 u124 124) u127 127),Z6954,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R Z4475 u100 100),Z539,Z539⟩,⟨Z1447,(R Z5464 u100 100),Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7235 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z682,Z4904,Z682,Z682⟩,⟨Z1606,(R (R Z5613 u100 100) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6488 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R Z7441 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7691,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z5134 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R (R Z5795 u103 103) u127 127),Z2030,Z2030⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6787 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4246,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1335,(R Z5313 u20 20),Z1335,Z1335⟩,⟨(R u99 Z2230 99),(R Z6042 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7077 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z561,(R Z4539 u120 120),Z561,Z561⟩,⟨(R u93 Z1487 93),(R Z5504 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R Z6318 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,(R Z7308 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z750,(R Z4947 u20 20),Z750,Z750⟩,⟨Z1723,(R Z5653 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3654,(R Z7475 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4102,Z7746,(R u72 Z173 72)⟩,⟨(R Z1142 u88 88),(R Z5179 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2854 64),Z6833,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z488,Z4322,Z488,Z488⟩,⟨Z1374,(R Z5357 u20 20),Z1374,Z1374⟩,⟨(R u60 Z2261 60),Z6106,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3183,Z7133,Z3183,Z3183⟩⟩,⟨⟨Z579,Z4615,Z579,Z579⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z6386,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,(R Z5689 u120 120),Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z6640,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3710,(R Z7508 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,Z7539,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5002 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R Z5703 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4118 u127 127),Z7757,(R Z191 u100 100)⟩,⟨(R Z1147 u88 88),(R (R Z5189 u120 120) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R u64 Z2860 64),Z6844,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z497,Z4362,Z497,Z497⟩,⟨Z1382,(R Z5371 u20 20),Z1382,Z1382⟩,⟨Z2281,Z6130,Z2281,Z2281⟩,⟨(R u64 Z3216 64),Z7163,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z588,(R (R Z4634 u103 103) u120 120),Z588,Z588⟩,⟨(R u29 Z1510 29),(R Z5549 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3500,Z7378,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R Z7635 u88 88),(R u1 Z38 1)⟩,⟨Z962,(R Z5046 u127 127),Z962,Z962⟩,⟨Z1945,(R Z5742 u127 127),Z1945,Z1945⟩,⟨Z2734,Z6734,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z284 72),(R Z4158 u103 103),Z7828,(R u72 Z284 72)⟩,⟨(R Z1197 u88 88),(R Z5243 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z5962,Z2174,Z2174⟩,⟨(R Z2995 u124 124),Z6876,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z513,(R Z4438 u103 103),Z513,Z513⟩,⟨(R u60 Z1420 60),(R Z5410 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6202,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4694 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5586 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),(R Z6468 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3563,(R Z7419 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7667 u88 88),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5084 u20 20) u120 120),Z1031,Z1031⟩,⟨Z1971,(R (R Z5773 u100 100) u127 127),Z1971,Z1971⟩,⟨(R Z2783 u120 120),Z6768,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4206,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1292 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2213 u35 35),Z6008,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7032,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z545,(R Z4499 u120 120),Z545,Z545⟩,⟨(R Z1461 u124 124),(R (R Z5472 u100 100) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2331 45),Z6254,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,Z7269,Z3372,Z3372⟩⟩,⟨⟨(R Z718 u80 80),(R Z4921 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1627,(R (R Z5628 u103 103) u120 120),Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6514,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R Z7448 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,Z7710,(R u65 Z128 65)⟩,⟨Z1096,(R Z5150 u100 100),Z1096,Z1096⟩,⟨Z2042,(R Z5806 u127 127),Z2042,Z2042⟩,⟨Z2841,Z6801,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5326 u20 20) u127 127),Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z6062,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7087,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z567,(R Z4555 u100 100),Z567,Z567⟩,⟨(R u93 Z1492 93),(R Z5517 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z6342 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,Z7327,Z3456,Z3456⟩⟩,⟨⟨Z778,Z4957,Z778,Z778⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5664 u100 100) u103 103),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u113 Z2557 113),Z6606,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R Z7484 u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7547,(R u65 Z21 65)⟩,⟨Z920,(R Z5016 u100 100),Z920,Z920⟩,⟨Z1838,(R (R Z5713 u100 100) u120 120),Z1838,Z1838⟩,⟨(R Z2651 u20 20),Z6676,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u20 20),Z7797,(R u65 Z227 65)⟩,⟨Z1158,(R Z5197 u20 20),Z1158,Z1158⟩,⟨Z2151,(R Z5856 u127 127),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z6857,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,Z4379,Z501,Z501⟩,⟨Z1395,(R (R (R Z5381 u20 20) u100 100) u127 127),Z1395,Z1395⟩,⟨(R (R Z2294 u100 100) u124 124),Z6144,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 Z3268 64),Z7177,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z593,(R (R Z4647 u103 103) u127 127),Z593,Z593⟩,⟨(R u93 Z1530 93),(R Z5558 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2455 64),Z6428,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3506,Z7389,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z7644 u88 88),(R u1 Z42 1)⟩,⟨Z979,(R (R Z5053 u120 120) u127 127),Z979,Z979⟩,⟨Z1950,(R Z5748 u120 120),Z1950,Z1950⟩,⟨Z2750,Z6744,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z288 72),Z4170,Z7838,(R u72 Z288 72)⟩,⟨Z1203,(R Z5254 u120 120),Z1203,Z1203⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u60 Z3005 60),(R Z6902 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z524,Z4450,Z524,Z524⟩,⟨(R u60 Z1429 60),(R (R Z5417 u20 20) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7210,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4707 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),(R Z5597 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z6478 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3569,(R (R Z7427 u80 80) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z7673 u88 88),(R u1 Z89 1)⟩,⟨Z1039,(R Z5098 u120 120),Z1039,Z1039⟩,⟨Z1975,(R (R Z5779 u100 100) u120 120),Z1975,Z1975⟩,⟨Z2795,Z6773,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z383 72),Z4218,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1321,(R Z5297 u127 127),Z1321,Z1321⟩,⟨Z2218,Z6016,Z2218,Z2218⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7061,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z550,(R Z4515 u100 100),Z550,Z550⟩,⟨(R Z1465 u124 124),(R Z5480 u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2335 45),Z6274,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,Z7288,Z3382,Z3382⟩⟩,⟨⟨Z722,(R Z4933 u120 120),Z722,Z722⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5639 u120 120),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R Z7466 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4079,Z7720,(R (R Z162 u8 8) u20 20)⟩,⟨Z1108,(R (R Z5156 u100 100) u127 127),Z1108,Z1108⟩,⟨(R Z2055 u8 8),(R (R Z5813 u120 120) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2846,(R Z6821 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z465,(R Z4290 u20 20),Z465,Z465⟩,⟨Z1357,(R (R Z5332 u20 20) u103 103),Z1357,Z1357⟩,⟨(R u60 Z2250 60),Z6080,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7102,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z571,(R (R Z4586 u100 100) u127 127),Z571,Z571⟩,⟨(R u93 Z1496 93),(R Z5524 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6356 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R Z7336 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z784,Z4964,Z784,Z784⟩,⟨(R Z1763 u97 97),(R Z5670 u100 100),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2577 49),Z6616,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3683,Z7496,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7570 u88 88),(R u65 Z26 65)⟩,⟨Z930,(R Z5025 u120 120),Z930,Z930⟩,⟨(R u45 Z1873 45),(R Z5721 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6683,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z247,Z4134,Z7810,Z247⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z2158,(R (R Z5865 u120 120) u127 127),Z2158,Z2158⟩,⟨(R u60 Z2959 60),Z6863,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4415,Z505,Z505⟩,⟨Z1409,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6154,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3272 64),(R Z7188 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z600,(R Z4670 u127 127),Z600,Z600⟩,⟨(R u93 Z1534 93),(R Z5568 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u128 128),Z6440,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3540,(R (R Z7399 u80 80) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z7648 u88 88),(R u65 Z62 65)⟩,⟨Z988,Z5064,Z988,Z988⟩,⟨Z1960,(R (R Z5757 u100 100) u120 120),Z1960,Z1960⟩,⟨Z2758,Z6753,Z2758,Z2758⟩⟩,⟨⟨Z314,Z4183,Z314,Z314⟩,⟨(R Z1223 u20 20),(R Z5267 u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨Z3018,(R Z6941 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z536,(R Z4466 u127 127),Z536,Z536⟩,⟨Z1442,(R Z5450 u120 120),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6222,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z7230 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4719 u120 120) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5608 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z6484 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R (R Z7431 u80 80) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R Z7683 u88 88),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z5120,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1999 u35 35),(R (R (R Z5785 u100 100) u120 120) u127 127),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2807,(R Z6783 u80 80),Z2807,Z2807⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4234,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1328,(R Z5308 u120 120),Z1328,Z1328⟩,⟨(R u99 Z2223 99),Z6030,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3061 60),(R Z7069 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨(R u93 Z1484 93),(R Z5495 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z6298 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3422,(R Z7300 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z746,(R Z4939 u20 20),Z746,Z746⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5648 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7471 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4094,Z7730,(R (R Z166 u8 8) u20 20)⟩,⟨Z1120,(R (R Z5168 u103 103) u120 120),Z1120,Z1120⟩,⟨Z2083,(R (R Z5822 u103 103) u127 127),Z2083,Z2083⟩,⟨Z2850,(R Z6826 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z478,(R (R Z4310 u20 20) u127 127),Z478,Z478⟩,⟨Z1368,(R Z5341 u20 20),Z1368,Z1368⟩,⟨(R u60 Z2256 60),Z6090,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7113 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z576,Z4595,Z576,Z576⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6374,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3471,Z7351,Z3471,Z3471⟩⟩,⟨⟨(R Z802 u8 8),(R Z4978 u127 127),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R Z5679 u127 127),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6632,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3691,(R Z7505 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3758,Z7613,(R (R u65 Z34 65) u97 97)⟩,⟨Z934,(R (R Z5035 u103 103) u127 127),Z934,Z934⟩,⟨Z1936,(R (R Z5731 u103 103) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6693,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4143,Z7821,(R Z270 u8 8)⟩,⟨Z1193,(R Z5231 u120 120),Z1193,Z1193⟩,⟨Z2164,Z5915,Z2164,Z2164⟩,⟨Z2990,Z6871,Z2990,Z2990⟩⟩,⟨⟨Z509,Z4427,Z509,Z509⟩,⟨Z1413,(R (R Z5404 u20 20) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z6182,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7192 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z607,Z4686,Z607,Z607⟩,⟨(R u29 Z1555 29),(R Z5577 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6456 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3546,(R Z7409 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7661 u88 88),(R u65 Z66 65)⟩,⟨Z1023,(R Z5073 u20 20),Z1023,Z1023⟩,⟨Z1965,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1965,Z1965⟩,⟨Z2778,Z6758,Z2778,Z2778⟩⟩,⟨⟨(R Z325 u8 8),Z4194,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6000,Z2205,Z2205⟩,⟨(R (R Z3048 u124 124) u127 127),Z6956,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R Z4482 u103 103),Z541,Z541⟩,⟨Z1450,(R Z5466 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7251,Z3352,Z3352⟩⟩,⟨⟨Z694,(R Z4905 u20 20),Z694,Z694⟩,⟨(R u64 Z1616 64),(R Z5615 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2519 113),Z6494,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R Z7442 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,Z7695,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R Z5138 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2031,(R Z5798 u120 120),Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6788 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4247,Z406,Z406⟩,⟨Z1343,(R Z5316 u20 20),Z1343,Z1343⟩,⟨(R u99 Z2235 99),Z6046,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7078 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z562,Z4546,Z562,Z562⟩,⟨(R u93 Z1488 93),(R (R Z5505 u120 120) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6326 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,Z7309,Z3451,Z3451⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4948 u20 20) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1727,Z5657,Z1727,Z1727⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3656,(R Z7476 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4106 u120 120),Z7748,(R u72 Z178 72)⟩,⟨(R Z1143 u88 88),(R Z5183 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2855 64),Z6840,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z489,(R Z4338 u103 103),Z489,Z489⟩,⟨Z1375,(R Z5358 u20 20),Z1375,Z1375⟩,⟨(R u60 Z2262 60),(R Z6110 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3205 u128 128),Z7152,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z580,(R Z4618 u127 127),Z580,Z580⟩,⟨(R u29 Z1506 29),(R Z5538 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z6390,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3493,Z7371,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4987 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z5691,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6648,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3712,(R Z7509 u88 88),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7540,(R u1 Z18 1)⟩,⟨Z883,(R Z5008 u120 120),Z883,Z883⟩,⟨Z1835,(R (R Z5704 u120 120) u127 127),Z1835,Z1835⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6664,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4119 u127 127),Z7759,(R u1 Z195 1)⟩,⟨Z1148,(R Z5192 u127 127),Z1148,Z1148⟩,⟨Z2144,(R Z5846 u127 127),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6845,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z498,(R Z4366 u127 127),Z498,Z498⟩,⟨Z1383,(R (R Z5372 u20 20) u127 127),Z1383,Z1383⟩,⟨(R Z2291 u124 124),Z6138,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩,⟨⟨Z589,(R (R Z4635 u103 103) u120 120),Z589,Z589⟩,⟨(R u93 Z1527 93),(R (R Z5550 u100 100) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2447 64),Z6422,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3501,Z7381,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R Z7637 u88 88),(R u1 Z39 1)⟩,⟨Z967,(R Z5047 u120 120),Z967,Z967⟩,⟨Z1946,(R Z5743 u120 120),Z1946,Z1946⟩,⟨Z2738,Z6735,Z2738,Z2738⟩⟩,⟨⟨(R u72 Z285 72),(R Z4159 u103 103),Z7830,(R u72 Z285 72)⟩,⟨(R Z1198 u88 88),Z5245,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,Z5966,Z2175,Z2175⟩,⟨(R Z2996 u124 124),Z6891,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z518,Z4442,Z518,Z518⟩,⟨(R u60 Z1423 60),(R (R Z5411 u20 20) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2315 109),Z6204,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R Z7200 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),(R Z4695 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),Z5587,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R Z6470 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R Z7421 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7668 u88 88),(R u65 Z71 65)⟩,⟨Z1035,(R Z5086 u20 20),Z1035,Z1035⟩,⟨Z1972,(R (R Z5775 u100 100) u120 120),Z1972,Z1972⟩,⟨(R Z2784 u120 120),Z6769,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4207,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2214 u35 35),Z6010,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3054 60),(R Z7038 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨(R Z1462 u124 124),(R Z5473 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),Z6264,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩,⟨⟨(R Z719 u80 80),Z4922,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5633,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,(R Z7449 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4066,Z7712,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1102,(R Z5152 u100 100),Z1102,Z1102⟩,⟨Z2044,(R Z5807 u120 120),Z2044,Z2044⟩,⟨(R u64 Z2842 64),Z6803,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4262 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z5329 u20 20),Z1353,Z1353⟩,⟨Z2246,Z6070,Z2246,Z2246⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7088,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z568,(R (R Z4559 u100 100) u103 103),Z568,Z568⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z6344 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3458,Z7330,Z3458,Z3458⟩⟩,⟨⟨Z780,Z4960,Z780,Z780⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z5666 u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2558 113),Z6608,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3679,(R Z7486 u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7558,(R u65 Z22 65)⟩,⟨Z923,(R (R Z5017 u100 100) u120 120),Z923,Z923⟩,⟨(R Z1839 u35 35),(R Z5715 u100 100),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6680,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4127 u20 20),Z7801,(R u65 Z232 65)⟩,⟨Z1160,(R (R Z5204 u20 20) u120 120),Z1160,Z1160⟩,⟨Z2154,(R Z5858 u120 120),Z2154,Z2154⟩,⟨(R u113 Z2933 113),Z6859,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4383 u100 100),Z502,Z502⟩,⟨Z1396,(R (R Z5386 u20 20) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7181,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z594,Z4654,Z594,Z594⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2457,Z6430,Z2457,Z2457⟩,⟨Z3527,Z7390,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z7645 u88 88),(R u1 Z43 1)⟩,⟨Z980,(R Z5056 u127 127),Z980,Z980⟩,⟨Z1951,(R (R Z5749 u120 120) u127 127),Z1951,Z1951⟩,⟨Z2754,Z6745,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z289 72),(R Z4174 u120 120),Z7840,(R u72 Z289 72)⟩,⟨Z1205,(R Z5258 u100 100),Z1205,Z1205⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨(R u60 Z3006 60),Z6912,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z531,(R Z4454 u120 120),Z531,Z531⟩,⟨(R u60 Z1432 60),Z5422,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6214,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7212,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4714 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),(R Z5604 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z6479 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,(R (R Z7428 u80 80) u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7674 u88 88),(R u1 Z90 1)⟩,⟨(R Z1040 u88 88),(R Z5101 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,(R Z5781 u100 100),Z1976,Z1976⟩,⟨Z2796,Z6774,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z386 72),Z4219,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1322,(R Z5302 u127 127),Z1322,Z1322⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7063,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z551,Z4519,Z551,Z551⟩,⟨(R u29 Z1472 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z6276,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,(R (R Z7295 u80 80) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z724,(R Z4936 u127 127),Z724,Z724⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5643 u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R Z7468 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4083 u100 100),Z7721,(R Z163 u8 8)⟩,⟨Z1111,(R Z5157 u103 103),Z1111,Z1111⟩,⟨(R Z2056 u8 8),(R Z5816 u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2847,(R Z6822 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z471,(R Z4294 u20 20),Z471,Z471⟩,⟨Z1358,(R Z5335 u20 20),Z1358,Z1358⟩,⟨Z2251,Z6082,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7108 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z572,(R (R Z4587 u100 100) u127 127),Z572,Z572⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,(R Z7337 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z787,(R Z4965 u127 127),Z787,Z787⟩,⟨(R u99 Z1811 99),(R (R Z5671 u100 100) u127 127),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u49 Z2579 49),Z6620,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3684,(R Z7501 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7571 u88 88),(R u65 Z28 65)⟩,⟨Z931,Z5027,Z931,Z931⟩,⟨(R u109 Z1906 109),(R Z5724 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6684,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z267,Z4138,Z7818,Z267⟩,⟨Z1170,(R Z5218 u120 120),Z1170,Z1170⟩,⟨Z2159,(R Z5868 u127 127),Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z6864,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z506,(R Z4418 u127 127),Z506,Z506⟩,⟨Z1410,(R (R (R Z5396 u20 20) u103 103) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2304 45),Z6156,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3273 64),(R Z7189 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z601,(R Z4671 u127 127),Z601,Z601⟩,⟨(R u93 Z1535 93),Z5570,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),Z6442,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3542,(R Z7403 u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7649 u88 88),(R u65 Z63 65)⟩,⟨Z1017,(R Z5069 u120 120),Z1017,Z1017⟩,⟨Z1961,(R Z5759 u100 100),Z1961,Z1961⟩,⟨Z2760,Z6754,Z2760,Z2760⟩⟩,⟨⟨Z317,(R Z4186 u127 127),Z317,Z317⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5269 u100 100) u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2187,Z5990,Z2187,Z2187⟩,⟨Z3045,(R Z6944 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z537,(R Z4467 u127 127),Z537,Z537⟩,⟨Z1444,Z5455,Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R Z6234 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R Z7232 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4730 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5610 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R Z6485 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,(R (R Z7432 u80 80) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R Z7685 u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R Z5123 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R (R Z5788 u100 100) u127 127),Z2001,Z2001⟩,⟨Z2810,(R Z6785 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4238 u120 120),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1330,(R (R Z5309 u120 120) u127 127),Z1330,Z1330⟩,⟨(R u99 Z2224 99),Z6034,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3062 60),(R (R Z7070 u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨(R u93 Z1485 93),(R Z5499 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z6302 u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,(R Z7302 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z747,(R Z4940 u20 20),Z747,Z747⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5649 u120 120) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6550,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3652,(R Z7472 u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4095,Z7741,(R (R Z167 u8 8) u20 20)⟩,⟨Z1131,(R Z5174 u120 120),Z1131,Z1131⟩,⟨(R u45 Z2084 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2851 64),Z6829,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z483,Z4314,Z483,Z483⟩,⟨Z1369,(R Z5345 u20 20),Z1369,Z1369⟩,⟨Z2257,Z6092,Z2257,Z2257⟩,⟨Z3158,(R Z7114 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z577,Z4599,Z577,Z577⟩,⟨(R u29 Z1502 29),(R Z5531 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6378,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,Z7354,Z3488,Z3488⟩⟩,⟨⟨(R Z803 u8 8),Z4979,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z5682 u103 103),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u113 Z2603 113),Z6634,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3707,(R Z7506 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z7614,Z35⟩,⟨(R Z957 u20 20),(R Z5038 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1937,(R Z5734 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6694,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4147,Z7823,(R u72 Z275 72)⟩,⟨Z1194,(R Z5234 u127 127),Z1194,Z1194⟩,⟨Z2165,Z5954,Z2165,Z2165⟩,⟨Z2991,Z6872,Z2991,Z2991⟩⟩,⟨⟨Z510,(R Z4430 u100 100),Z510,Z510⟩,⟨Z1416,(R Z5406 u20 20),Z1416,Z1416⟩,⟨(R u45 Z2308 45),(R Z6186 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3279 64),(R Z7195 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z611,Z4687,Z611,Z611⟩,⟨(R u29 Z1556 29),(R Z5580 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6462 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3547,(R (R Z7411 u80 80) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7662 u88 88),(R u65 Z67 65)⟩,⟨Z1024,(R Z5074 u20 20),Z1024,Z1024⟩,⟨Z1966,(R (R (R Z5767 u100 100) u103 103) u127 127),Z1966,Z1966⟩,⟨Z2780,Z6759,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z328 72),Z4198,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1278,(R Z5281 u120 120),Z1278,Z1278⟩,⟨(R Z2210 u35 35),Z6002,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3049 u124 124),(R Z6979 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z542,Z4487,Z542,Z542⟩,⟨Z1451,(R Z5468 u100 100),Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R Z6246 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,Z7254,Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4911 u100 100),Z695,Z695⟩,⟨Z1623,(R (R Z5616 u100 100) u127 127),Z1623,Z1623⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6496,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3593,(R Z7445 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4050,Z7705,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1083 93),Z5139,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2032,Z5800,Z2032,Z2032⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6791 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4250 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5318 u20 20),Z1345,Z1345⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u60 Z3066 60),(R Z7080 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z563,Z4547,Z563,Z563⟩,⟨(R u93 Z1489 93),(R Z5508 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z6328 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,Z7312,Z3452,Z3452⟩⟩,⟨⟨(R Z772 u80 80),(R Z4950 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1735,(R Z5659 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6562,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R Z7477 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4107 u120 120),Z7749,(R u72 Z179 72)⟩,⟨(R Z1144 u88 88),Z5185,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z5834 u103 103) u120 120) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2857 64),Z6841,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z491,Z4343,Z491,Z491⟩,⟨Z1377,(R (R Z5359 u20 20) u120 120),Z1377,Z1377⟩,⟨Z2269,Z6114,Z2269,Z2269⟩,⟨(R Z3207 u128 128),Z7153,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z582,(R Z4619 u127 127),Z582,Z582⟩,⟨(R u29 Z1507 29),(R Z5541 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R Z6402 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z7373,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z5694 u120 120),Z1831,Z1831⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6654,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3713,(R Z7510 u88 88),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25453 ok25453)
