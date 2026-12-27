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
private def s24153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 10625756967207314849808) (lf 1144013269854748702) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 17114325175) (lf 1062940781927301158) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926082057) (lf 138549404860446) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 1130531063107223622) (lf 128107132035209) (lf 128107132035209)) (lf 69826975260727)) (node (node (lf 44533509398543) (lf 9663922192) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308936883) (lf 1130511267736879112) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 8707691939896383438856) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 819738705199775878) (lf 138548666662936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11511056563710483300376) (lf 1098963530759962638) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709958095056) (lf 91270471270436) (lf 123709958095056) (lf 123709958095056)) (lf 3359035))) (node (node (node (lf 1597587) (lf 89619861585936) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 14362001438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1597507) (lf 1130517867491098672) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 114362497499206) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 11678277678) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 990906280788394124) (lf 1130534362313244752) (lf 990906280788394124) (lf 990906280788394124)) (lf 9372058511608756486326)) (node (node (lf 114910844559501) (lf 7822203192758487072784) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916265447573) (lf 698139315498287116) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 7674593209172499939340) (lf 1810643) (lf 1810643)) (lf 3195149)) (node (node (lf 84122774184073) (lf 10469310492) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 1044920335634071572) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 9076689887159191650340) (lf 1876131) (lf 1876131)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 89620398538776) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 12885426216) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369543813) (lf 1130512370469748792) (lf 15369543813) (lf 15369543813)) (lf 1135037413930598572)) (node (node (lf 86321394720901) (lf 1135023667417153620) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 138551351017536) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 1130533264412213352) (lf 6510223433) (lf 6510223433)) (lf 2089211)) (node (node (lf 46732801155093) (lf 123154966773776) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 1044920335097200652) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 8781442890692871716878) (lf 8389402717) (lf 8389402717)) (lf 3244321)) (node (node (lf 1946329101) (lf 7896071240443822080028) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 1044920335768289302) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 8707691956389057855526) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 963859940924637212) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128457) (lf 9298023798844391161900) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453641) (lf 16845930564) (lf 44535120453641) (lf 44535120453641)) (lf 2007157)) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (node (lf 91880723694654925561987088) (lf 138004682096667) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 64327135158293) (lf 7305649318299359805448) (lf 64327135158293) (lf 64327135158293)) (lf 115457138711704186634747998)) (node (node (lf 7822122132367603810436) (lf 1008889885857398808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 1130500273023090702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 134150351650836) (lf 794719) (lf 794719)) (lf 3457327)) (node (node (lf 6509813785) (lf 117653515862046) (lf 6509813785) (lf 6509813785)) (node (lf 16980091037) (lf 1107975678689460260) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 8707691961886615994416) (lf 7449944167) (lf 7449944167)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1144014369366392862) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 1098969578946330662) (lf 4362575921) (lf 4362575921)) (node (lf 9076870068535266164902) (lf 135252279214136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869319544422404) (lf 107215269134376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421238059478307651596) (lf 9371810779537410097204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1130534361642156102) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880279)) (node (node (lf 3288473613) (lf 819734300642836496) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9127026696) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 127552476479496) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 963870386017198214) (lf 783712100156686364) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719513) (lf 85221681659918) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101313232) (lf 6789194542823244169252) (lf 15101313232) (lf 15101313232)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1144052852273938462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 1130531061630828592) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 127557308317776) (lf 15906726059) (lf 15906726059))) (node (node (lf 80396297311661228071944203) (lf 12215148598) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060967) (lf 139650191573046) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472298741900) (lf 16846225512) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16443580601)) (node (node (lf 7674638247921714299016) (lf 9297942718657935556624) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322458773) (lf 747682759690207244) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 8781587004781436207116) (lf 1827027) (lf 1827027)) (lf 3162383)) (node (node (lf 828746454143238280) (lf 7895990175650529263644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 738675561106538518) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 130852890460196) (lf 1892515) (lf 1892515)) (lf 3490127))) (node (node (node (lf 11074183301) (lf 963859940656201752) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 14362001448) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 1044936279022436408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203773485231)) (node (node (lf 11611021453) (lf 15033983072) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 138551887888456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 1130534364192292972) (lf 15101206729) (lf 15101206729)) (lf 70926889558125)) (node (node (lf 99516071190675) (lf 702645106767003672) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1130534357749841932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 8707800029585975410702) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107765) (lf 85222218530838) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130533261996294212) (lf 57729259970569) (lf 57729259970569)) (lf 13724904574675183108148)) (node (node (lf 95667176464522) (lf 6420169578360718196752) (lf 95667176464522) (lf 95667176464522)) (node (lf 97318524526737) (lf 698136016694919176) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308438262509764628) (lf 738665114269679624) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1148555360443678942)) (node (node (lf 30238650343447) (lf 900803493189976088) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 1130511268139532302) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 6789194535126662774806) (lf 8523604055) (lf 8523604055)) (lf 3244337)) (node (node (lf 1946361873) (lf 810742494416699422) (lf 1946361873) (lf 1946361873)) (node (lf 4362592287) (lf 828753601303609382) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 107763951239216) (lf 7986864231) (lf 7986864231)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 1008911876090232862) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575985) (lf 91269868027942) (lf 8657575985) (lf 8657575985)) (node (lf 13282128667113555558440) (lf 108864805060676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499207) (lf 1335336) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 108862054072390) (lf 1663115) (lf 1663115)) (lf 17114783927)) (node (node (lf 79724190736521) (lf 9664004112) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 1044920334828765192) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 135249057988616) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 13745439023113) (lf 963856087935860764) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 792718756500865044) (lf 12953526453) (lf 12953526453)) (node (lf 827459) (lf 7305739405685070168100) (lf 827459) (lf 827459)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 819750793317302312) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 1130534360165761072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517228) (lf 134155988795496) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 9371846814931498893376) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 16846274670) (lf 5436399631) (lf 5436399631)) (lf 135256306679992)) (node (node (lf 1204243) (lf 9297978747454954586128) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 828747552983023628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 82472901722126) (lf 1728715) (lf 1728715)) (lf 3162391)) (node (node (lf 101165338624136) (lf 7822230220953321111580) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 828747553654112278) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 1044925282094219300) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 107212852936732) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 16912449576) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035937878814244998) (lf 1130534360702631992) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407344877742)) (node (node (lf 6346382602072256233604) (lf 17047249022) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 139652204838996) (lf 26941189365777) (lf 26941189365777)) (node (lf 123159329702032) (lf 1130538762373087342) (lf 123159329702032) (lf 123159329702032)) (lf 114852565098911132447113276)) (node (node (lf 99516339658901) (lf 7379400274593406222360) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 1130538755796418572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 1062927585975828494) (lf 1810645) (lf 1810645)) (lf 3211559)) (node (node (lf 2080563215) (lf 123155772080156) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 828752499644497956) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 105564055535646) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 100067235512366) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 1130537660042870852) (lf 128106595147973) (lf 128106595147973)) (lf 16980549861)) (node (node (lf 9346855575561) (lf 85771570872336) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318457409680) (lf 738675560167014408) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364884) (lf 8560036922513145774088) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9408965512754617893054)) (node (node (lf 47832446984211) (lf 98966247473176) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 1130517865209397262) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523603999) (lf 9002803823975835500566) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 6509797393) (lf 900815587817930782) (lf 6509797393) (lf 6509797393)) (node (lf 8523341879) (lf 891803996086911014) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 134152230699056) (lf 7986798631) (lf 7986798631)) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 13422362654) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 1130511270421233712) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257865) (lf 130855037943876) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027366541) (lf 1044949473161969744) (lf 14027366541) (lf 14027366541)) (lf 140204310421719)) (node (node (lf 114908697059465) (lf 94567664025616) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 1130534357481406472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 7674485122781442850828) (lf 778323) (lf 778323)) (lf 3326217)) (node (node (lf 1677893641) (lf 783712100156768284) (lf 1677893641) (lf 1677893641)) (node (lf 516123) (lf 1130512368053829652) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 8781478931584518651940) (lf 1892581) (lf 1892581)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 734172511369134104) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 12080021544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369576645) (lf 96767426166832) (lf 15369576645) (lf 15369576645)) (node (lf 15906726061) (lf 135255903092846) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321394720907) (lf 1144019869408149568) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221931) (lf 117660629778496) (lf 131403519221931) (lf 131403519221931)) (node (lf 12322848423588385046542) (lf 16510050422) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 9371810759746200797200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1130512367516958732) (lf 34638441930775) (lf 34638441930775)) (node (lf 1663131) (lf 8560027918612425900046) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1130512368188047382) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 8560081975002093977638) (lf 7315726437) (lf 7315726437)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 864780749122306076) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 95669054717996) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 1130512371275055172) (lf 44535120453701) (lf 44535120453701)) (lf 7986913395)) (node (node (lf 3154255887) (lf 6420151563962208682000) (lf 3154255887) (lf 3154255887)) (node (lf 35737416605737) (lf 138553498501216) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309215443) (lf 82472499068936) (lf 16309215443) (lf 16309215443)) (lf 1139548160517701820)) (node (node (lf 117110136316053) (lf 810731499300306968) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 738675560569667598) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810589) (lf 107762072190996) (lf 1810589) (lf 1810589)) (lf 3391789)) (node (node (lf 4362330141) (lf 95660598951966) (lf 4362330141) (lf 4362330141)) (node (lf 12685058205) (lf 11007123492) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 1044926381605847078) (lf 16443547845) (lf 16443547845)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 123156241842206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 116559910174766) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 1130517868967493702) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 26939175854089) (lf 819734300642754576) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1130500272620437512) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8560081958509419560968) (lf 1761367) (lf 1761367)) (lf 70926889394241)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638497305) (lf 1130531059349127182) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843297) (lf 10067378198) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 6510092313) (lf 1144009971319816222) (lf 6510092313) (lf 6510092313)) (node (lf 12953575607) (lf 11141341222) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 1071953476928258096) (lf 15638257863) (lf 15638257863)) (lf 3309943))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 303139) (lf 864791188308672542) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1130533259983028262) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 129754720993336) (lf 16577781959) (lf 16577781959))) (node (node (lf 79790579942186610048679940) (lf 94568939094056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 9297978767246163886132) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1062958374113345606) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826975031351)) (node (node (lf 1140957193) (lf 1134986279256309776) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 891797947497889800) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 107761266884616) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3260675)) (node (node (lf 963853893275631750) (lf 139648178307096) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288719541) (lf 1130537656418992142) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095056) (lf 8560036937906308562980) (lf 123709958095056) (lf 123709958095056)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 107212047630352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 15033171998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 11812429872) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 127556637229126) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803498022609030) (lf 12080930868) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349415) (lf 9371909859828724056118) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963874826322060) (lf 1098992668690514000) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16577896681)) (node (node (lf 114910844559497) (lf 7895990169053459496976) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973625493) (lf 1130484879725854732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 6789194529629104635916) (lf 1810635) (lf 1810635)) (lf 3244301)) (node (node (lf 101715094462613) (lf 1134992876326158364) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 1130531059751780372) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 114360215797796) (lf 1925351) (lf 1925351)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 107212584583192) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 963880277192015912) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 936849887965347896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999)) (node (node (lf 9731940485) (lf 14362632278) (lf 9731940485) (lf 9731940485)) (node (lf 7010555477762724118670) (lf 139650862661696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 1071984265065775208) (lf 5436416017) (lf 5436416017)) (lf 2056435)) (node (node (lf 46732801187861) (lf 138548129792016) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 1130531059214909452) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 8781478919489890746382) (lf 6510321693) (lf 6510321693)) (lf 3277089)) (node (node (lf 85837127663780156267462668) (lf 8265006121918684200988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1130531059885998102) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 828753599491670054) (lf 7315693605) (lf 7315693605)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 109962706092076) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 1044942876092203076) (lf 57729259986953) (lf 57729259986953)) (lf 68727329415253)) (node (node (lf 783705509597364358) (lf 702640708720492560) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 130852286586990) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327672045637) (lf 90169080578056) (lf 64327672045637) (lf 64327672045637)) (lf 115457138711704186634616894)) (node (node (lf 7822230218758660702340) (lf 10200793112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 828747553117241358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 135249863294996) (lf 8523620447) (lf 8523620447)) (lf 3506479)) (node (node (lf 4362330129) (lf 327710) (lf 4362330129) (lf 4362330129)) (node (lf 1564735) (lf 90170356400164) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 8781478938181588418608) (lf 7986815079) (lf 7986815079)) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 900825483422728222) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 1130537658029604902) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 12349079608) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209030) (lf 109962102112296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 109963242962996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 1130537660177088582) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880247)) (node (node (lf 44533509398541) (lf 864770297587630096) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 10402988040) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 129751499767816) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 963870385950048390) (lf 864776894657314844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 738675560972320788) (lf 12953526455) (lf 12953526455)) (node (lf 15101296848) (lf 96768029491236) (lf 15101296848) (lf 15101296848)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 783720896249823272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1062946279485440048) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 135253889826896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 963875884313002048) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 8265042170506912530496) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436432455) (lf 15838961772) (lf 5436432455) (lf 5436432455)) (lf 16510779624)) (node (node (lf 936845489248256140) (lf 98965710602256) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6936804533563976614036) (lf 1130494775330652172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 127552744914956) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 84122707067016) (lf 95667980976156) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 747682760361295894) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 134151425392676) (lf 1990891) (lf 1990891)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 15033172008) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 1130531062167699512) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463)) (node (node (lf 10537246853) (lf 16912769148) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 1130537662727225452) (lf 14027399313) (lf 14027399313)) (lf 70926889492541)) (node (node (lf 117108257235091) (lf 6420169582758764707864) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1098963530625744908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 127552879132686) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 990895282651873428) (lf 9298113862040845713436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 747687708499165220) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 8707800042780114944038) (lf 15906709733) (lf 15906709733)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1071964473856475204) (lf 57729796874249) (lf 57729796874249)) (lf 16980549875)) (node (node (lf 95667176464518) (lf 7084252365015470014480) (lf 95667176464518) (lf 95667176464518)) (node (lf 106114751783057) (lf 1130481580922486792) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704470204565) (lf 6494001586253917896712) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443678910)) (node (node (lf 47830836387863) (lf 10200875032) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 891797947900542990) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 96767089967126) (lf 6376054815) (lf 6376054815)) (lf 3309873)) (node (node (lf 4362313753) (lf 11543085086) (lf 4362313753) (lf 4362313753)) (node (lf 8523358271) (lf 1130504672680280102) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 108863462883376) (lf 7449927751) (lf 7449927751)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 12885426206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 828759098861748272) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282128667113555558440) (lf 114362363281476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187370119) (lf 548904) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 138550545711156) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 138001997889606) (lf 15772246155) (lf 15772246155)) (lf 16577781975)) (node (node (lf 97316511015053) (lf 6420241635954756255760) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987297813) (lf 1130531058946473992) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 9127854088) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 1677910025) (lf 1008892084880654364) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 1130500273425743892) (lf 12416622745) (lf 12416622745)) (node (lf 942183) (lf 101166076067876) (lf 942183) (lf 942183)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 10939924496) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 864786790262095912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 1130537658700693552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441399468076) (lf 134156257230956) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 116561118134336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 16375513115) (lf 7449747471) (lf 7449747471)) (lf 16510681272)) (node (node (lf 1543675923) (lf 7379562399781945344016) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1130504670935449612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 6125057700878335901710) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 1269787) (lf 7896017197248293535772) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 882790749182656534) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 1071946879858491428) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 1543577607) (lf 89620666974236) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 1107986673805738040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139654017663150)) (node (node (lf 1171471) (lf 5756068777307456864272) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 123159664394326) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 134150821511284) (lf 5839167571) (lf 5839167571)) (lf 1139548161054703836)) (node (node (lf 117108525703317) (lf 8264843990133075312664) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 698139315632504846) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 82473304375316) (lf 16980353237) (lf 16980353237)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 138548935098396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 882795697320525860) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 134151559610406) (lf 16443613413) (lf 16443613413)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 107215269134366) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 1107993270875504708) (lf 110514274869385) (lf 110514274869385)) (lf 16980549845)) (node (node (lf 1140973581) (lf 79167521800208) (lf 1140973581) (lf 1140973581)) (node (lf 864788446912544912) (lf 747682759421771784) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 8707610875103090622472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841377)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 10403037198) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321431) (lf 107762206408726) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 6510092317) (lf 963865983540641822) (lf 6510092317) (lf 6510092317)) (node (lf 4228243487) (lf 1130512369261789222) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 135251742343216) (lf 6912794663) (lf 6912794663)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 734170311808974864) (lf 1204363) (lf 1204363)) (node (lf 810742502000967812) (lf 14227767326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304816) (lf 891809493645049904) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241481) (lf 134153572876356) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 9371810780636921724982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906513037) (lf 1130531063778312272) (lf 15906513037) (lf 15906513037)) (lf 140204310421687)) (node (node (lf 114910844559503) (lf 6715398548333900709904) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593222676) (lf 1130537656016338952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 680011) (lf 639588121490604044) (lf 680011) (lf 680011)) (lf 3490059)) (node (node (lf 3825410069) (lf 810733698323644444) (lf 3825410069) (lf 3825410069)) (node (lf 417835) (lf 936833944576983060) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 107763145932836) (lf 1925349) (lf 1925349)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 878287699444989976) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 900819985864507432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495621) (lf 882806692436803640) (lf 13490495621) (lf 13490495621)) (node (lf 16980484325) (lf 15972958318) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 13423370312) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 9298122889031309770816) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054862) (lf 16846340214) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1040507)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 936833944040112140) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 8781388847497343172622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 1269907) (lf 9297978754052024352796) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 936833944711200790) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 792724802472640550) (lf 7852597349) (lf 7852597349)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 936856485035114564) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691)) (node (node (lf 3154370575) (lf 7084234350616960499728) (lf 3154370575) (lf 3154370575)) (node (lf 26941055115281) (lf 139653010145376) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 6125057697579801018376) (lf 14430134419) (lf 14430134419)) (lf 9335178535360133824700)) (node (node (lf 117110136348821) (lf 864774695634059288) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 747682759824424974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 108861583835156) (lf 16980353181) (lf 16980353181)) (lf 3440941)) (node (node (lf 6509813789) (lf 100059182333982) (lf 6509813789) (lf 6509813789)) (node (lf 16980091061) (lf 1044925283906158628) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 1071947979370119206) (lf 16443547813) (lf 16443547813)) (lf 3228009))) (node (node (node (lf 1122313) (lf 123158389325854) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 123156980039726) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 13288824902) (lf 128107132035269) (lf 128107132035269)) (lf 16443416757)) (node (node (lf 44531361898505) (lf 864770297587548176) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 828747552714588168) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 792708309798223880) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 100615582834823) (lf 109961363914776) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953443865) (lf 1062934733740933134) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321745) (lf 6494001601647080685604) (lf 6510321745) (lf 6510321745)) (lf 3178809)) (node (node (lf 6510092305) (lf 864790088797028382) (lf 6510092305) (lf 6510092305)) (node (lf 12953575599) (lf 16845684774) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 107764488110136) (lf 15638257831) (lf 15638257831)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 319523) (lf 963870381587218462) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 1071947981182058534) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16577781927) (lf 130854232637496) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760533807327459983364) (lf 107213926793256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90671650296583557193433100) (lf 105565196386356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936859236700815496) (lf 1130533262130511942) (lf 936859236700815496) (lf 936859236700815496)) (lf 113039213249465437307715638)) (node (node (lf 26939175837705) (lf 774698303698042896) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 1130512367248523272) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 108860778528776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293443)) (node (node (lf 963870386017198226) (lf 85764591566876) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107974297) (lf 1107970730014720014) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101313244) (lf 8707610890496253411364) (lf 15101313244) (lf 15101313244)) (lf 3440955))) (node (node (node (lf 1089541) (lf 89619861667856) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 16912449566) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 16845766704) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 135253218738246) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900803498022609028) (lf 13087703092) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34637904994343) (lf 123157516910646) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472298791052) (lf 1130537660848177232) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16577896633)) (node (node (lf 792713258540826760) (lf 8264925050528321617936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025317) (lf 698140415009931276) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413)) (lf 3260685)) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 1130533258775068692) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 127554355527716) (lf 1990887) (lf 1990887)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 13422362664) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 12349300792) (lf 1630279) (lf 1630279)) (lf 8523735147)) (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 9372081002112122585152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 1130534363923857512) (lf 6510223377) (lf 6510223377)) (lf 2056427)) (node (node (lf 83418980840614172431630340) (lf 139647641436176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 1062934733606715404) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 107761669537806) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 1071941933532561430) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130531062973005892) (lf 57729796874309) (lf 57729796874309)) (lf 68727329169461)) (node (node (lf 79174434898054) (lf 702640709391581200) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215908654132547092496) (lf 698134917183275016) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 8560027915313891016712) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186097745982)) (node (node (lf 7822230220957683957892) (lf 774702701744554008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 1130504671069667342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 9933160468) (lf 6510338079) (lf 6510338079)) (lf 3178801)) (node (node (lf 6509813777) (lf 139646432772126) (lf 6509813777) (lf 6509813777)) (node (lf 4362592311) (lf 792724804284579878) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 9002839867066505691184) (lf 7047274567) (lf 7047274567)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 954868679756480542) (lf 1466531) (lf 1466531)) (node (lf 70922862534705) (lf 1107976778201088038) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621353597059760200) (lf 1062950675720011832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79791760605869320014209028) (lf 123158389325864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125901) (lf 116560312827956) (lf 130303739125901) (lf 130303739125901)) (node (lf 614411) (lf 1107994370387132486) (lf 614411) (lf 614411)) (lf 17114783975)) (node (node (lf 3288473609) (lf 900799095143464976) (lf 3288473609) (lf 3288473609)) (node (lf 31339638464533) (lf 9127813128) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 130851011411976) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3482023)) (node (node (lf 1253401) (lf 900805692213149724) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 747682760227078164) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 8560081973902582349860) (lf 843877) (lf 843877)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 864785690750451752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1130533260654116912) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 13959692368) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 963877535526600768) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 109964048269376) (lf 61026049810471) (lf 61026049810471)) (node (lf 6376005703) (lf 16846258284) (lf 6376005703) (lf 6376005703)) (lf 135256306679992)) (node (node (lf 936845489248256136) (lf 8264961079325340647440) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002857885867424759972) (lf 792718755963994124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 135249326424076) (lf 2056415) (lf 2056415)) (lf 3260687)) (node (node (lf 101165338640532) (lf 9297942725255005323292) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564827) (lf 792718756635082774) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 135250937036836) (lf 1925315) (lf 1925315)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 1135030259721961512) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 1130533261190987832) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139654017663206)) (node (node (lf 11610988677) (lf 16913031292) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 117661971955796) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206673) (lf 1130537662861443182) (lf 15101206673) (lf 15101206673)) (lf 114852675792889672658288700)) (node (node (lf 117110136283283) (lf 6641530511643681980440) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1130537656284774412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 135249460641806) (lf 16980386013) (lf 16980386013)) (lf 3326245)) (node (node (lf 990895282651873420) (lf 117658213859356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 792723704772952100) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 10939072542) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023240) (lf 1130534361507938372) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16443662549)) (node (node (lf 95667109314694) (lf 7379400270195359711248) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766673) (lf 1130484879457419272) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 6789149491433807593480) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1148555360443547838)) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 1130512367651176462) (lf 31339772813337) (lf 31339772813337)) (node (lf 1040479) (lf 8707655918795945803798) (lf 1040479) (lf 1040479)) (lf 3375413)) (node (node (lf 6509797401) (lf 819750793317302302) (lf 6509797401) (lf 6509797401)) (node (lf 4228309039) (lf 882796796832153638) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 127555160834096) (lf 7449927719) (lf 7449927719)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135012667535654942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118384) (lf 1130504673351368752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621353597059530792) (lf 127556503011396) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 84122371432581) (lf 1597480) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 139650057355316) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415749) (lf 13959913552) (lf 14027415749) (lf 14027415749)) (lf 16577781943)) (node (node (lf 114908697059469) (lf 6715389541134645952528) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 1130533257969762312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553853078) (lf 1044909888931430408) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 3825410071) (lf 10469228572) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 882790749048438804) (lf 12953526425) (lf 12953526425)) (node (lf 843843) (lf 8560118002699601379364) (lf 843843) (lf 843843)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652258) (lf 900815587817930792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940565910645915652) (lf 1107982275759226928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 135255768875116) (lf 16980484331) (lf 16980484331))) (node (node (lf 80999653353768227677749252) (lf 13087801408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 9298113881832055013440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 16375832692) (lf 7449698375) (lf 7449698375)) (lf 16376463544)) (node (node (lf 10134659219) (lf 8265006115321614434320) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 882790748511567884) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 7305649321597894688782) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 1130511268676403222) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 6789194543922755797030) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 107212853018652) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 1144052852273938472) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 101163660148763) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654017630382)) (node (node (lf 25840603766799) (lf 684626310210977808) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189333009) (lf 138552827412566) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (lf 1139548161054703804)) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 698140415144149006) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 96766955749396) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 2080612377) (lf 139648446742556) (lf 2080612377) (lf 2080612377)) (node (lf 16980123837) (lf 891802896575283236) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 135251071254566) (lf 15906676933) (lf 15906676933)) (lf 3195235))) (node (node (node (lf 13355901063) (lf 117658683621406) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1130538759554515012) (lf 128107132035271) (lf 128107132035271)) (lf 16980549813)) (node (node (lf 26939175854093) (lf 774698303697960976) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995960976) (lf 1130494775062216712) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002017000365523092) (lf 747672313524437000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70927023841345)) (node (node (lf 84022336846697872777953286) (lf 7379562404179991855128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542185) (lf 16845488142) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114603743) (lf 108861718052886) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 4362280977) (lf 1008901980485435422) (lf 4362280977) (lf 4362280977)) (node (lf 8523341871) (lf 936839992360697894) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 11812208688) (lf 16040927463) (lf 16040927463)) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049378) (lf 1135023662652096542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624272048) (lf 1130512369932877872) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108541542600) (lf 135253084520516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 684626317392527492) (lf 864786796906020910) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 1130533262801600592) (lf 15906414733) (lf 15906414733)) (lf 140204310323415)) (node (node (lf 97316510998665) (lf 7084333429808762830864) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973740197) (lf 1130538755527983112) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 6051207673089068548108) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522827)) (node (node (lf 31337759285257) (lf 864776894657396764) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 10403086356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 108862657576996) (lf 1990885) (lf 1990885)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 89620398456856) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 963870381587218472) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369674949) (lf 1130511270958104632) (lf 15369674949) (lf 15369674949)) (node (lf 139104127590573) (lf 16375611508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 14228414548) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221927) (lf 123158187999296) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407022094) (lf 1269888) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1007723)) (node (node (lf 15944596496403) (lf 116557896908816) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 10403020812) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 9002749776382260445198) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 1269899) (lf 7379562406379015110684) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 10403102742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 101166210285606) (lf 7047258181) (lf 7047258181)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 954852741669879836) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 100067101294636) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 1130517868833275972) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275)) (node (node (lf 81604190059559036492267526) (lf 7379382255796850196496) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 139654889193596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 117110136283269) (lf 900803493189894168) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1130494775464869902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 127553281785876) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 2080579601) (lf 105557411561502) (lf 2080579601) (lf 2080579601)) (node (lf 12684992669) (lf 1062939682415673380) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845)) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 1335326) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 16845946950) (lf 114912455598217) (lf 114912455598217)) (lf 9298262528114529304756)) (node (node (lf 3288473615) (lf 900799095143383056) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 1130504670667014152) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 101164197019656) (lf 65427317907527) (lf 65427317907527)) (lf 3187075)) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 1071941932995690510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8657838161) (lf 6789149506826970382372) (lf 8657838161) (lf 8657838161)) (lf 3211577)) (node (node (lf 10625612833327407104016) (lf 12080021534) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 17114341567) (lf 1044926383417786406) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 108863999754296) (lf 16577847527) (lf 16577847527)) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 12214255646) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1130534359494672422) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 134152767569976) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 95668450738216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 9298023803242437673012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560226109437932765320) (lf 1071965573368102982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114783987)) (node (node (lf 44531361882121) (lf 783705503087001616) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 936833943771676680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 114358336749576) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 774704900767727644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 1130538755930636302) (lf 12416639157) (lf 12416639157)) (node (lf 123709958095056) (lf 747687706687225892) (lf 123709958095056) (lf 123709958095056)) (lf 3473723))) (node (node (node (lf 872488965) (lf 107212047712272) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 17046683678) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1044931880975925296) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 13288603718) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970471896088716) (lf 15570526312) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16577798329)) (node (node (lf 936828446616682632) (lf 95667175669776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 738675560435449868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 108861046964236) (lf 1810587) (lf 1810587)) (lf 3293453)) (node (node (lf 101715094446217) (lf 6715398554930970476572) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 1071941933398343700) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 129753378816036) (lf 1892547) (lf 1892547)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839069255) (lf 16845832248) (lf 5839069255) (lf 5839069255)) (lf 8523735087)) (node (node (lf 10537279629) (lf 15033720928) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959783715651726) (lf 123158724870216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513262256791027728) (lf 1108013062084804712) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2072701)) (node (node (lf 86321931657363) (lf 9372080975723843518480) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 1071941932861472780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 108861181181966) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 846763051944411276) (lf 109961632350236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1130534358420930582) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 108862791794726) (lf 7852564517) (lf 7852564517)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1062957274601717828) (lf 44535120437257) (lf 44535120437257)) (lf 13724936101522781798452)) (node (node (lf 783705509597364358) (lf 6346382602065745772560) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783085) (lf 1130480481410842632) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 8707601867903835865096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 783709901133512728) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 882790748645785614) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 6493992586751244533782) (lf 778327) (lf 778327)) (lf 3211569)) (node (node (lf 6510092319) (lf 783720896249823262) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 1130500274633703462) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 828759097049808944) (lf 7047274535) (lf 7047274535)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 963875879145439262) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 1130538757541249062) (lf 8657575993) (lf 8657575993)) (node (lf 1621353597059760168) (lf 1071957874974769208) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84122371432583) (lf 327715) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915728511141) (lf 117659824472116) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925323) (lf 1130538759688732742) (lf 1925323) (lf 1925323)) (lf 17114783959)) (node (node (lf 44533509398537) (lf 963849490866176016) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 16845438984) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 134149546344456) (lf 999917328870719638) (lf 999917328870719638)) (lf 3547567)) (node (node (lf 1677910037) (lf 954848888546902044) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 1130494775867523092) (lf 106115288703129) (lf 106115288703129)) (node (lf 876645) (lf 792723702961012772) (lf 876645) (lf 876645)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 900814488306286632) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734143692805) (lf 1071953478740197424) (lf 46734143692805) (lf 46734143692805)) (node (lf 1639370194860933164) (lf 8781713142954398154832) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 9298059838636526469184) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747527) (lf 15973179502) (lf 7449747527) (lf 7449747527)) (lf 16510779576)) (node (node (lf 936845489248239752) (lf 100065222246416) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759956) (lf 1130500272888872972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 9396289548) (lf 1826971) (lf 1826971)) (lf 3277077)) (node (node (lf 101165338640520) (lf 6715425576528734748700) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056383) (lf 1130500273559961622) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 11006902308) (lf 1925283) (lf 1925283)) (lf 3375445))) (node (node (node (lf 1105927) (lf 89620666892316) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1144037459110920232) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 1071957876786708536) (lf 963880284776317062) (lf 963880284776317062)) (lf 1144045712696983726)) (node (node (lf 11611119757) (lf 17046986878) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622125) (lf 123159530176596) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 1108016360619688046) (lf 123709085524113) (lf 123709085524113)) (lf 114852675792889672121417788)) (node (node (lf 86321931657349) (lf 7084252369413516525592) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1107970729880502284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 8781695092272004923406) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 9371909845535072895004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 828752501791981604) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 13086556190) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 7896026214343152943150) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1098986071620747332) (lf 114912455614661) (lf 114912455614661)) (lf 16443662517)) (node (node (lf 1187857) (lf 8264843985735028801552) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 1130485978969063432) (lf 105564995961004) (lf 105564995961004)) (node (lf 990909030104334484) (lf 91268592222216) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148555359906676926)) (node (node (lf 30238650327059) (lf 95667712540696) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 936833944174329870) (lf 35737953558569) (lf 35737953558569)) (node (lf 778271) (lf 8781442895090918227990) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 4362313745) (lf 864786790262095902) (lf 4362313745) (lf 4362313745)) (node (lf 4228309023) (lf 1130511269750145062) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 129754184122416) (lf 7986798663) (lf 7986798663)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1144019866924613662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 882802294390292528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621353596925313064) (lf 129755526299716) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 110510650499205) (lf 783720904101576748) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 9372080995515052818484) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513093) (lf 16846028880) (lf 15906513093) (lf 15906513093)) (lf 16577650871)) (node (node (lf 97316511015049) (lf 7084324422609508073488) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337380) (lf 1071941932593037320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1071931486695702536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 31337759301641) (lf 774704900767809564) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 891797948303196180) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 8707691955289546227748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 1144003925214478352) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 11677319208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295834821) (lf 1130538758212337712) (lf 14295834821) (lf 14295834821)) (node (lf 139104127639725) (lf 15838740588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652990688889487364) (lf 1135012670153392192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 9371900858127027437632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 16846323828) (lf 7449665551) (lf 7449665551)) (lf 2056315)) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 891797947766325260) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056395) (lf 90169483231246) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 253979) (lf 9371756723147742019612) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 891797948437413910) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 96768163708966) (lf 1876069) (lf 1876069)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 7084333445201925619756) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 891820488761327684) (lf 1646665) (lf 1646665)) (lf 1144045712696983726)) (node (node (lf 2080514063) (lf 684626310882066448) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 139652339056726) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 81372987424776) (lf 14295916691) (lf 14295916691)) (lf 1139548161054572732)) (node (node (lf 117108257235077) (lf 783709901133430808) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 1130485979371716622) (lf 135802505322647) (lf 135802505322647)) (node (lf 2072797) (lf 101165002326036) (lf 2072797) (lf 2072797)) (lf 3375405)) (node (node (lf 2080612369) (lf 94560953106462) (lf 2080612369) (lf 2080612369)) (node (lf 12685058221) (lf 1130512369127571492) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 11141120038) (lf 15906676901) (lf 15906676901)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 117660831105054) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 9371846805035894243374) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 936857584546742342) (lf 114912455614601) (lf 114912455614601)) (lf 16443547861)) (node (node (lf 1140973577) (lf 783705503086919696) (lf 1140973577) (lf 1140973577)) (node (lf 105564995944592) (lf 792718755695558664) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653250196) (lf 96766150443016) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70927023611969)) (node (node (lf 100615582834835) (lf 8265006119719660945432) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 1044920335231418382) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 127553416003606) (lf 17114587351) (lf 17114587351)) (lf 3424567)) (node (node (lf 6509764625) (lf 11677319198) (lf 6509764625) (lf 6509764625)) (node (lf 8523341855) (lf 1130517866820010022) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1062946277673500720) (lf 16577798375) (lf 16577798375)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 878287698908119056) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1144030862041055262) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115490054320) (lf 936845489918836784) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925227) (lf 13154385988) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 900815593925050414) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 9371846809433940754486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298791108) (lf 1071971070926241872) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140204310192311)) (node (node (lf 114908697043081) (lf 7379481334988652527632) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447589) (lf 698136016963354636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 6789140486433576091660) (lf 1827037) (lf 1827037)) (lf 3178765)) (node (node (lf 3825410057) (lf 963856087935942684) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 16845537300) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 8560181053094384680996) (lf 1876163) (lf 1876163)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 107212584501272) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 12214255656) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295801989) (lf 891813891691561016) (lf 14295801989) (lf 14295801989)) (node (lf 16980484269) (lf 1071986462277091436) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246859) (lf 14228676692) (lf 10537246859) (lf 10537246859)) (node (lf 131403519221903) (lf 9298167925027583557696) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 2056320) (lf 1712209) (lf 1712209)) (lf 2072827)) (node (node (lf 46731190542357) (lf 117657408552976) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 16845471756) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 738668412804562958) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 16845553686) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 8560118003799113007142) (lf 7047258149) (lf 7047258149)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 954870333855924252) (lf 2617434119) (lf 2617434119)) (node (lf 57728186064937) (lf 105564659515436) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874311) (lf 13154607172) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056519836713138)) (node (node (lf 96216999387275) (lf 8264825971336519286800) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416572945) (lf 137997836312584) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158341) (lf 6789140484234552836104) (lf 64327135158341) (lf 64327135158341)) (lf 70927023792239)) (node (node (lf 6641530511650192507012) (lf 963853888912605208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 792718756098211854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 130851816718356) (lf 6510338135) (lf 6510338135)) (lf 3408175)) (node (node (lf 4362330137) (lf 109955994943518) (lf 4362330137) (lf 4362330137)) (node (lf 16980091053) (lf 1071946881670430756) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 8560118009296671146032) (lf 1892455) (lf 1892455)) (lf 3342697))) (node (node (node (lf 40134926016521) (lf 1597470) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 139649654702126) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1044943975603830854) (lf 128106595131529) (lf 128106595131529)) (lf 2023543)) (node (node (lf 5435957263) (lf 1008885487810887696) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 882790748243132424) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 8560117987306438590472) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617518104) (lf 1130534357884059662) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12987084341976450695248) (lf 7305658340891777351716) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3277113)) (node (node (lf 10625756948515482959888) (lf 1135006070465789982) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12819292335) (lf 1130531060959739942) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 114361557975096) (lf 16040911047) (lf 16040911047)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p24153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e422b8e9e8a1710a403a850b08a53d5e2a884f088a310a403584509eab17d430e47e38ffe1f8a7a9c5c509ca19a27a8c24b067a1dec04547298ffa1ca27a7c2810b823cfa771cee305c505d601e80a0800b00140ba4781901e1e041ce4f2d840a091c7964f4d8b5619427a5c2090f693d2634b836089ef068405044f389e6148427b4f478d2e144a221c42708853d162aa81c89e87166c32843b187620b0a771cee30e9d1cc63fe87309e830cec116408b840a022a79fc6210c5d3cf62d385a900453cee15080e69e4f10941a28f1f1e623c9c3d14f3982fe06ba3fcc6270fab193434385b48b2f1ffc3ea85968d0b17bc2128f1f09fe1e8c34287c90ff108e610482388e0f1c1c3cd44558d2e1152780c797010917c6055811301cd02361028055011717c47804001811600040464f3786a608e279ac423005a10ca776c6270ca11e5e77687969e6707140b24f31840a17cc1164f2f8bf63ada77bc205032e0cec77b808a9e5b0a9c1154f2b854203b2794c7bd0f413c9e3e487549e473c8c3064f258a56127a791c7c90fb93b86154822a8a2b10a42398ee08a27144c29485149e4301dc74d47d3884e1f4a527c345149d3c7e2f784ff08911c5e78a80570fba02241b1c7c90e2d0d861b083a906c500d61018034949f08145274f1d854203aa78dc205067a09341168ee50c291cae10282a7045603743a987f70e553c6600680090301293e2f3805f04591136214844c866701c4228433186660e841984a4d8ae6160a3dac0770f6906260c486f90dee29520c4ca4d0dea293a0c2c189002a061275ac6911d693c5e103804504353c562f286129e27099c15b4f118bba088a787cf0f108a078c41e4f0f83ba07d44384f0987fe0d6a764c1350305393e15b86bb1c9d1f7e3c687de8427080c018828304253b1e763897f03ca258a763c1dd03ee288a0f4cec903d225540eb8962903320644bc81dd142520660fa81e312c5162e7638f088b13162c28f85888f1720641ce87930f153c361a58f0b90261dde3fd87769e133c244a981d712c13c260ee81e913253c1e7838f0903f607944ad4f099e0e25840f189769e0f07740fb81f5142107360dc81cc8e031c040fd81f703e2253a3f8c7ff0fe13c1605580e484d7082c13580229e07235446981db11bd3c0619e822c9dff005c2da4efd884a018c22447f38fda1fca77dc3a5076e0a6a77cc2090c0216d277bc22d1deb194c3884ef38256028a778c06502553bbe04387478e8e3bb63ff87129dd71f6c3b4c7f70ed13ba63088ee784563b9632987d69dc71ff43b247b38ff61eca770c04108853b7e49b88f103b2240232ec5b50d86197429d4ed99db23b2276ec9d11282075c51143e787ce104a218c42308613b6e3fe879e9477149c29c84a0937b0cf451d498d8406084a4a8c9bd131a077c4a84ed983de07a44bc4ed78586194276acba10332063c588806717813b4e21185bd08ca10c201ac30d0b7e00d410a477b86fa1d3c3fe877a9da304d40b0469f8d8215dc34f86ec9d9f15d43774ecd8a7e15fa377c6c107fa1bba765c70b0e753b264aa81dd13293b1e0fb8ec583e207944a44ec3957a2b6c37a8ad88e031c044a981ef12ed1c060f481f513851b662ab86d8883f1afc36b86d90cb6174c2da441d840e00fc2ed83250441029620f839f0839028e052800901451bfe00387010dfd3b0640687ca9d7f0b9c7374ebd88061bc275dc5d10c393ae62df82129d6f08241a882389d6b10043754eb3841217ec11b4eb18bc21852757c67b0d611df6751877c9d5b1ff43eb46f18d821bc23bfc7ed0efd3aae2138207009a008a754c4d50a753a9e238874c8feb3a9c30947078e0e1fd25becb7f16fa14ea753cea30fb13a963e4879a9d471ffc3a34ea188ea1d362fc8e9e8e131c243a640af837a02ba227c429089d3a7e21484509d3b181c1624e9b88523a6a386ce7f16bd12e625c870d0e793a6e30384509d33181411c423b841208ea722c54f1c893a5e1ee81ca9d2b052c0ab8022839715540e54e9388521152748c4290c0e1152743c1b91d0d3a3e104860704753a361e9841a9d171e64391c7f70e453a160dc8e848e5f1fb439747e58fee1f92744c6bf0db11ef63ff87968f6b181c11c47a7901e1ed2386c70d0f4d1d6640287588f731f443de470b8e161ee23bcc7bd0fa21de273ec1b91cf93a1e2ac8e8587a60732741c79b0f921d2a723c5591c8d39f62ad8e7c8dd71b043754e818f2e1ffc3ec4e7f837a039273ec3e1039939ee31386409cf31dc43fd88069cef09a41624e758b4a16ac3264e738b32166c3264e71901a2002737c3d1082939b61c78e489cd70ec41644e69841608341de4e678e9e1ff43ca4e6587460b2272ac6b91ca9398e032809f0016039239ac8050e69398672d84128edf20143b7450589a6141272fc2fd1cbb09a41eb83bc9cb7200c3c74e5987b205447214e579276078c50c4e558a8e1b32729c15903611f4e2ec84428cab1d14329c7fd0e9d03ae32985a30ca903a6074801301d51e4640c84130e1f1c3c3c846fd8dfa1f4c2cb4e4f9c9e1b92728c2b71c9f20543b0c7ef0ec11d76407875c9c9b04d40114803900a200a39bc80f0e6d392e40b873f8fa21cfa406c80f101939261e784149c8f06e40678e4587ba07320e5c1b902a6072a721c1b90395390631583b70a75) (q (ReplayFast.packedGroup 6 0x3ecc0828eee826f04dc183440984ea0b82054c48d01521c0c3d5851d073a12ec2bd840904013fbe01581051dde3f627f6c10300013fae15b87610e393e362f38f8c9e2b021c1b187dd1e293fa62ba86ec9fcf01c475645c589ca17124b0c06f12c13f962f3861285131e043ab82889e9b16947a64fe3808a087a7f0c5db04393f7e23586149f9b17747e64fc980923f227eec00904413cce0218f32800b074400243298092176c19482209fb7021c1b187dd1e453f662df8fb29faf0fe47364fd5810e3e0e1b18f829fa716fc7e54fd1805a02223fac5bf0bc21fd47d947df8fbe3d8e01380511ec53f3e19282209f9b01342214fcb8fbe021a770c2b109511f4e02587d28bdb17b47704fc98ba23f1e19182209f870c3c7e1474d80ea1d327e2c5c908613ee62fc8fb89f7f17b401380f11f7d3f0e2e382149f8311ec30e477d891e18aa1bec77d06f93efe1588fbd810e3eee77a822a9f7311d41994fb78bf218727dac607046d3ece018827d13193ec601b830d04293ebe2ed82209dd70b8c77586149f5b147c28847318b323a7a393c17902711c7e03381a5014116462e8821e83fb0744053827d006201641018133038202d438f87250e4e1ca437d87430e9603742c881fd05a62632002c0590e521cc400280dc9f5714a42c148e78382239a7d4c67b09e53e9e033809e9f4b0c3401a877d0701397e11c82370442397c10f4fa38bba08827d0c3d1082a0eac14f4f9f808211f404f4f9d8bba087a7cdc291043d3e6603381a501393e5e01f821a9f2b3a8c3ec860e9f2701ac23c809e947b0d9c1b0833b14793e460a883d91f1f15647214f8d8b7e184a254c5e7049e08aa251c4a30a4612a279dc5f300c6194c79d822a92c30b044b046298cd616d2146c389082902b6146862901591f363c287cc9f170bf41954f7b8c0a08da139c3cf065902b605682729e8317d47764e8b8b82029c0198281016e3a2c2184d379a6e3d047bd4f899cea1a827a0cf891a6d017e02f8f409f1301ac6d184b31d2617fc6d44f878fb218327c2c54909dd3e0e3ee8614948716ec30949df80663b4a2e2c5c5086525a64b48a4302d6277a7c0c2a704553dfe1e98e429c8339046ca8d7d0492362230bc06912ed185630b858d0c293dee7bd8da29efb01a404f4f7b896236723e9c4eb0fa53dce035844e8fff01ac3ff4f6b8bf618727b2c491015d2f5e5ea8bd70a751c1638287549ea3172c30e4f2d9e4616f401b87d90f7a10ca793c05b054e179c1154f238b7a184278fc6b50cb61aca78dc5bb0c2d3bde7398f549dd302e40114ee78a9e072275cc4b1095e34ea720ce411b1a09146c14e41849a097c6bd4977857a2586300823692a716e4307472f8afa3b0a003c72f000d203e4bb896103b2254a402c60708a51ffe2fc84528e57016c39547fd8bce3c6a38bc4630e2d1fee1258ef68fef179c77447ef8b723d923f6c5e71dcd1f862f38f228117179c04547d180aa3d42342c0610d091f3e3628e408f9300ec7b947c780ca3daa3e2c0511e591f0e0318f268f83109478f479384063ae2368c6b90da1085e1018216842b080c10a41c3836a070a21ac4230869074e0db81d2845308141144449884a1122115c20504551b9e35d86e68dc71aec37146e18d761b82366c6b90d991b3e35c86ce8dcb1aec37240a98f2602a23c3c7d10f0d1c0e3e887028f531f443e7478d8fa21ea238cc78d0e311c163e487048f471f243d147278f921c9a312c7ef0c491e963f787a48ee31fec3b84785900a1e1238dc8050e351e2640787888ee7203c3b947438fda1d0a3d6c7f70f591d063fb87408e431ffc39046fb8ffa1bea312c7e10c4914763e3851c8f7f1f0c28e47898f7e14723c3c7c50a391e163e0851c873b1e241ce47838f0a0e7238ec78707391c6e3c1839c81531c7405447038e3602a2003c703000d1bee37d80068e0b1c140034f798b5619027a2c1b91e893cc60318f30866710a41994f11840e3c42109c5c304251b6635f86d8806b096401a4ebf87f63afa75bc0731d6d3dde2fd8eba9c8b06e47224139837604e232fc6c30cbd09ce10582728dd31b0437446ed8d821bb211bc209046d08d61048234838f06e40e341c9837207220e7c1b9039d088e10382228443081c110421d840e087210fc207043d08ce10482328c571b1431546d78d7e1b5a36ac6bf0da91b4e35f86d288a710a42294307841a0c1a10dc20704351b6e35f86da9cab0f3472a4e9980e63a62285c6030a153cbe0398f2e8d3f100434f4e8f80ee3a3a7bac4d50a193dce08e809c9ee3196c350422d8bce0814772822c9edf01a410482bb046d3db62398e9e9ed7045c04e44558852115200dc01b01a13ba61248ee89d5b17fc74f474f8bca1d3c7568f149cbb0bd472e82f69cbf0ffc72f4f698c0219327b3c0691e6d3d9612f86109e8309347a0479f8a4214323a7c205084a1d3c3cf822d08920cd427c81869dcf09241028eb105523b9a791c2490c293ba610282a91dd11e6e791879a811709340458ee59dca184a74cc20906b23a621a9c20906a6181411a4f3784123cda3d8c8050f6110ce21184329e8308142f38f409ec703c404347b584121ed2770c2051dc11ed61a887b49e5b179c7964f618b7a3d7e2f086109e6f181479b47df8e321f7c3084f5d8fbe1c620bac1a702e93d6e77a80829eb3) (ReplayFast.packedGroup 6 0x2d1a84dc5390376149c0de8eab094d2f7615580ed163d2d165ee909b16892f7613e828117b93f067e082ab054e30127e0c5390a5e149c29a8b5b05522df2615c1bd01d9226e1d283b7053e14e40dd8527037a226c6158b2d21522f3414184a5094e109c011820917ca16a42d0888304863f0461350a9874a0edc14f8b7aa14b2fb41538b6696f706ec0de90a491372dec1d283b7053e06ec0de889b04fe0a048528b269daf0edc1d68ed69f7b06f40768e7f054203bc7de50a79dea021a852c21f040e167c011489b874a0edc14f81bb037a226444d8022a14706ec0de90a191062214011509d990611fc795cf2b047a094c5794f2b9796091c5784c83990609541248bca99072f6c11e8bfc98cf22640114c01823239fa5bdc1bb037a2d145bd8023040e2f7413e83a5076e0a7c44c4b7b874a0edc14f909d18022d140de84270852319c64180330be6018c7958bdd04fa172411e898d16f61d12795c59f043d2dee3298f8104563cac5bd509f8232038a84ec5390376149c0de82090046109c253509b84fe2c9a84cc0ef1cfd212e0fd884aa12f0c9410e4fa984160824161415d82ba3ea284ace7d0086271a469c1f303f2234a849c26701b20b44848c3f50c8e393a72bc84b143323ac0ed88fa909707c40f2898a907b20f40f3884a91db0f8436b416982d2286472b88eca08f156c82349c78ab6271a476c8ed1559423e0a88330863739e418d45ab8ba619042d5867ca11b176c11150558ab64152845c40321131a3c2bb86ec9e8b054c7a2506187b2418272bc1691cae2ab2843c4d30f1142160a984ee9caf282c72b50838a9e3ffa840c17d035d41fe2a78e58a0ab05444e34f8f818e39f24e3c3e11c851d6e1f08e7d09361b6215bc0db0c8e0ada0fac0c7039105a60fa8a1902d2271c1e9875a9d0f0ff483649c79d0e07d450c81690eb71d6c4e381d70b12133449d4e518c8e39443734e8783ea28640b4875b1d0a24cc80f905520ed298e0c581ae8eb741fc1e98395014a298c3ad80b11d0d1d6e7c7813b02a22b1c0f28a45151642041e282670eb5420649d82eb14e91d6e1658211050a1d6c3b8908305f64202841c31506d642067d98a9c97a32f4438e507f958e076c4e3507d8c0a08d283dc151036141e6052907787f60bc2810c3d50a9a408436b5075807a027a839c3d51f6541c61fd904f872a413a4bdc57107ee1a0c4bd506f8a9e40ca836c3cf071e1062835c06f046541168228806a0d31dc418b506787fa1062832c5770ddd418e1fd82eb082941860a881c6a0bf175c10f504987f6412282ac93302421622829c0db1a81392e1e7841892f705cc3738e4b03a51d5e3c08757050d05a652281f520aa298c1e9816905960b3420d83fb14e905a650c897b03c2077482a83d3203624ec56384cd153a40242a7858707de05a453a855d04ce089c06d9052a0bb0e4420c505b80e608ca82ad05512f541662eb821ca0ab415450c50578d221bb282ac1d5138d409e113871d87de06dc3c1871d0eee1d8481350538566074c39f8762a0a30f4c80d504f87a61062826c5db0bae1b6a825c0c71d0d41261758e6ca08f0f847444277873609dc18b50138cca404a822c7b309cd410e1178f08a0830fac37143e786ea0f9a146c3f9051940fe1e486650d9907d60fa8a1884d70f7406281c7028e053c7fb8523011e008c1359025022e02ba81ec4cd0a96160a81dc52b094940e625085d58baa110a476c1e7158d07d60fa81e711da2b1a81bc713010923b60fa81e303b240dc72388eca06f40a44e341f583ea2ab281ac15909e102f62a780bca06715d42c240bd9c8a390c02180bd028e008a809c3c920261b32818c7770e7540be3008234a05b01bc163502987ba40a226bc4d7027140ae1208db8a053153c7fb5025818a4092813c34703a20aca812c1c7053e0a6c0a7902292a315bc4a850238bae0882810c3fd0aea106435286eca03f0e5420c50079cfa156c14a8e889ff70f4417390069f1313542874aab818a39f21a4c227069107d60fa8e471556075c4e34aab872a0294176893a941713342c449758a9a3ffa499c395014907d60fa897a91fb20243d4857e83eb06340ef81d503c223f449981f492bb04ac097829b00ca3fea499cac71266271a4a8c0db03a507d64a881f50a9e2aaa499c0c51d0923f60ee893a91bb17f47c441f5a03e25447fb81f512ea282c0ee893283eb07d40f181df11b907d64ae81f511f9407e1e883dd12a3254480f81eb03b2257280fc97503aa282a80ec2fb044e1c743b082b48f171aec34182fb0f15406e1fc838b083140661ea9008a02f180c22650158c8e1b9225cc56f02e6111c25c81d2a02739e418c501187560a720adc15b1c85403e1c880a4a01b19d436b47878f0e205a805c6730dad1e2e3c586e6a0130bac803c3fb083540161fd82c6a00715b4223868309a614027bfc54f1efd400634186e29ffb15247fe852909d93ffe2b985849ffb15242c24ffb807e02823dcc7b9102d3fe66a581d11aed3fde06281cc9c9307046ac438387f20e0c7244ff58092086a7f9c5d104393a162a78e849fe3153c0e64fb387f20e2420c4ec98b923eca726c1a11d911ffe46c80db11a91eae2e88747807e087a381c4790ffd0df67e1830f06f915ee02880f9010514760ce8fb10e8e000225dc06d1c9912362f9822a860f))) (q (ReplayFast.packedGroup 6 0x42e664f846718d542de33586d6a16704944834eb386663acc65350ab84ba312284dcc0517e23f2e25b8b5a98570b146154f3d804e00b459a4eb398462c2c08687d50096125c5858f3d076e0eb47598fcb058d3ace3ea8c23216630ac7594f3d89963ab479e4fef859e246279ecc231e7a0edc1d682c71d67249c7598fc09fb317145ce4fcb9f721a640b44f95858e08da756c4cb1cfd2bfe1d283b30bf63fcc5bd82390cea01241c3832e8fab012c31387d515fe172c32085f5074a14bc1d685270c9a1b5c35186ec95ff0ccc65347d586661f5465347f58bea19323eac5f50096189c29783ad168a17d40258627074a0edc14d85d7037a06ec7558527076614d435386a309da1f54110832f02c219340d7868f0d22062a3eac5f5040e00443ea469998be117463d433380961a6419987f5092e115c7568aff1d3b11a462f4aff9606116c57f47f596161fd434c4b07960e11a42358c5a960f2c1c2328afe8feb11ac64a43338d32115c61187f51d3a118c59e8f95195e0ccc1308bd916e609f47ec8fcb21593e5613085390a5e149c29a8bd7190e16fc7ec85e11f293a763fa8c2315ca2c5c57885e10b7e09547ca8fd88feb1a6458581bd03763aac22b8c2304c211a42318c570fea0cce1db83ad037a03b474e83328feb31ac1db83ad058e2d9c1558a368d33308c0dd81bd161609847f787f51d562cf401381050d32426c85585e500ae021c1b187dd216e42e47b084b716cd42e67918c6aa16f39fc2658168a1371a645858c230fea2cf40de81bb1d56081c1308429004601245ce909b195e3d8462f50b580a22dca855c105004e06f40dd8eab04c2321c62b8f610b7a1f643ee87bd06c610cc7f6808709ba063402a805302c22fc45db8b9703020674855469980961fd485a86270bae081c29783ad18f610a42ff85b51d26193434c86eca16b2c2c6118b3d020a009c13080571fa91fd66118b0b0fea2cf27f7cb3d0a72149c0de81bb1fde42be75584a09fdf308c58587f597b209847f787f500aa01446578bf90f9e2dca854c10f020a2cea84dc7dd06c606647f64f3d81f2041458f4f15825e39fa745c0630fed2d16376864c908f09547ec483f8876008a0b0c1bb037201240b0483b837220ec41f81d9108d22be1218bcc8f6b0d440c587b50a19226e2f18612898f076c26347df90f20764457476b837606f479e46878d0e1bb23a8c4b716bd08ee11d8c1a8db70edc1d681bd0bea17ec16280ec8b87120430e423b983e12c45af404b8096308a0fec109031e07f2025c04b1955020e02981910105012e44d85c300962c2a07ac0a701ea02da025c04b167904f602b81bd01da0b0459480e5848e17cc7de404b81ca226c01281050db62d1411d8057009604f45bb8c2b05420b045fe82470be608ac7de875108ba3a8c6318213009a2f6a09ec0570b7209842318f148097015c212810505020094053876b0fbe318c026804b17b62e84101825304261d143a4874b0df61c8c1b180b5027a020a3efc10508ba3a2a3b5c5b904c2118c2f287de8477009484d8105050231fc13090a90e261d443b382e305421dac0258b9718562dac793857b17e206440ce860104762edc855c351187d42a62dc8539037614bc2938535037a1ef4751821317ae3aac62b84690861426e29c85270bfe3a7c23784a6968b14e429384a48db7149c1d28b450db60a041db829f196a32f43648a68968b0a041d283b7053e0eb43548417188a2d1465e4bdd98f6118464a4b45881a297a473c797010d1f3e0de82c101d903962938539113614bc29a87cf076e0eb447382c501ca2f74129826104ba2d1425350998f6a3cdc7a7c5111d212d160078011076614d40268bdb168a2f3a5eec0e5076e0eb447382c50a4e14bc29c85350f9e226c0078011076642bc3b5842d17ba09541288b1115f62d162fd85cf1e6e16d4354865e8ed714e429384a68b8714e429390a881cb0edc1d688e7058e0a8444d81bd0b860394012876b1e9e2b94020803f166a2d1459385c105c626347e5cea30ecd3d3e14082e30ece1f8c7518f4f04262f765ee804d00822bc25eecaff007e2f4a3b5c5390a4e42aa2e1c3b7075a239c16282c70542226c012909b168a1dac2e1898d0e921da417183b7075a426416340e581de03925c5c3511e311dae01285390a5e149c29a8b45164e2f7c0828fcb05c61d9c3b587e306c63d3c5e9804b17162e9c7f6808308ae015c85a4ba7837606340ce8191179e2ea41a8818091cf426c85788e715d20e941db829f11362e9c5a28bdc85cb1da420582e4a16b0ccc5eb4fcb8bbe181c2fd8bd517b6015c2dc84631f952f760de8a2b055603b45ac4ae995e23cac13082370bf62f6a473d0af2136239c795825304aa08dc2fd8b1091cf2f7485783a5076e0a7c44d909b174e2d140de82130e921da485688e701da2ba2473cbdd074a0edc14f889b21362e9c5a282130e921f943b490ad1e9e42bc0de88e701da2d9a473c105168a226c02581bd01da0e941db829f03722d4c09288e6a16730ac0924bdda15e0e941db829f1136426c5d38b45164e2b941298bdca16301542f64bdd874a0edc14f81bd17ba28aa84fc1bd213d42be29385392152226a856c2ab01ea0b8a5d3cb450a72149c5ef8ba721572c5c854c041094d2e9e29c81b90a4e094c4cb90a9174e012c25350a98382) (q (ReplayFast.packedGroup 6 0x431477c868b06bd02ce02580b3165a040c0798af700ca2d7a059c10d021203f45728065163d012e0258333092e02ca40fc1b9103e208c0ec882e9107395c49a484382d2209662f8ca708b631ea183c59f0b42008a09ecbdf096e2d62059ca59145e0ccc09e8c23076e0e94183820704120a6c6418883108602cc13e8c0104122ca41d68fa9163e0a9c44340b38372214c2d48207164e02cc41284cb1d3e2dec4454307827a277c01f8bd9027a277c1d283b7007e0a6c58b8905007a308c183827d16410c1e58b83a5076e04f44ef803f0536308c0dc8307167924160dc89d7132e07540eb8965012a2412183c27d060d2c5e09e89df007e2964611825517b1277e517813d184606ec0dc81bd0046167c44a89df013a2c5c16f8b3510b6075c4394b17813a208c0dc881f0b3e076459a882e93bf296461181bd0376008c44a859f085228bc199813d0996092412f876b014205a44ef8221172e116c5f68b1718752e5e5f88b17187d277e12a89df16f7116c5ea4b358ed60e941d68e6d051a088411c8c82962f0e1411c4a59994e28be199813d1846012c1db83a5075a172c240861d0bea17ec3b582c5007e427c14d8fc1146e0edc1d682c514b20e941d682d9083629ca0b0c4dd027e05845cd489f896231fa199c5390a4e04f41998209113d277e631825517a522c601f8b7a9087210c59a485f8bf63d4241dc38d02fe1a5c1af474b8e96217c0f5883a90bf1d2c43987d583b622c23a5c1b910a2219c0f3885a8db700f40d643338666221419987d5074a0edc864829b027a308c36d8c831476217c3a58b1690bf11cc7f34841837221023a5c5390a5e149c29a8b3704fa2f5a36dc6db06670e941db90c905360ccc09e8c2300960eb4161885f145e3f047a08c83160609f458888470e963a9458b89df21492c5e02090a296232ddc1538bfc96072f2c1538b58945f308c42f83ad076e0b0c3ea83a521920a6c09e8a2f0b52225c13e8bd51eda28ea517c13d0a72149c44fc4a1111306ec0de84270082008a42fc3ad076e0b0c3ea90c9027a308c59b8b29163e2c9c11e82a7085206ec0de885f110e008a42fc5390a4e010425047d5866622243ea83b7111214e442f83a521920a6c199813d1846149c25083ad076e0b0c51781bb037a01043b580230b5e227c3288fc095d312c45ac489f913e42744434a2f837606f422c883f00821dac01185af0ca23f0444b827d1d71222642f90c9066604f461185390a4e1b6c25081bb037a0104011888902d2320c73f81b901362106420885303aa21b2444c45f194d1b6e025813d0b961b6c51d847f0c3922161db83ad1855217e29c8527084e1282421c27d17a520fe2588b668fab12c458f443b840e00fc011433397ea2cec09e8c23037606e42938535037a0ccc124823d048a32646d18c43040e3aac01f8fc9083a008c62d8b9b194613d427281c110bd0cce09e804b037606e41d681bd0666081c2eb803f0046088442a886f03aa07644218e6d11110cce59d813d18460edc0dd83a5037a0a6c6d1827d214206e401e8b9b060f07044cb420f83b20b8209ec3b7075a06f47598ea7027a31dc3ea8c9f041e0b1407684b716dd083e6118eb306663a9c18385fb0faa0edc1d682371e2a0b1a072cc5700ae12bc2588c6b16ce189c2fa8651058203945f6413d9d6614e40dd8527037a04f410790af15e1083e09e8ea71606083c2578b16841f0e941db820f05362b94611827d00960ccc7598ea7060e172c0dd81bd0bea28ec213861d0876319a09eceb31d4e2f746118eb321520ccc7538307037606f441f8b37027a091c1298b2916222c9a09ecc23037606f44428b271d563cf42578b47096204f458f488580ae012c2e583b7074a083c015829b010e1c4c3de8fc5166a12bc5a386270c82432c59484b10be63ef458f483f9d662ba46118b9704a60e941db820f053606ec0de8883110a28bc41f8a3a972f308c75983331d4e0c1c0258539076e0e9429785270a6a2f8414d8bd7004e172c2578bdf0c4e190451d90cb172d2f8675990c896233aac2428f7695d3009c6118eb306663a9c18385390376149c0de827d15d21c4476d8b11215e14e429785270a6a2f5c5e78057172e3cbc79b8ba90f822f825cbc0571e564332588cc2304fa09d40138eb300960ccc75383070b9609745cb8b11095e43245ef86270c8228ec86590cd979612c42f98fbd16b1432e21383a50a4e42dc77c50c98a7206ec29381bd215d2c4613e85390376149c0de8b10972f3acc75385390376149c0de8057162342bc5ea4ae9984609f413a8eb321520ccc753830715d2015c02a805317e22f545db8b7b1e5e012461f8b9704ba06740004ae9984609f40138eb321520ccc7538307010e0214123825d15d22fc45ea8c3f1e5e3f245db8191172d2ba6611824704fa06ec0de84af09622c447558bcb17be2ba41608b5896233acc51d43078a7206ec29381bd16820c1c13e90c8860f2d045888c9918fe42a429c81bb0a4e06f418390c9a15e2f6a183c05708c2009c0de8253095e021c1838cc30e26163439080f516ee3ef407682c117f93a9e1998ea7194d431e335865ea18b082485f50c398be119c64a4ea79d6614e42938ea7094143063538510a17f172c1d985350c4e16d435486a70cbd42f60438ef50bd942ee5fa846717d93d6e02a8f5b0bd9) (ReplayFast.packedGroup 6 0x10ec14a4831837220c443281d710f1227e04f816900822092397c7c90e5e20f673f87c78222045c025472f8f9205840d283b70a5e0eb441e889f115e026c04c876b12461cbc35383950dda0bd432682c88e5f248c3b585270a5e160c29a850f076e06e41d683b3037a0b0c025865101a218fc3538365031e1bc41ca87c717ea1cbc60848af915e02543b58f50915f172c1db83ad013e00ec0258f5505920e5417a489f8b960edc1d6848118ce187402585f5072a048c16482f4907b1f240b0883d01320a5475387ff009520f60b081a50a5e14d428787c9037606f40b48825092e3aac4ae8d368f930584049816902c20694049806500d201ac3e48009034e149c29a8b27104a227c2ea841d09e11f2629785350a1e0eb41d9882f0d4e0d940c7909b0f8f31ec29785390a4e14d41aa8ccf16fa0d1427f81d114090d5625b8b72831f2d543e38bb682c305840c7835500ca01a4035806717562eb45aa8bb704921f221aac18f02c206ec025803b01421dac3ff883d177a060c0c08355066520f611d8eb717522eb412a8bc08fff0a64458418f8e962f640c7816100ca01a4035806716aa2eac5db82430f932f0441787c7896e2f120c7c161031e1f1c3e487ff06a225723ffc52f0a6a2f041218a7717551f260dd852f0a6a06045e0824317563cdc7a585168f8f06ec0c18bc104862eac30b8bc51d222edc3e4823305761f1a3e4c20911122ecc30b8bc5176e116c0b487c91ede1f1a3e4cbb7178a06f43b58231012e038c3e3c4b716a9063e0dd86a7031e060c5de474b807e3a9a0c7c52f0a6a0ccc0c7850c866714bc29a84790a19063e2e58fb682c3058401e852f0a4e0ccc2c2858b031e2e722c5c1b90b163c0a199c161001200ec02580410a72149c09184a0852b3acc5fc41619296058419987c7052a02843e4809d0ed61ffc0de81bb0a4e1d2c011852f10791d2e29785270b061d2a183c1bb037a0c1a41ec58310791ffe0b3852f0a6a0bac11b87ff147611cc2878d371dda22bc57289de924706ec0de85ad0b5e008a3ffc5390a4e11fc25042958ffe14bc19987c7129601ac034816102ce0edc1d685270a6a227c41782c90a1e160c1788bf9052a2c8459d8b6f193e03cc4914b21876e0eb403482c900d606e42c58b21096228ba590cb6b190e248e1588922913f227c45789df09622f545f849df96ee090c5ad489f8a5e14e429385351b462ba45eb47ff80d601a419987c702c2252c29c852f0a4e14d404887ff113e368c5eb8bdb08be05a244fc8af02d22c8444f824308be2fc24aecca704862fe2457cbf5048632623ffc3a50a5e0eb429385cb105e1a9c30e86f10d52168c36b864105da149c2978583192a1cbc65e433382c2252c3ff81611296059c2978535014202741998111115e08ec23c850f17f234dc11e8c22915f1dac1db81bb0a5e0eb40de82091e6e08dc01182c70b5a2d123ffc1670a5e14d4032806900d608ec41786a70a2e34dc3ff823d17ea2b945ad47ff983e2b945af423b9906309c4578be482c3252c1db83ad0bae10741108ea7043e0c8c14c80b30096019403482c302c208ec490895d0ffe3ae40c78b9092bb3bc402549238ffe23dc0b589229243277c5af48e98bfa194211dc5270a6a11fc27885d482c30a64025806500d60eb41db8069058602cc191841d0372149c29a84f50476318c417895d1f820244474892111b22c7c0b04c638476012c03283ad076e01a416180b313be318c04887ff1d733b540c782491719318e02580651de508ee025806500d608ea4aec3b7074a2574051494b892e3ae408f812300960244034806b18c6175c11083231295318e1d285271df6318c2e5861d0d52168c36b864098c7320c0b48c2717ca318c22d8bd492973ae408f8123009601a408c83ad076e0b0c0dc8bf9173a308c5b98b3d054e07040c7894a9d73028c04e848100d22fe47598ea7194e09246114eb397b2090c6534bd598fe090c5ea4c6397a6090c6314ea78526417a72bc5db1f9d15ee1508653045505be0b787108453091c1538197067615ec77a822899470b241784c67823e30e601d809e985706ec0de820900ee008a583c5c900723bbc4c6472985762c1a21dc1bb037a10ea37dc07306a208ca2cac32309e105be10287290ca608ac11480dd0b2a05bc37d4c01848211ac2f38fd297c300240764b07837a01bc07649d7960e3f6c62d48838372275c4414b9b983e327c2f68bf48d9f151c1e686ce972f30e41238c1096f730bc1238c04966b309c2318c1a964f125c035882496432ddc22f8b6a963f2b945174b17837606f40b480970136008c41ec1b9107a216441c81f910c920f641e8845908a0754438483d83d620f257bc0771f692b962598ab18962321a54fc077213129de79b8510945f14e429785270a6a2dbc5be84af16d5265e0dc8883145e265a52cc24716b630142598bf4945f307c2be8c38932f265c47749df96ee09245ad49d7932e238c0f388ee932f07cc0ec88fe910706e4441496592ca2f941308bfc92cb091c1278c26920b29dc55882d317ca089c54f488b91e614e41db852f075a149c29a82c7120e036c5af8b6f16fa3f04257807716d5221e12e8be8905f005c00c85f5217d208e1548ee30bd905161ad8245067628c2003c00702891a2e2ff8eec821b0a0417141098c4e18041d683b30b96)))) (q (q (ReplayFast.packedGroup 6 0x149c29a8619072213c42ea8b970d321b7c482407981fe042402580090b9608840718b0b0a5e0eb429a8511040620bc3768f51070e0e4411d8b7b172e1b7c03c807117f2091c1a28c1b09fe2a8a03ccb0b0166012c297852700f211d42c0812914b2265a11dc3b7075a01bc16382348407172c07f810900960024110801901c62c2c10383b7075a0ecc29a835f02c201bc11a82c70c4e16d4337865e82c305844438be482c3091c1258c128213011441840ff852a2f641298c2281fb0edc1d68353205a3cda078ccab01e20a5407f80fd17f209045ec40fd875a03f4084864301fe172c1db8ea705260124022819b043a080c0b0839105ee0bbc164811b1475080e2e58293043a080c2d186750c81080e1498ea70012066c02283b7075a3d4451d84cb1d5a328a07ec0ff01c61a9c07e86a31d4e01240b041098a5e0eb465786270bea2d1207fc0ff195e17ec4bb82bd003201cc084823481ff217c39480ff1d4e01140cd8a3b08ea2dcc25b8c7a81ff17ec394829501fe1a9c101807708aa3d2a101c5390a5e149c29a833281ff217c39485390a5e149c29a80ff16b20c1c5ac84750966368a07fc52f0bf6217c39482950a6a095c07f842900ee3d2c23a8e93185614440bf8b8b16c612cc62140ff852a095c39480ff1e5e08ea07fcc7b052a1ca442f845704ae08ec35480ff096e2e145c48b5517021b7c32c868481ff17ec3948295066a3d2c11c823500120af475380ff040610ec5c284b7191910ee14a85fb066a08d415e823900123a9c07f82030a5e14d47a587290a72149c35383338476095c5ac8307896e2f5a11dcb63096e30fa101cbdf199e095c3538c4e81ff1ca429783350bf608d415e823900123a9c42f84570b960eb433f86f1195e17ec19a823900e6013c00c8f4b04761b7c3408bc90bd219fc19f8c91084a1f043d080ff0bf608241d985350d52197c5f18cd30b6a080c2e3861f0b2d08ee29785350a1e0c1c11d8c7a860f2d5425b8bb6847713fc56b419b809a3a9a0b0c0e3074a0ecc07e832f05263fca078ccab01c603c45858ca7049e2fe2078ccab0336175c1498161212e3a9c0268049004a0114071823b0e522c2c5de80f116e50aee3f9866881e301446538c5f167a2e7465a8e9d01e206447808fd88337038c0cd8b0a852b038c585419b8336329a11dc1bb0a5e14d40398e990f69066e12d8bd882c3038c5858ca704c6311207ec0fd15e22bcc11f8afa827b1c1c7a9412b83262c9207ec0fd04ae092c5e540fd97d209045e740e381c605a407e885f041201a44448e9b104903f65fc80fd02560b2c11f88b081c704ac07e874b01c62fe411f8bd881c704ac297852701c610a423b8c2b0b0600f404b80990b16066c5ce40e381fa185c034845702561d2c0b0823b052a038c09e42958a5e149c09187fe827b14bc2938883027a12042c1416182c20e941d6841881c706f415d80e2827b04f412c8b7718fe12dc661413d8a7214bc2938535027a2f5a11dc069041206ec0dc81bd1db2210c04c80228257058462240ff896e2d8a07ec161076e0eb4199830700ca01a4161812b011e03fc5d88c1316c62fa407e81d1054e23da07fc3070256023c0b083b3075a0ccc034835b00ca0e9420a87c910c6074411d80b301fe03f424d8c1e847723ec1b788f882570c1c035806900ca058440f812b124208ec21d84b7180a0934661423b98920a54609412b860e01ac032881f02c204ac5b18c3f096e313a095c52f06660c1c0358535025612047a885f70a2e05a403280690476218e5ad824516bd207e31383ad02c20e9420a81b91db20c1c03283b700d20b0c03583330a5e149c29a865111d203ac2fa8517103e05a404890331105207e183806900ca2484095849700d6058411d8c49187e116c61d423b860e01ac034833308761f2422381d1032a257a095c3ad060e01941db8069058601ac0048161103e028c09588310476218c7a08b1e90c72fd46218245183d20c62eb8299043d207e1d68161074a1054297830703723b6429380910b06220a183c3ad02c20e9420a852f0a4e012c01d83070142027422b811f0fff160c0dc8b170e5f1f544184307809600ec183876b0ffe0eb40b083a5082a06ec0de881f00460824397823a90b728bc57284b7193d207e02583ad02c20e9420a84291086207c08f809b02d221e422381b90a4e21dc4318a4d0fab1f540ec81e710cd1f563ea885a90c7218c0ec88ac90ef149c4188a4d10ed21e60b0894b187d210e0dc88ae866706ec0de8067009600ec3ff83330476082474c8889004610a443c8843113e126c24148798852019c0dd852f0a6a14340c148438136210a199c067009600ec0dd8879030606040508697066521e6033804b00760c1c3b583ad02c20e9420a872f8e5e1872418c1b910e621440f9887a8e5f06ec0dc852f0a4e06f4240809b0b06220c3978831004621e443d494b8a7214bc29385351836012c12887ff17ad22c6611874b17b11f265d58245047e2eb43a58ba888772fc41228c1a852b097c1248be882c314bc29a8161034a1f2414a82091e6e2224288843b1162201442148b1841206ec0dc81bd013602643b5802304720e2440f88af90f221cc0f7885090f3075c0f1885a8e5f06e44258882887717ec1c68238852b05840d2852f0a6a1cbc14a90c10e050a563e4872f0852) (q (ReplayFast.packedGroup 6 0x21a07bc00f0022172c1d285270c4e193c0b780cd819a190201ac00100123a8401a80f1821e325201ac0010012012c022803517f2011c03c80f701e2317c5ec8c450b92147207dc5c91f6103c629a80090bf20044655852f01e103de004804b00862e72078cf2f218a03f47a740b78bf211d47a8403580123d64000ccab016e000424e8e9d194d000665380b7195600d4000802d0405000605b803506a600d407f80b700f232ac00080f1009e01c424d8c1f01f62fd2078c001006a03fc05b8cab01e204945fa805501ed04961db83ad0d16049416140f78bce03da07dcb6f01f2429c3e240f780f232ac1db83ad0d163ef416140f1800216f42168035016e01e461180f71f8203ec02880f101f2021a078c71106c6194c3ee84a901e103ee5ad80fb00aa1fda07bc07b01a639fc07d80ef022a17845fa805513ad000601a80ff085202dc03b8c2b0086000407780f701f2064473f8b5281ef03bc03b8e7f01ee2d7a0c8c31301de10a4615804500ee16f403c80f901f606442f087d90fba3cb47518363083e022473f90b4862701dc3e78312866703e45b7431396e603e46114295972203e45a9400180f203fc05b803519560ccc2148c2b008601142de800100ee021c02890b50f9e06467b080fb8a7214bc293853516fa049464f403581fe02dc03c841b032200240238043008a0a5407d83130f9e00d42de8615000300243ec87dd0f7a3a8c1b1843300022e7420fc43b174d00d65e98b950b7e31ac2f086110fb21f747518363006a00040418c3b031a2e2c5d943138012011c07d8045008610a403c8cab08aa2f4c5ca8b670b7e0144043871306c63a8c3ee82150c220c4c2f185e118de31cc20f8c6a88ab002407d80791da61e743de87190fb2021c0008f2300a2014c0c685e316aa2e141ac8f188877050410a441f8c4e196c2e98ef881f703bc08780fb1e0a2d7a14ac19100120a54077810f01f61c3214ac41b00f20a54043830780aa2fe214ac0b7032201140218047001e106c07f807906c61f7414a830700aa3002183c3630fba1c4c3de842900f232ac5f680f1171a189c2ff85c51e4630242f185d3181a196c2da429597a62f2c2de8fe48323106c07f8429016e01e465581bb037a30ac24e8295083e10ec04387130e221ef432983071da62f4c5f682070f8a008c0388190887706ec0de804f00aa008c1038bca883f02dc20d82951956127407f8429185601e421d841e852b32ac0dc81bd01de043c06882951d060c1a20fc41f010d10ee655849d00f21c4c1b187bd0fba3b4c7c68bec883f06ec0dc81bd009e01540118bed10a621b476987990f5a131a20dc0b7195600b4015849d02122f4a1a9c20319550cce38987bd02c2080a183c49b093a307c7698c16852b01e4655827505321e4c5e642539ec208ee2de87d90f7a10c2101c49b093a316a0c8c49d16cd049608a8e7e81ff02dc655849b00f632ac0b4849d090d02de02580ff00de2fe403c804b01fe01bc1018cab016e049411d806d009e02cc2f38253004e2cb459b8b2503222d1c74587fb0b762cc43528b4a84a7012c02780b300f2021c3888653095232bc1548c228477012c02780b3184e2d045fe8cc3004e42f2101c0b71956049407f8cab0c4e012c036806f016e013c0598079040608ec59b8bf1176e009c04387110ca612a452782a111d2323211dc0790166012c02780b701fe01bc0368cab0c4e080c1d281b9075a08ec0c888e901c2106c76f423b80f2009c04387110ca63b6c5de8cab0c4e1f045fc84a9054223a465c420398fe2d045fe8bc1004e17cc3e18087198e1c442bd88e883232d045928b29169e118c3e1416f883e14bc1d686ec82c316f4218412b95d2368a092c12518fe11ac2348c77092e315a092c463194d03fe03c80b300f6049448840f197fa30147b08bec81c72dbc5dd8b3b17ea038c01380a7054e05ba071c0011ec604aa05bc04b00e202cc03d807901c6309c0788129016e222a078cb2d009601c45af807717ca013c03c8cab01e23efc05b8c2e81e311a424b8c1681c7012c1d68071076e01dc16180b300f601e405b8fc1216502de1d6804b00e20edc03b82c30d1632aa042cbf5054e2dba03cccab01e201e414a896501fe0424025807700f20a5407f85d70212012c004821f04ea038c110832312ca01bc039804f016602141308ba116822f045bb80290322029c63f84b11932125c05b86990e4240da042c079052a259407f8109009601bc2eb8009043e09d40718221064601cc02780b3166a2d7c5c88b2d175a029c0148191010a1c4c39080b681ff03fc613825b179903fe130825317b5038e071826304c2304a071d0ab184d01e62e580ff040e0424025801900f217dc3fc80e31616080c0b08c2f04ba313a0b0c0e301fe042458582030096058403b830700de12dc11d43079836097461f423b96c609745af42038d4e01e610180ff0212012c00485cb0442038c5858079186a09741238c53181a20bc2fd83870475080e07180ff02122c2c025807300ea01b40b0882f16f6080c25b8c1b048e2fc2101cb5f048e2d6a0c7c3870726061203cc0e301fe0424585804b00f22eb412e824717622eac417807700de063a03cc07907660eb42fd83650a5e17d437880ff0b96042402580090442038c58585fb02c20c947e485f516f60edc1d682c50bf2) (ReplayFast.packedGroup 6 0x1bc58188291056008a037c079009e115c65580e5006a012c24d80e3093a06f40dc80d104ea022402381bb019a10a44198022808f02a4023806e806b013c22b80e500f232ac297853500d601a4049806500ce143c05b80b3006a038c24e80cd1a6d02de1d683b70586241c46b88f3121e05ac042c0f11759013e6118079009e012c05983ad00d20edc03282c3120e02dc0358cab1622021448640f197560a9c5aa4085904a125c042845f18f502de027804b00f232ac07b80b7005701ac01540b7809601941d68069076e0b0c7e080b6809f0394655852f0a6a126c071849d01e21dac035806900ca019c2878d37019a20942fa804e819b06f40dc80d104ea01e402380cc81e30394078809e808f172402340f181ca32ac0de81b901a218e424d806b00d2019476b804e81cb002401d804a81c706e40de829901a103361018c56808f00e40234089979a305c01c8088810b021460f40b78166241a027c04f0a7214bc2938535193e321c2588b7c809f0edc1d682c5009d02a662d810116cd01be6d1810116b1014601c85c9131900ae60d8c2f00ca1d42000ccab0056000434c849717b9013e0748b1f145e12dc63b4035893602ca000cc23006a000403d8cab076e0eb42148c2b00a2012c05980710586038c02781291f82249a027c429006a30ac5fc8001184600ac028804b00ea01c465580b70bf2115c5b9804f0a5e14d403786a70a221132037cbbd04523112028cc2319560144077810f01f2126c5b780711cfd01460158cab093a00040288fb9218501466558429006a30ac00083b7075a0b0c071802b08ae32ac24e800100de1d34028406f995600b405b8c5b16ce12cc6354051885200d46158c23005632ac24e807900a242ec85c8f5b00de119c2598b6680df064c5dd4051893632aa015cc23006a32ac00083b7075a00ac0288429185611d47dc82c30d163f0453a402b805601460548c7a805701bc01a8079195610a4615849d01ca00ac73f80ef060e317c2148c2b037a06ec0118207019a00b404387130f7a3ef42c68430805710a401a8c2b005601540288b5a80570eb4214803518560edc1618c23037a06ec0728023040e248c0378001195612742fc80790ca200aa072c06f000232ac24e8429006a30ac6118079076e0eb402780710586038c084802a81c717e4776402b825600ac0718c5b173600b4853402b97be00ac63540e3819a17b43aa8363010e12cc0168b66819b2f2c5f6802b8056239c7e2406f80f200d461180a9009602cc037804f003231dc615807500e2038a037c04b002e00640598c23006a32ac00085cb00f60edc1d680e500de17e46158071058604a448f8fc10c4e193c06685b480df012c02780b30152308c000807919562cdc07b8027010e1c44329806e81cb28ec025804f016602a46118035000201e46558471166e009c04387110ca60664037c04f190e17b45f8806f163d02a60548027167a32ac05480b7088a01ec1a940b7892e126c79e40a99956064424d80e503221114611803500f202a442d806f037a06ec1048023084e111403d8124815302c402b8425076e06cc1d682c502de02dc069888501d201b407780870e261c4438a86531db61d045cd8449095e12b45718c05178a08142468f31032613ec15282a3068205c40b980a90dfd02de2228a2f163e02dc5fa40e58322308c65580010b9601e431385f501ca190424d8275053203c4655849d093617d4313805700f219441508115058204ac5838203907e316a095c10f06650456655849d0936015c03c8115021e2fd4101848d1cce3f1208ac057010e2c1c3888bed0ca61232078c0571b46043c04387110ca612c43288b5905420b042468bca81cb00042fa8cab0c4e064402b8445184600d42e58079076e0eb40788295062603bc04387130f7a1944150811505863be41aa8aff093603947e2812a81cb109c65585cb0c4e17d414a844501c90d5602b8079195600d40c8831301de021c38a8769184609d4170840706aa06e40b484cf0e5d0d5603d812c81cb039462d4115995600d4189807b022a0d4e0b4849d09090c4e0dc81bd0c7e034214ac0191dfd03c62fa86270b6216cc07841919956000401a81910333012c00b85cb0bea006431385b5076614d40cc865f0cde19ac1108efb0c81066600b85cb0bea00643fc419180f2308c0c88355195d064602b80b3010e1c44329804b00de32bc2f68bf882df17ac2f98c0481ef005c00c85cb0c4e17d42da864d019b14bc1d68686811301e465581b9037a034413a8299179a1724023c4311d06263201acc23001200041db83ad011217ec0668f950012012c03d8047006a03dc7828115024b12140b440ff83e6079c4a440fd83b6253a07bc0090096011c34c40cd800202242fd8009009632ac2e586270199022604480350012012c65580010b9603dc0048bf1180a22147e54089806a00240258047000201e4655822500aa1a6407e88851f82022438886530bda08ac2f98c86811300240258043004a021c0448199052903f6004804b0b9603de31385f5019b0334313800f002203c61d2852702de193205bc055044a03e404387110ca617b45588b9a806b00240258001195600d405b85f9008e317c02390c300aa009403c80f10e261c443de86530bda10c40228079195616342e4822b17be0a8407b40f181e2))) (q (ReplayFast.packedGroup 6 0xb3448b47f98aaa061a00ac015001205923c9c56b02e6074a336c66d0f25154e2a987f8856b0b3413382b490ef3c5c251486d94960de44bf479185121e42433c17b045e0d8242dcf171fea071a144c289072a3b1a144c28910b60f4c83347918f222af2431c2671fd51fce31e86710da90a2656d879105111a661f886830d323c2c1a4428985122af2039c233076601cc0d44317836a06dc4c94289862e0f5435d80ef1d8e3ecc55283f1072a0f547d98aa5014a106416583fb1dba288c53d9047045639f482a81b70c5a299c0588a9104ce0f1417d8288862f0c5c3c8c1e314450c5e18b8abc8ba7174c33e41c98ab2053c0e446818d0207bc0f189928d03270c0eb8a108a3b1e4408043b782e61fca18bc0ef062e0f447fd8ec71f663b741db868115220e3c0a8906120da0294148851c8d03288c53d8a4b154a089c1b583950d022b4c2df8dbc90bf05f403281ae8d030bec1b5857107ea1a0c0b983492062074a18bca4b15b2299c763885b07a63ecc5528a23062e2a441c7815120c241b41d48680862f06dc1f8812b159e0f2c35d82110cca0dac17d83170eda1e04133907114f5216e0778edc819f0f74067485387e21a62420c8411495210e83b841890830844533483f9fc2416436a483d87aa207a32ec3c10631072606581c88c07180c32e46d184ce0f1438d468587921b42185c7590e360c2c143408987be02221cdc3df216d0ace1cd82f90d0a0aca1a5c36d06950c16182835c90630bec18b482f87e21a64341816d1e1920ae3598f710d69209e2d485af0c991a662b486988f8b19fc3e246398c7218ba40fc5532015201656d864714f51c1621287048da741a43c146358aae18d231dc6730d5d18d631d86710da518a62ab86d90dae18d431d86288fff17e42da47fb87420d7a3fcc6730da5006e021801b1e651c16031870503791fde11280d305851fce1f886831e1a04023e7c5d104411f263218eb48f8f1a5c0bf8f4915ee144a3e2c6610d5d1f062a3814320251ed60268fa28f5b02c425147a1801a005404e47938cee16d23b5c36b1b851d460228fae8e9b10ac21384ec8e830f6c806472f80923b42324c3db20b90d5632483548e5300ec7be471987b21c62378c6f1007e0caa38cc1510d02418238ac26f017e3d92389c5d10b9a0cc2386c4471bf91c1e6f08d890506348a37fd031068d1bc6195866f043d1af62eb86408d331a0c373468b858e0b0c30082388d0f15447544685844a0d6a340c66f1fc60caa33cc40120ad19be19585db065d049633a8124873b1cfc1ce466b865a175c23846638ada3942142c2670509197e2a8849e8cb709646dc464f99da336c12c8cf0866f0cdc3c0463f8a661494277461f8c3e36348158cf88c3f187c127825b1af518e63f287da8c6705ec8214631a022105a312ccfb1b7609046c7461f99ba090c675430189b21a2433783008bd70bf41ad45e98bc62bf412f8b128bc72be460a8263185116462c88cf48bab370c67a82571b0d02163bb80848b9340bc83e86ea8b8f01a411c45c5888e37aa2dfd07d1d1e08cc03985128b2333a41218d148b1f18cc2c786308b1b19ec0ac83308b17192c75e457b8bea16d229dc56d202914e67a585128a6b083421d452f82ce0d7a293c51f207514761d4832a8a230f5c10c8679065913ee032809e819f033c0e344c783623e9c0d644b98fb61842256c5991e8512a60a48022893b122c24b8488891b151436843018602197a242c41f0c8104f609e819888e30cb41978049043d115646488c70b6910ee17f8022883f174c2e586b0883701142c843b781b2035c4fa40e780da039a1d9c06904650eb672389d0863b0c741de43558c9616d21a9c0451f35056e1ec815a869f0564279434d8cc6165a199c3ef097109ae078826a862712047b54277878a09da183c55f0a090b062dd889a854b0f5480f42978ada424a14ac1fb11a5020e014808284570f7c803422980aa3b82101c05b1f01072e35e862482030fc408040b387b602ca037c06b00dd06f6031848c8377151481f41b387aa419a0ccc0370b8906460338e4c830f0f747fb415b8aaa056a0b8c54d206505be1248f2680c301843e0412b87a6072a094c04d1f3904962ad88ec80ef01dc4024115809a3c42080c569200103e62ba84010dd903de33d84f0817b0f7405e40f1818a4182072c0c71e89038e59f8b3d0a75001e053802f000d033628f8529016f19ec81a40b38cea1b52054c5590399022631f86d8810b0d3c1cb834c80f30154254406f88ee319a027c5d7052e087a025c067026a06840c340478bfe193201acee5045500ae0e889d8800300045858035005601943e3402b806a01e465583b703720eb4023804b00d601a404782c3009e10b441280f700563f044b3899903aa2762027ccab008e012c0358c7b16e6317c24b84b11929012e22b80e500961dac24d849d1d3e31ec62f84591929011e01a8079195614bc29380470096126c2c1816901ca06ec0dc81bd01362104011885510de076c4464047876e14bc1d6853500d602440348067011e0b0c2878a3512d2021201ac0e500f232ac0dd81b9037a013c22b80350096126c06880e3093a09d4044806f0412008c41e8047104d01be01a804b1e0a00d402580e51956038c0278457093a02240de81b901a209d424d8079076e06ec1d682c3008e) (q (ReplayFast.packedGroup 6 0xbdc13a80390b1e1fa43f58ea50e1210d410b84dd09ca0c246ab8e470a6109fe7058ac9011e160456c86f715ba1a3c56a84530e1903ee5648a51130202041bd8cfd014616040fc8ad880ff173c2e585d10c361a9c35188ed01f609fc2688943159201fc19c80a306f2260219cc27f0d46172c47686a70c3617442e780fb09a20ce431883f9209e274c4a181d7144918c6553836b0c610ce613f86a30b9623b430d80fb0d4e17442e784d11b2623d4549821114d20f4419c82e70d96406c53e8dbd044e2a9a365ce990d9606ba268c8ed09a22b222cdc1db13a51346476891714d213442cd898101020de667e83790c632434549459b921a06bc549850b04223674671845d1b3513464838923014909fe07d85cb0ba21a9c35185f704fe23cc268879d0fca08fc128871300d208dc17588f889a31a8c353861b0ba2172c07d827f11e6028c49986a30d4e174430d85cb01f609fc47980a30f3a1f9411f86db0e250cde28581ae851307940f8899484ff03ec2e785cb0ba2186c2cd859d0d4e1a8c2fb863109a20f4419b894904fe0a24490894a84ff09fc05149498c36028c2e7859d0d4e1a8c2fb84f302ae06847c989491f12135428f84ec929724f40f28a1a92431a8c2e589211c65252620c901b07fa1a82490c6a30d4e174419b861b0b96173c07d8631014623d433289488cbf2a543328ad0866f1a9c2e885cb01f6029426882e707a20cdc80d907c89a3134435186a70ba22432268c6a30d4e186c2e885cb0b9e03ec318894909a2252c4904531802a41d2268c5cf0d463ff42e786a30b96186c2a884ed0a62134432f4289851225024a5c2111b4d252635186a70c3617442e585cf01f618c44958a8b00fe02946d38e03120a08fc05186db1b9d248653286651c65004e0098c3890db21b45484631814a18c44908907124704742514921835e3a6419bc33719ce340411f8cf2866f0cdc12b824b1b090cde6cb82411b8109fe1e8854b203e09fc19b4581899a160248bc2ed0671243e01e8f7c920f048c05248f38f3a23cc3f248f99bea1b246f848f384ae241236dc0691ef60bac36d47e59b561b246d7479d9c161b2470347139bae1b246e946db8c361a9c74c86cb8db63df2318cda71c0609e411f8251120a373c6f780a30c5f1ca409184a28c4736bc12b8e0a84f3369c12b8e0281f7173c2e585d10c36166c2ce86a70d4617dc47c80fb0b02133431182790146105c48242798b0213342a5893305e23ff447a8fff0b0a0fec13c852b209e129c009801b18ce06c2311c54b07a209fc19b8418882f241c522433987a218c219bc3f911e509fe1e883fd1d9e105c173865084f340cc80d86a0842b11740cb8e270a1635e207dc6a30d4e186c2e885cb0b9e23e42db8a4b04fe291c07d8e3d0cca243451c40fb8d46172c2e788f90d4e186c522890b085e19fc3798a5307fa1a443478a3f149203ec3328e4b147103ee269855f0a821ae42e585d10b6e38cc6598dab1c0e1b2c07d87490fca0cdc27387af0f12085431182790c5d0cde09d830d0e2628e210ac7a7060e0ce419b40fb89a603ec10a805109ce0bec13c87af0f4e1e0419c830684ff242c26e855109da14c432f84a71226243c7198dab007210d43ce870900a209fc6f8812109a1243e3648da7121e380a489cdaf1c7a382c487c0391f863a0c21a490d879e235c20c490b9c36387c3648e16920f25ac03e8910920b342c68986c91a1d23e635185cb11da294247ac8d720d923ce7ff86a08b03152c792858091db0f5436a48eb86d2104a474c4030dd508d60dd86652089074e1fb81d2846708d411985991fb9087610d821d0012166411c45558aaa42123f9c3df0fe51e4e1f787928e530474394453b87ea14ea3a7c0630e9d239e1f6901c8f170fc43c548e387ba4092439c167147921461e586cc909f05fc7a347d58af21f5234dc69b109d16361c9858c85ff052417f47d58faa21cc0f98850880b10141de407580ea114a009c01300120342315c6070b6909c6138862a91a722c468188d31a11236e2cc845291af0ea41cf832c8bd301543fe429d840e0a7218ec61f063a30a457c824f17cd178e2f185e904ba098462548b19162385422e8e22853b082c14e48d59162340c469c45b1a0922c623184691c21136e316800085ff136c17f48af8b9e110a456c5410a7e2ad2444c39303611d1e06180228e4f175c3a342ff85fe1c9a427c87103b6216234dc1e703e6213a07fc5410a8614fc4e540fd81fe03f407f895b03da262a07fc1f901fd03f60f080fc895300f425480a0860b100434d8304910701ac18fc03f013d0c7618f831c8c9f220c45688890486096c32748ad9106098c126864e9113337c1278d7c9107220c444823f04ae193a444cdbf048233fa441cd951b06092c67242958af20a5438088eb03da236a425c84b143207cc0f388e290f3220c43c443b87b206e4734843b077921e64568879111228b2456ca5714660b6c48e488585560a9c6e848839106221244fc8ad113e0b5c16f89d8915b23dc47d82d311e5227e4f782d513b902a606380a89137226c4f382d711e9226e16782dd11ed223612481bc911736dc19d8d6a86930fb41a44889859a0b4448548878af23c1c44381e103f223ea443c8d503ce236a442cfef12260b64483488385ba0b5c16f8a2a90f7157c280487985aa) (ReplayFast.packedGroup 6 0x1b1436184290c550a6636286bf0d7a0a64573803302c11b6e22d81988c27183c7ef81928b8b30840b785ed194231e47f38b70832716e42dd8ccb092e329209ac5e700aa306401685bd0d9630cc30985bd0fb21f743de83631e6a06642e284dd17260634024832302c604d40c98bae8d9716f436186bf064a176c33e84dd08663a047f246978c223d7413c465f84ea11b402a8c290bfe331432f8b430932326c08788228cbf11b42ff8cc504ea015461481051045195636286c308521ffa31ac19f0e2d18c63628537077614b42928c7518b210a4301406d804e118c7f287170fba06341b1874f1ec601b45ba419d833a2e7a317c5b90e2d188e01380291645186e1548a748bd72fdc5f7849718050a4e36286bf0525175636286c1008d173e63e8c61196217fc236429385261af22e2c4691fa1163e6548463161d14461a284ff0a2116065878c7d08ba3182298cc6108ca325a288c2a914dd142e07e880f0a16077c0ea89c28a1728440f589928a1303a405744f789ee117c2328c5889ef31e422d8c5c89a331f422d8c60837b0b8c3b287690ca61f6c0de860f0b76302a236c6c50d86081c21385dd0b6910d636286c1086a30f47b0804718a110d621486c50d86081c21a85b50bbe17fc7918eb118d9114e6648f6118d110d62eb85db086a179c78d8c0a886b1fbc5218cca840713247e640518be608f4101865500a100d61248063006910be693845b1a49106e02d8249054e00d218fc069063d105e1918f16806b179c01a43db87b61534806440d87fa1bb21d2c3250ea10df6033803d09ed0dbe1b78e2686f7142480b43798ef63cc21b9c45702bb01dc0ae43718baa092c11f8ce886df344c22e8e1e8267031c25140078266001a19cc23f1b750c3e148812884f301541238086842b0a4420d415d8bee187207dc5f31df902063538e0a80ff111c68240778c3605a435185cb0b9e18d407d890b02ba14c418786a30d4e186c2e885cb0b9e01fc31a80fb0bee085403b833900fe17dc35186a70c3617442e585cf0c6a03ec18785310102057410a807706621674305836f04f21a3c56186f306ee2af213cc13b0cfe2ae4350827903122af213cc4d30a8a21ec3db87bb0f621e94273857d0d9209e4236436f861e1a8c35385d1066201fc2fb861b0b96173c31a80fb0a62057410a807715320dcc4bc845d120a06841bc8abd0de62b0c3478447157101de46b86970d220bf455c8ac30a220cb452f83a5074e01dc1b786f3157a160449b8e5d05b6171210ac8d7042a1a5c34882fd065a0e941d3807706de1be437a840d1d862b5c2c08e5d0b890dbe19683a7074a235c71b8daf1c4e23cc12884591bea38b40918e5c842b0dbc10a83399c6e36bc479823f0b8e1c4a10ac6f90dea2a9455481898a9640ca0aec081085e14c435185d10c36172c2e7807f0c6a03ec5208339120a11740ae818d031228fc2078e270a163d2c6bc833b1bad062619a869109a2294c1be86f51b5d05761b8815d12d6105c34882150b02062219cc07f148214c435386a30ba20c3c46b83310c3600f41bd8371067205721bdc07f14821a8c35385d1061e0cc484781a113420de40f98a4a86f31a9c35185d111ae173c2e5861b0b3a17dc2a5858120663ffc36585eb0d410dde2a58ffe81031a8c353861b0ba2172c2e7807f0c6a03ec187853101020f0c198813b0cfe0ddc847858d1392291c2a3836f15421a5c34882fd159a2b4428886f50ad229942c78e3720820a0c408873503850dde35186a70c3617442e585cf00fe18d407d830f0a62020446b85b706e2057434882fd0a220cb41d283a706ee0dec4c1896d0dea0b642c78e371bea0a0c4798e5d023a34ba1bbca530dea244a1b8c36f06e225aa0aeca3f06f625ca040c8d714822acc2c6815d12f202041b98a99120a0ce6050806700d217aa187c6a30b9e01fc1878a8514720ce429884f306f625c40a989b503e63ff45484339861e28e403f8a850d461a9c30d85d10b96173c31a80fb06ee0ce4546836f15021a4432f86f5121636bc3118e3709ca094411f89051aca37d4389803d0c5e3df21bbc30f147201fc54286a30c6a03ec298836f15021a442298a94861f1a8c35385d10b96173c03f863501f610d41bb83790db618c419c830f1b4d18c635385cb0d4618d407d86c90c611b6e19c836b15321a445618e3d0de63ff455e43798d461a9c2e5863501f60de41bbc6a30d4e172c03f863501f629041bb86db147e0da419c46db80fe290435186a70b9618d407d869114a61bd4318c58f061e0ce22c7c5d11b5d0dde03f8a410b9e1a8c279863501f619fc298836906ee28fc4b586970d22054c5248a53134215a437a8e551ce2410221ac6a300fe18d407d84351482291c33284d1147e0da4298c6a30d4e172c31a833901f513463488a5308a71bd471e44358d461a9c30d85d10b96173c03f863501f610d4559866506720dac54c8691158638f46d58e330de608fc18688f3157a1c4c6b08581121d10d635186a70b9618d407d837986ea0ce63ce8e02866f1bdc54a421790822a4203bc39f0742142c03b835a81f71a8c353861b0b96173c03f8ac101f629442e885b70bee085c1ba8a93211e274c0ec8a2484ff079c5124217958203ec5648dfb1b26085c67e845d066e37f210bce031c0e37ec56080fb14a209fc4a182df1bba))))) (q (q (q (ReplayFast.packedGroup 6 0xac3f0833b0c190cfe58a829315f10cee2de85b908d1022e04582f58b7a3182045c02b1db601843298bfb00c622340458079161e00fc5df8c25188e048c7cc4295888a065414a42ab80923f1a14ac67f00561b0465f86df15961224355841d0d6508660ca8ca8842b048c051419f919a23443798454832b067c0ca8193042a174436286c3040e18642da8c250a5a1114299867f0a1a231427f8bbf112a091c12e8bfb1e5e311a10ac193033e06542e886c50d86081c30c85b519761a9c6238c2504ba2252046c24b0119067e0158168832b00ac587848102d1038e162861a80df0ee41d3806e80b718642da402b81c6016c23685f70bf61ed418484571f9a00ac07b8fc919762c3c6238bfb033e1f4202dc02b00b616020c9c5370a4a0a4c10a84a6826314dc29284a10212127a07bc5250a6603da071c0e30056016c2c78c8081c7016c0158b0f08c631f2039c701052a237c49a81eb11dd00ae02d803f00e61f3c3da802b09a23202037c11f02460a7a015c0730f6a00fc3e7806f00ca019c03480e3026231940158bb48263116c65440e380e61ed401f82210bae086c29b85250522129a039c06f00ca016c22b80e30262064c15d80730ba23d540ca845916e212dc650419596d212dc636407389ee01ca0c9c0e300b6064c2e885dd09ee32020c9c1310e96038c01f85370a4a087c14884a48263016c03780e3075e0ee4032806905861b04075813118f22db42598c8882630ebc1dc82c30d8203ac0988b71028b12bc5bf41318d8203ac25b84b11941038e037806500ce01a402d845707720e9c07180a3023e048c0a2813108b62efc0158129092e0a7a015c3af07720b0c5f78b6918320a9c124802a8263016c037806500d2019c07184570146047c0918019177e051436286c3040e04c45ff8b5d0ba216d42fa84b7180d04c60a283af07720b0c36286c30a5a0ed4299820702622de45b085d10b6a17dc2fa83650a2e2e1c2888b7e82631b14361820703a204c415382b1185230c42e8857a826305141d783b90586255c0988c29032a064a098c9d90a4a0e9c0e68989048a064c5a1813103820c8c5d141938d820ebc29689f90d8a1b0c1da8533040e17442da85f706ca145c4f689f3096e0d0441741458a4a0e9c0e683af07720b0c5b68bf317722ce460e82a703a226244ab89d9038206541248b9918823f2464040e3875e01bc032806700d2006402d86c507721b0c1da8207011e038c5b68bf31772064c64085d1028a16d41618c1d0bee0a9c1b28c8f068a246c06b89ec832701bc033805b177201a45f9806516da023c1d783b503260d9c126833b06b6242406b89da81c701bc0c6830900ce01a4071819317f62efc19d824d06f1064e02d84570a4a14cc2688c471f9a10742ca40e381c632a40a2c06f011e01a4032845707720e9c1d785d11eaa0b2480f82f481c701bc04783af00ca14b4033806900b60ee429982c301c605142fb85f50a2e0e4c0c98c31096e2d820c9c3af076a0d940c98bc7096e2d5a0c9c21916ba2d940c98b86843308645f58c0f180e13fc19f82ab14dd086625b8c5119a2064e12284ff10e505161d783b905862de46148bff17860a9c098838f03a2227a098cbc317fe0ebc1da81451895038e1d783b900de019403482c3011e006436286c3040e16d42e88219185239b443c406f80b6115c03784270b3e169c268861d195101ce6328459193501be22b803f013e0ee429b806f0326319c08c80ae80df00fc22b80a1013e016c36283b90a6e1b0c1d3852d075e14941da8533040e008c098806f0326319c08c8531095204e40d281770de219bc345829f0b6a01cc24b84d118fa32a461280e318c22dd46238bfb0bea221401980a7048a0814382419388ae00fc050805b0a4a14cc0c987b5016e3f32037c5370a4a01ba0c9cc6118fa116464b405b88ae14dc2928193161e220c02d806f8e96048c08e84a480b7115c0c98b0f007e01ac050888308520ee429b820700b601bc08c80af004614c417f8f728a630ee41d3821b0442175c14f405b88ae016c0c98b0f0b8a14c422b805b03262c3c2e28445075e081c09485dd08da18ac2ff8e77184a173c5fd85eb0c730aa451b45eb849230922e2c03f00d60284441865507720ebc1038c65025217743da846d0a2a03c431585ff02b203245ff8cc517462d0c2e28c29058a0aa40e089aa8b8b048c15d446b8caa081c2ee862b17fe04a461482470cbd0aee29b852503360c3c25241938e12016c22b846b03261714131824f05763c845f742bb88521b1429b83bb0a5a1494103804d025217743da846d1f9a09d43158603061217fc26e85eb17d6303c6038e571e7e302c3f38659057517161038c610252177423682750c56177c2ff8639196211b42ef860f00aa04a413a87d90fae1f8c3298f3f088a1c4c64e819b0b891c4e24b8cac8c7317ac60386210c72254a234cc69052630620c9c05b08ae31843da8fcd0cf6064a02dc70908d21c4c22b846500b62c3a35ecb1915ea0ee41d782c515f2092435e405b840e1b0c36284290b6a17fc315803f1106087c13a80ef192e32c408c812316ea30945fd824900b6208a389c70908d2115c398806b161d1c3621483b90a6e0e9c103888300de028409180af053e008c17f821a8e1332a432ac2070ba2195235ec2a914610b9617287da8c57) (q (ReplayFast.packedGroup 6 0xc094862d07720e9c071829f00d60444116406b800604a431683b9074e038c14f806b022204c2035c003025218b41dc83a701c60a7c09a806b191104d6001812908e60324441406b81c618b4001812907720e9c14f800300d611cc2598b6d022301940888f0480d7000c09480c9110601aa07bc003025218b41dc83a701c60a7c037846d0f6a19542fa810508fe3f3406480a302b203da098c4b10289041658280f5895e2c62045ceaf0f6901ee5a18b2b16a217a4599406f80f618b425f8003025209d4236806f01c611ac07a848b011503d62fa85fb1962041407a84af183903d602a810f01e904162578bf281eb091c41140e3800612fc15d406f80f618b425f852d0a4a182c045858300dd022e00185dd005614dc29285331f9a0aec52284a50bc60e9403cc2ab1ead01be305807b097e000c3da85dd0252081c245862b00de0c3c0298a4b098a0324488406f8a4a14dc25f862d0949017e15584f080a701ec1dc83bb075e178c130831c808f307401bc4af186100b612785e7021e1a5a012c2a90095000e00184bf0261000e01b8c97000618b4012802d00a632040238b1280a7174432a8b0509021eac7aa806f00d63222016c025192e000c01b802b0d8a1b0c29286bf0a66081c0168c591902108c2e085d100a63f240458b9909ea322c0cc84e50f2a017c2da88c10d92324a02fc5df0bea17dc2fd8c89191e2fcc3108659040a1bf2029c03700a6186401b8c410ba21b1436182070b6a225401b825d03263072029c02b1d7631041d783b50bee17ec647829517e500b63848025806e31f401285d51961009664b802500a603d407185e100062c3c03c87bd00be00b2046c263148900b600185b9006e00ac1038c4704c618443eb8653005a31c42ed862b0c6202345f7402d805600b202fcc970006009402985e101c62c3c03c8621188e16e435f826314a21984299852509da224c02f40798bc216e40158f8680a703d407185e1000616e401581050fb21f5c3de8653026a022c029807916022c6c10c819915ce04f4576407981161ef400185b9005601e41148bef181608640cc8b2b171e04f6148841680f3000c3de8161011616e4015813f0476093c09e807884772fbc5ae821900e217c4595416180560a8403c8bef005b00b40b0413f8b72302c09f82a100f1022e36186bf011504fe6388b83043201c42f88b4c827b1afc3608cbf0d92191c52a413580562be40298be7049e04d2082c0030b720d0207ac0e30bc2000c2dc80370056316460e8b0501ea1e6c015821916720a441d28f1719160c8c0cc8b9881eb00b42f0802b1882098c11d8f2281c700dc0238c7c80d700fc321802b07720ebc18f84fb17e62db416482b1123e035c4f8404780560bd2012cc97000618b40128047007e01ac23b8883023201bc38688db043d011e0238c6080a714b42998a9e808f2c3c015802d04c2094a019c2a105522bdc57a4025806e31f2001c0370056011c62c8c850212175c1498b39183a00cc0718c8100062c1401f82210612009412f8c41083a0c8c645813d173100960848b390066038c6408025191200ac129402580062c14393827502122ce401980e3190216f41498c1d005605843cc87bd0e461f6407a8b6d12c22fcc1248fe48007042459c803301c632041498c1d00561b143608261020a000c7b08c891ed22fcc0b0879704f1000e2de8109167200cc01587d90fba1ef43908363004a10cc7f6808704ea13740c6800300a602d45dc81bf027e1cbc5cc40e3852630740848b390bae00ac36286c3040e038c582810505322fcc2fd8f770b6a132c41a4299820a1b14360824700aa09e438886530bda1fd464440e3983a00ac1dc83af09020c4c7aa8bf301c63222023c655008e32a2025c247020a01547dd8278808f1b14360804700960a4c656404b840e0a641a2862b0bae3c8423b804a868b00ac1a28be7049e0bd419f4345805609241308af505eb11dc0b4429985320bd2012c02b20be00940b042f580560ee41d7820718d231b460c85d70c562fbc16282a90fda28d402a847716010a66214802b0d8a14dc1dd852d0a4a081c14c82f508a63d8408485d7169218ac3018033180e10d466886cb0582333217ac5bd00563d7c61842998fb21ef42de802b148a11dc6568365053104f62de8199027a1ef42c98f86845b1b141dc83af0d8219340758601058500de01b813080b7225402d4219806610c20cac4af1991058e2578b488117176c19483250c7e19f2025cb1504c230b201bc02b0a4a14cc0458163006e198410c8c61188e32ec276804b04c6093412f8b0f17f6309430286171ede32c425b8b748097311c65d85bb0bca1afc52187d90fae1ef43298edb0db60d945cf8b0f00962fec3028a510b76179421286c50d8219346588a530c8a017e447834d148d012e031805f045a03ec5df833509f2012a01bc19519520bd41a287d90f7a00da1b2c02d086100de0158c61196e0ca45cf803708610d162f2834082c7022c0ca8445195232ec2f286a5196e14cc29284ed18c232a42de802b197e058c5cf879b0331058e01586bf05560c8c7fa85d7195a1b24564848900de00fc19181a70f42058a1a0c02b0c190cee25a8788852b0d7412589bc811706546548295196217bc01586c50d8203ac32682a10c02022c3eb833b17de16f4306433b8bde) (ReplayFast.packedGroup 6 0x216c0d38da504a23802012c0691a56352c6f6803f007a36946ae81c704a207f41d18e011aee0d443454003804a325c00187b5004e19ec00187b5004e0c9462383291f9a11f423d846f0932125c5878ca918fa32b4311819d04c618ba013c0030f6a04a401385dd0556149429984f104063f3426580cf07220e4c0394027800600a47e6847b1952000c094802909320ee41d38497053e0b2c7e6847b08fa09d4236802b004e2bf419f802d049a2bd430286b0805b2c6c2dd85df14861ac43ec85fd0fc63cfc58c4027800600a424c8fcd08de311c1318cb718fa2cfc2dd80270c6900a66238003005211bc23d847d074e1ed41da832f029a0564236802d00660c3c6548b0f04c618144b58197196e31f45fd8b3f177e16ec0364033800600a423d8ca9000600a423e847b0bc611b401686050bfa11bc01580330c2a1f5c329803517e632248588c1c806b30943eb80570ca632c42f68bfa80672c1457c8b1915ea018c3f6402d800600a423d808a8053000c3da83a7076a0cbc0ac846d025200ac1dc849709320a7c0168ca900523abc0018129092e0ee41d38499053e0854015808d000611b4302802b15ea09345224029874e0ed41978159042a32a457e8eaf0c0a00a45f5402d80061ed41d383b5065e056409484970772126414f821508da00ac6238b0f148a17ec1258bfa8053093c5224025805200d4001846d004a011c3028037005a066c0194037806e000c01584371489011e01280370052182c0458002806700cc5f3824d182900b6601824d1899009601b8025005a000a01bc0030bba009428a80370d8a109c3618ef9196212bc63e4037897e000c15d85dd004a1454014860b08da0ee41d78037058a1824025804d008d012e33f8693009501360018029006e177401285150492039c5f9404b8d6e1afc3608a4714a6294451b8a490a8a15b432383f509a6322457086e709561e1a01bc4bf00060aec2ee80250a2a00a423687b5005614b436085330bfa143463e8c2517f632ec031824914921ff45298683188e0e1c51f40338492097c5f54029804a000c014847f195100a60128029097e000c23687b5009a00ac1d783b51f9a0aec0198037190231042fb85fb191e0d745f9833d153900de01b8159014201941168130806f0e9c1da867b065d00ce0018fcd004a00b62ee8533083a01e2014c003085a11cc2e24025806a000c2ee803700960aac019802d004a1954235819b19810096001846d0bbe00ac6428c81173204240cd85f50bf600a459c8c1d191200945f9402d8066000c2ee804b05561ed41928037006a11b42ef812904ea109c01586c50d86014c6428c8b173204240cd85bb00522ce407d8c1d04c200b43078bf30fb61f7477c876906c6322417190ad01060a845b68bb906a241aa029c4bf00060aec10380030bba18ac5fd800308da1ed401982070bba18ac305805301f614b421385250d8a14dc1dd860300960c9401a85df0056015407b808706c61f743094033800600dc01a812904ea11b42ee802b040e2c5458281090336195431585ff15ce2be45898af51632042c12480331dd5012e01b800308da177421386c50a6e0eec29683af0a4a0ed410380e300962c1457e86550c56180c2ff8b1315ea0d7458e833d0d79012e0718037000604a413a846d0bba109c01586c50d8603ec02585fb0c0e3be42f18c81183a310464482e51d61012e07180fb006e000c094827508da012c2358c81183a31045f985f504ba01544118c888097038c07d8037006a000c23685df0056182c2f1805b0212017c59c8c1d18822fcc013804b00aa1ff41548c8f0bfa322202fc60b01f6000c23685df025209d42ee842700561b1429b83bb0a5a149410386030bfe01ec037805f182a31440128bea80bf2fec02a87fd186e208c668405b800604a413a846d190a30b460185ff00aa208c6644037897e000c15d8445097e000c23687b50bba149429980370bf6122c7e6805b0bc60c9402f405b8056291201bc00308da01ac02d8c290bea00da02dc02b000611b403580f5006a177c360805b0bea17f46608bff021201bc5a18f1d0095016e07380030bba00ac36286c3040e091c2578cc500b6291207acb130bea03d2035c06b01ea182c00180350f6a00ac02b80531f0603ec043802702c604240ca40fb806a043c0838c2d02122cba073c4af180d01ae3058035000611b43da802b0bfa01ac02b805301ce300c5f38109021e01bc7ea40e780061ed4305805300ae11b42fe803501ee3094015810f01ce09e207bc60b00061774015802900de042471a8ba50ffa0aac62640e780563e0a037c0030bba00ac0138623055601ea035c00308da17f43218425006a177c3da8309025209d42ee802b0d6e2c5456f8af915ea2c7408482050492018c57387fd02162bf419282ab16362bb432c82c10b7606f43ec87d705461fc42cb8edb0cce19a407d854509c213f425581cb0f7d00d6001846d0bba081c03780e301ee01ac07380351609039e57c8b1307720ebc31585ff15ea2c6416282490c7100d600181290c5a0ee41d380e3053e00ac21385dd08da01bc07b806b162616e408880ab15f2111409a8af5020a092401a85fd05422c743e18aef0192039a09ac06f00d6000c2ee84270d8a1b0c77c80f482232be458986c50d862bac20d8af50c0e3be40988b0480d7))) (q (ReplayFast.packedGroup 6 0x7c2d9818b0d4206b431d8164821b162415284cd0211042e1b3854d0b52003c00b801f073e207c744816512ea16240d681b103160d5c35984811ea1042608481d903c62072084c85903ae20b2083c17f1e910416264858881f306e407c40fb873e0d6a07cc3f907a639a207bc2fb069503d617e8385065d039e35c85450f09037622384bc819f033c5034021804214ea067c0dd154a033c0f38a9881c71a3432588e881bb033c54c8a0b125e078c503405980b206ea067ca07209624bc067904f03ba25ca067c92f140e0ff41fd8aa914e203547238a5d05a203ac074864705e2350205ec6bb095612bc3c288110dc102ae185868481330e4c0d640938aea1032021c0990126008a002c0ab0086001205aca4b14821be452840a787be0e6c3f98e890c6e01aa048c69101f1023631385ff00d5022e269855f0a05021e2b98f74800b001425d4083800a14d203fc005087501ee002866c80f300143144073800a02f2037c0051d2901b6002826a80d700142da4023800a008a032c5770d1e1ba2031c4d30a8a08d202cc0591001017e00280bb0e8d017600280c11dd100d6002830506a900c60d286b2800b001446480350061016e2b486bb09a614fc2bf87cb101a1e9c37186e10a020e6419d4059901a14ea018c0311169015e1fd82e71ced0156062829a80a71644120825b1bb1011e720804704a2095411e8dbe808f011c11f865a80630014464803103ca21fa018c0311069014642180a480630014464904b0061013e1fe86ea809b0a941ca907880970f4c14640479b6a090c6ef4039822e34da01bc3d3082900d60f3887e80670ff4827403190fe076c435402f8cf60d3a015c3e1039d00a62ac81f4804f0f2473081ba804b026c0d840219d8215fa002c5890992001200cc4cf0b11004633e86b4800b001445d40078a9e1612002c4570b4e167c30e8025000a000c008801908ae008404f85a70b3e10a421388251cbe009c0038e151b8a092401540078042004400c8457013e109c013802f0232319c00280030b3e169c21488251cbe0094050821f044203c4184818d01de108422d8dcd1a56352c10280630be600a41228e01034a10741918d771c62357427280068053352c05388550e5607047fc81a11ab9009e0088005000600642cf85a7084e10a44128e5f004a008422b80a1013e087c11080f101de38447118dc708ca09242f38e2110aa319c08c8d271a8e07040538d5b0e56068401440258022006422b8021013e10a4213804b004e38446f58e2302461194710400588ae169c2cf8429004a001430e8e22800b10a40128d9d084e384401c80110032008422b80a1031a027c07785a708ca388463381230232349c6f58d4704fa211c05387450e92194c391816f016a371c0e08239046e356c19a82a1034200146ba40258022006422b8021013e109c012804b004f00bc0918ded08b637a2012c4570b4e167c30e80110032008422b80a1031a027c07785a70852109c0178c6702320094013845b085e366c6a28031014e09f442387450e92194c391816f016a37147248239046e068419a82a1000a35ca013c5a70032109c70a8da51a56352c01c80a704fa3b2402887491b9a1c8c3b48237016a0a84107886e804b0084008801908ae027c213802f0232319c16580ef0142169c0198da51a5608f41288dcd1c0208e411b81a507120a8401287d5004d00ce22d82551b3500be0178e1308b638a2017c45f08b23852010c4570b4e167c2148427004218744584021806e10a42138d0506de0084019802f119a1be445a83fd2112011a019c5ad0b4e167c2d8819e804300d4213842911aa342401986a919fa19cc33a859f002202241118ce30042335c18688a480430084008875b02c900ce214807f118a00cc2d38429006a12fc6878d0516122c3402680370b5a10ac0278d110a1a15742bb864d1a1a232445f84df09c6234436f84b50f9a3b32027c427085223541b98d08809b109c6814037806e109c21488b10097115c2d3859f0c39011e22388c4806f10a468284470a963ffc46240358852109c01a8d031a0a116468340358852109c01a846108ce384201ac429084e384c22e8e20806715443a6402f8b5a169c2cf85b108a900b60f081db12a900ae2f280ef007e00b422b845f1c26047c09181191a4a37a46a280331b8a00ac6fd840b005e1c9c10d821f1c2e166414085c7070628b2015cd45088a1c7c7b38d731c3a144c0e8802a805f09d401f8069014235140538de906ce102c0178d7303a227741e88ebf051a0eca017c40b007e01a4050818d06fa3564724802f016a1c94390877f0ece0e041bf82e106120cd415082328067029c01f82a702de1cac3a981d10ed235cc086871f1c2e37ec82f840b081100b63058445005a120c0b4402d824637a408f8d250232351425b8e19014e01742f2803f01de05a404d8091099e00b46e282a702de1cac3a9875503a21da43d18d73021a112470b84f92046013c0c881850706071c285402d98be31843008e5f046e16dc2eb82a11c2e04343b484b8805713fc4f040299aea07446a34027831a352c0538ff91aee016406e872d0e8607fc10081c1081635740d38e00804b01a46a58027014200f4012839f038d009e6958ded20c2025401388e3043636941288e0102ea06946ae81fd1aed009e1d18269038e) (q (ReplayFast.packedGroup 6 0x23c0d5407f82ee05ec02e407b8046003c21f84ee80f30fec80f407381b2035c4fb406f828e0172036c06d19fa09046c9406d847e092c671406b85f6404a002c3a91cd5000600080048087000402140618002023202fc001014d0176000805c80af000402f4035800200d202ac00100f5011e000807880470004037401f800201b200ec00100e5005e000806a801f008c000c1bd00ae058c4598047003e224416c8001032a03b4088819b001e082c00b801d0d82100c03f4047803e224402b820b040e22cc16f82d905a6225c41480550221007e00f804703320654347810a808f03e40cc401f803e04c40768393008e212443a81df1155011e09880ed008e007c1938393070e06640c7806102220c84054813c80c3015c2d785a1116e21c445381731ae21b246b681931c8e190200fc89100ae05d4030819500ae082400b801f01f202440c5888b1151018602b8ddc808f06640ca8061002e007c076804707260e1c0c0404781da0664448805704120834103804706560cc41cf86a31fd20512030c0611122081c10480570c3e011c0078017026203b41c9809d00320282098c1950331018644880570412081c6aa8d8b1b6e35ac120823f19ee377409886a908ae11fc23c8df11bd237ac03086a71be5066602b8df483070fd4727413d9e1e20b440d81df104104d6265812e81030f6405440578306015c09e889105d622842d785a90ca204d40cf80810c8e013c467418380ae04f417685a10b5e06f4320889905d622842d48651026a081c0918117023a060c0cc819d096638fc1418db2833b35441418d3e8333015c08e8117026a346c02b813d05d6228406d887c830708241038da303060a0c68c8d29056234820c1ce2f1b960ac46a4413d9166080c0ce88b300ae16bc2d485a1001e082c00b85b3003a04f4360818308aa044481482ef0806071209ec13d118e060e0e788b2827b22cc46783eb10fa04f40ef884c827b22cc08881bf1122232c09a8057059641fc4518375027904d60c180570b5216841048207028a06f409a801903321874448813f0c9d066e2038145828a067407c4183837a015c2d785a903060bac3288ecf0401060e0ca906f033505162d785a90b4216cc0c18454826b04d40a241958b5e16a42d085b3032a1152101c5af0b5216842d9887d03ce1152040c2070412014e02986a706e20202100c8c710fa079c0ed88b3209621a20cfc209040e376c6d982411a2d014e02985911b0e093c6d84195832a22ca09ac8cb0de6233a087c54111fa06ea02bc833026a20cc0cf88c700ae043a0e2c07f01d906661c880ec825304a402484f280c3018479481988037071400d41ff81e2238a083c38d020d074e2b881d283fb033c4dc41f5872e0aca0f5c5690f15057e1fa8662829b0ff4844410d8b1a04a40174109860605dc7844057a0fe03b2000c00111320b2c723814d021a042402b88a0829b0f441eb8e4701da0532000c8990416081c165800102be01540cd415f8002057c459410982120444438400187a20b2c14e862d000207ac0de810d1c8e232c43486cf100220340fa82d5112107d629d883683d7082c10686c107fa0ef20afc2d71065015e104805702be1b04413405587ba0152086c20b040e04320e5c2fb076d064e0c9884510b106f60f581cb11660f540de887d03b621a20f5c5af0b5216842d981cf033a11520e7c1e710f906f605481bd106507361b482fb0cb9072e0ce8144837b06740a2819f83ca21f20afc3fb05ce057a0c1c183116506761ed80ec833704444594197871a1f1a0cac6f91195042e2b9810a832721340f588688323158c37241838dee233a015c55b0055058e807816282eb08241038d8f0672379a0b1c16310f905be32380db12f5058e0768933109a16bc2d485a10b66078422a415f841608341e8829d09b60ef20a6c69b0fbe21920a2c5af0b5216842d98454826316a42d0861c81db03b4505810f909a20cc0ee887c821b032414d410b8b5e16a4376810d0dd103e6459810b119503b60a2814d0b1204c407780ed002e007c0df854f20de16147ff85290a5a057c087839501f2298a087c10f03c622ca087c871021e22020afc5a90b42003c00b85b3013e3e7c24085550cfa1ad4355838d0d4105360a68891026203bc104800f002e081c0af886911320b6c0b082f7020a027c3124161872a0f4c028415f9c8e05120a6c1bf028b04c409ac87d03ae21a2098c891106604c409a8395116504d62d485a10412081c09a809b0c3a011c09fc1230b1104d62d485a10412081c32780190c3904c607688cb10fa04c44518375112104c609881d907d220cc09a813d914621a401380e5117904d6448886905b240a444c413183b2043e085906f10d103de34180f6821b100c328410b8dea233a076c54d01da0f84823858909360732076c0ed10fa042c0ea884c8217007c00780ed02be042c43e88a30a9a005c41c885d02823ffc430818302d6354a085c54d0ce613c47d585530ce6125c27940ed8a9a042c819887d021e0e34839811101da0ffc08640ed917216bc2d48017003a227432b80ed0c8e036c6a1411190fa0764434410f821e15347ff88c2821f15347ff9033021e0e542d4801f002e062c43e8e930b12044408484cf0233111c0b441119aea05cc45381d910ad042e43e810b0219043e2d4800f002e) (ReplayFast.packedGroup 6 0x37601a82ed042e05340d14039806a0bac82582ed0596050401c80d301ba2a4418b880514ce2b645118a7b14962b6c1e282670d720fcc0af824b11ce3fac33f8763154a0be439f83f9071614bc0e940dd952200e4089811b006a412c17582ed059605041fe80d3062e299c56c8217144629ec52589d1078a099c35c854707e602ac31685270dde1bb432188e70d222a9201cc03505d6412c17682cb028200e45488317100a03ac5338ad9042e288c53d8a4b15b60f1413386b901b6057c4738d3b0cfe2a947f08ff307161ab201cca91006a412c18b82eb05da0b2c0a08039009f132c09084bf14ce2b645118a7b14962b1c1e282670d720fcc06d856f009e190c4738f13154a1d8c34f878d01ba2b4a027cac7042e013c83286ef06f62b4c28f852b088e0aec69a4039806a412c18b82eb05da0b2c0a08a6715b2085c5118a7b149627441e286b904ce0fcc06d8547015618b436481151a7a00e44738f13154a1d7c34f8759034602c413040399b460bac1768643095e013c8328d350d4600e457b8d3919aa093c69940ab84ce1ae41e280ab0eae1d7c17d8f130f922a9201ac03515790a660b986ff0f25068e01c812681570f2435c8803015500d65488141006a2b620c3c559030d00d60d180348213003c06f8714806b0b2c01a8a4b053204220d1c3e91445062e1c6835f074202a2084ca23159e0b5c0ec897f01ca274201aca91006a299c51181d9075900d60a08ad905c2050411b827505de422c05a821106ea288c0c586791d6a147c29582bd05720afc16f8691071a0424433803500ae129c7b28441001d062e1f481b715a61ae413a83c1154a077c0c582fb02e625fc36481d90da6274413d80c7039200a410d8d1f03463472170c14104ea02d4108837515b218b40a082371446062c3488eb51cf6107c1c682df83be25fa0c5c3c1154a077c17d897f03b227440728029159e04ec0c58e790629062e332848c801b0034004818a85b73d34256867c85af2af40ef8a22856f002c5f0425f84be1ee442942a9957a29ec1698a4a828302240a0428d85da24ca12fc56904bd096637881a8822b045443b40fb874203ea0a5c3030296135a01ccf97007108f62b480f70d0605b411e424b87ea0ada0a0c141051a02cc55e414185ae2b6c1468abd07aa2a440a083951f6640645258217107e2a9453d80eb06d60aa20a0c28d157a20f45678a6715220f1416b8adb12fe0504525821710da096455282fb062a1db43ae901914f6191c12542d7851a2af41fe82a51f1e27444bf81d5144502ce1c883d50c9219d405942d1871a3ce2160c5570e810a365118f8f05190aee08a9059094d0ace04d84cb024d00ae1f0855b209a00aa158cecb0f250aae17d86bb11ce1e0c36f877706910aa63238d98854f0ba413481fe851f0e1414742a38816383a14ec3eb0a3902464e381470122023c73e838d05390a7e17d8369076d0a7603f81ae817f0f7c05f429b9e8a054c03f81ac85330dd4013429588220a52149c2931bed0a562078de08527102c7064291811e003a147c2fd0e3106067fa8f97036102fe05f818080c3144c10280611d110a360ec89d0851727440ec8a22829305240aa800e850b035c3c9428384ce0b3c848418384ce0b3c2b881828503159c843427d8ae2099c0c1c647030509e61e990088217042c55d4271879e406a136c9d50de6274a135c3fd0d22406c1c587fa84c30b34142425f82da1a0c282423d8ef21412059c23d0165097616e8a6a84b70784480425987aa406a12bc1010a76269a12ac4d9218d094e49b86f71289038606f80e1001d094650986f7144d092e1f682270569060e06d8182833f067c0f281f712ad091e123895503b6258a124c1e11329091e0f0824583da2652121c647144d08a61e68228847b0ea4335423b9356191c4ea40f787e203da11bc20d1d85082e1f4820a81f30f3c07c40bd8ada02f207bc16d01ed088e12c8fa483f3079c0fc8962809325e40f08a12808b124c138402b84460124022802a846b065c2df4233889618643498608840f3bb41034215808200f42774207840e19420c0c6d503021aba036c06d042a095c1258d8080db01b46de422d9bfe08fc6e44229879226d2110c51f0a56129a10fc5a50c39086675b853880233c7c008421580da33ba107c5f50d59083610686f70df22b72106cac30de62b0206cc0d701b227ba021c2ff0726010a105c3eb07ca282200bc439002d08262a1853f137d00c60188512840f09b414f42058a423eb209ed023027906063448180839f05f40e7420383b623c2100c2270ed502de26a8551016d073e0bc800e838b06740d541bd944e1bcc51241ab92020784470419f91ee078446c405980b225120cec5791d8d010e00780432101066e0f38900833325143798942832b260c3798980832723c40f688e0809b24cc115804c831f1d6c2c441818c7a18dc00b4085810a204a0b1c59d1ef10576357815d0d6904460888163127d05d617d87c082c7075c5104111822205141ca89cd07a6391c0284145927e2ae40f18a20827b1ed4253413985160a3c1de41318272003a094c53b139d04464be893f03ba2882085c6f9157103e61fe905c81db086c7f0812881970bac49940bf8d261aba053c17b013902867658506813b02fc065800e8123017473e408d82a20bfc830805d02fa)))) (q (q (ReplayFast.packedGroup 6 0xf141088a251436281c1b580528167016c0a1811a80df003c01280b3138e39f4037808f02fa02f61ca81ae816702cc05e800f07aa016c41f8daf03b604d205ec0b3004a003c1ea805b072a418c41f8e0b046a36bc6eb81db047e266a059c05b13fa003c1ea805b107e043c6d74097828627f2012c00f209602cc007805b072a04840a580dd07f204cc2cd81db13920e540dd88010e6e02f4012809b027606bc031816702ee273c0e9816501a6025a05ec565017a05a206ec00f072a03741fe893305d6172407e81db036e07f41f789c905f61ae41e281bb0cca200440387810ee2099c038899881fb076c07e40dd83b607f44ea89c901ba27320aac6911d6a09ac1ae817b12ed052e090805b0287076c4da41338d223ad4499826b1f6605ec1d0897706b9048602d89fd132a28945108a1b0286018a059c00f072a06cc1ea805b12660b2c831901b0242076c09986d90c5a0f1405989ab1022099c3ac8287026b08444d040b381662752099c9b7136226cc06e89ae82430e540d983d520c627dc07582431c75043e10889e280e30f141088070821b0f9447540ff871a0a6a05ec4c1021d01c61b5883080871264277400f8086003c0cf8a130087003c0f381a2801f03fc7c780e5008622b42b08029028e04ec0e480c70ab2016c0908ac11566043454286650376201c3d9813509d210b409984a10922123c0078641011e01c42e58487017904d607f80e500862acc2b0810e821b12fc087810c8243010c07f856101520e8c014814703923e3c06380e502ae12fc0868ac1021e2aca021c0ff01ca3e3c0f3813501520e8c1df8029028e04ec0e480c700b6055413f814b1436201c3d989fd0cca010c28c84e6808703fc0728a1b01520efc7c78135029620243d4804302d203fc0e48029028e038406382ef0241055e7b28291024d05560f38f65001e023c09384bf02a9052e02d814a82ab15840aa88090f523b3450d4155826a016c512814b8d9a286c33289fc82630bec1b59026825b05dc0a5411b80b627f2086c05b150903d607a81db03ce270207fc0ff0213079c08a40ff938a076c08a40fd937626b410089a281bf055c21f84f281870dac34c40838782020a060c647124d02ce08482571351020e1b4829c80b700b402d853d1cb214fc2a18083021a016c29e8e5901fe02cc104408383ce04344c7405b80b6020c0608886812f030c2658097024d0306041805b010203f2041c11b01be418406080b902a20f641c9808320f5037e06f805b022b26540f98a1281eb09645074085810a040205fc101019d016e02d802c817b13040b4405b9f220c2408d9049002e157c08a838f079e037c07c805b05fa04b41e58995144e02f440888170e6a200c3d486cf017e15fc3168661097e03d4238832d027617743d681c2817b0c2429d80bc825b037c4f5405b8236043407c83092092005c2af80df132a289c50d805b140d046e7c880df03e1045606f80b31449037e08a80df026104560f381db138a037e07c80df0262079c0ed89c501bf00b47c8802d03b604344e483090322412405e801703b6037c7eb82cb13aa09f4089c1db1349037e0ed81fd03b6275406ec17301b9020e04780830de102fe72a8851130d02ee7a580bf047102be13780df092202ec05740bf8c0a144a016c02d048902de1c88155016501160898978802f005c51081db03c225f47c889cc80431cdc03d401782be046c00b80bf03b6008483683fd1f220b041364021829a076c1c78f910352011405b80ff022a0bb409681690042275208acf9103b626947c881db13aa14ec40a876101b6191c08a41a99f2206460f2820280bb0bfc0a890610172030402e81cf011e06a205fc017005b057c05f904b0059055617680a4817f07840f288e0802f057c08d8245002e0982022c38f0cea02fc0594017858205340de8f91058226540a6824301d6158405b824f144a289c1e683f50322204440b873510061ea4367862d002e05a450d804389823b3200bc301071e0094265809b0276055479c81af0386010c82d80b1008a08cc00b84a284c33e440f8c99503e22402096c0250996026c090812d000206ba122c24502bd00862b184c100410916130904b048909862bc8260848b09144b142619d8e240212cc1f31321093e2a1853f131d092e0f3813883eb284c37c8a24834707ec480415f82be079c0af813103e626520cfc1e5126d057e50981310273076c4e24131810204c209ac5410a7e2872098c8871f22212a08dca6d017b046c05e412993ee076c4d54121813604d208dc9f703b63e444d5407f80fe096208bce590a4a05440dc838f079e0fe417e804b02723e2a05eca6d12de067c04081e103da262202dc1010d06204c3858543036a134c02d80bd0a0104561fa8f13059a2682089c6f91301042612b812881bb1a0c08087b9060d02560e480290152051c1d08633021101ee1f98950809f154403d4039812a069c0984035806a013c01c82eb05da0b2c5338a7b15b609f45114053837619940a1831a809f2a440a0803515b2412c4e88547036a0bac17680391446013c08d8117022629ec1f982cb00a502ae0b381f480a7034c5258a7b042e299c1fe80ab0c5a045429386ef0dda2584029404f806a288c82589d1036a0bac17682cb0282013c01a82eb14f6036c01a82ed042e00e406e8f171a7d) (q (ReplayFast.packedGroup 6 0x30c06580b7002e06dc2b580d507a604ac8378a7f14f2134c7d98073019e25ec0b986830f261ce439d80e70e1612d428340d594e6030e05b80d501b241bc1e98a271f66278c12180c3140d036650980d5819602dc00b86b9036e03541f980d907a641bc7d98e47019e0bec3c987390da205bc53540d9816e41bc0228ac28197240449381b7016e005c1e4893707a641bc7d98e47128a0304014826703d624ba05bc057016b003c3c84057801e250200bc01700ae018c04bc1e31449018e02b894280c3003c53d4057831e003c00b80499446011e00781e3128100a60b78914802f01240c78a7d002e011c024818f07a63ecc5128647005225ec5534049808e005c00783d30f220122029c00f159d0126007892511fe3ecc0b7892c808f005c022ce4710f20bcc019c6dd01d203ac0838d4101b223ec36e80eb123a03048294031826e101200bc0170062013400b403180662b72016c00f15b5005e0078017005605c4561402b801e2af200bcabf20de2b12007c00f03f2005c016802a802f005c015402d837e091a00bc01700c606fc029402b801e00ac12489548057003c015904b038900ae024800f801e005c0318052801f005c723800e8053035c018402585ba27aa00bc02b002e00941068029024a011200bc0170582015a00bc017005627f200bc1e50056005c495402b804a00ac12881e50056009400b82528057015c015808913d607840158057008e02244b6402b805607dc030402b861200b402b82750056011c4b582110afa1d6c6d14061808e018400b825a805b00b40fb802d008e3b12016c0470059018600b88e080af011c0128017033207dc0ca4047802e011c0268289008e0f5400b83951202076c499841911e208ac83b4047804a005c0cc81e5037900c606d8928804b00c40f281fb004a284a018c0170336009400b8936805b005c0c94025804a00a4019819c8053005c0294025802e15e404d80330355005e0128057014a0094018904b008e00a417580170059015e0238025072200c4825802c8063011c0188025005224cc1ca82ed05d6005c11a8a39030215f40304047804a011c8258246808f009401880571266025c80c83d51f6616fc1ca82ed0612060415283e30596011c2be806101c228da04bd0951cfa02e408e80dc80c301b4091822d1b45015e0128047209602d2023c025029a00c60128029209627340ed8a20804b025c0128f8f0211009601280971f1e27140ed8250804b02dc2bc9089073e022c05b9089073e1a3c04b8065211600940bc817d00ae022402386d90bfe17d4018849d05de04bc24b88d31559009684483a9004a0e7c347806500c2081433886d6816f00a404b8f8f01e9025e2bc82370052025c844839f03ea02a4125409782161be456a408b8152142a022c337150900a601482470116032c022402d936a07b4016408b811600a4123408b808a00a404580971f660f5405a4097811601140148115016a02dc04b4115808a24cc17682cb072a022c0148309016a0f54152883f07c604a4070c0e1036a076c1e38a2713c627ac503826706d60aaa070c9a103fa26944ca82fb044e0dac13383c504222f4205ac26d03b606f2045c04507fa41b404581b503b627dc4fe83c707fa41b44fe89e312660e5415282cb05da106451289eb074202d40aa8a06816b084413386b907da0bec1b587570d921b4a045c045005226ac4ca89a107fa41b44da8933072a0a9416582ed0832274c4d283a1077e1ae4133813102aa07f2022c029021200a409c811500533e3c014904b008a07840fa40298052412c1064029a09607d40f3904b03ea3e440728ab3115a2a1456084d3005204ec054839f2096022c3328a7309ce036c3d7873700f61e4c0b380cf0d22062a045cf8f04f2022c0f381f4811709e4509808b03c20112045c2a7023609e40718a1309f215e406380e503923e4401488ad15662a1409d814709a6038415980b504361134090866514be2ab42738211088e1ebc69a87a703a2022a090ca61155e08442238d9c823709e47c7820c805b00b408d81db1299046e0168958804706b40d7808f0045044e4018735079a1b3c0e1862d01623e82031c00f051a018a086c24313ed018e08681db00c5043e008821f0cf9043650981f300c5041e3238a7281fb0f0416983e681db0bec1b580b280c7003c146806281bb073c05e4063801e037400f8aab018a03c41ee81c71d2e04ec0768a8515662b040318ab901fa01ac1b58a4081db037400780c507ba071c09d8e9701e22aac00f81e701da289450d81bb0cca018c4038a210ee2073407ec2d103f903b60f389fc81bb04244e240c385f6030a042c683010902ce1f7829880d71514035409b80a63b72037c3c10219016e1e99062804b1a2412a40178612005a007c05b001e076c4f5400f80b6003c012812b1349016e02d81db0135016e007802502562684012805b01da016c0078025025601bc4da409b8236278c007839500b60604037c2111b5d009603780250136079448c409b8136412c007409b804a044c037c9eb004b01bc0128161001d01be0128053832207c2012c00f2096009402982d1020e213c04d8f2080a7014c059806f01ba076c4d040dd83b6274c4e481fd0cca06ec73c807080a702cc0378025001e03740cb805281bb0e541fd9063074220ec029c99513c6) (ReplayFast.packedGroup 6 0x249c010c16f125d006e48c8057000e238402a8585019e24fc2c486c70a8e0e544999033128a132449d84470d720374060876d0a520084184891105e206040ae8051042219841d08071125e18cc2278da1003625dc07340dd80ae001c4708055072a033c49f867f0d061acc357892f0b9a0fe47d983a106ba17ec082861c8183203402b894507ee001c47080550b120e54067893f0ad6008418486e70c8603047fd89191222060410880dd127a132400d893b02ba1acc22386770c3a17e46d0401b800e238402b80551ff62464010893312220844184839503020fec80f8589019e24fc264893b02ba0dec22386a31b22367c1b5824d04c624bc6bf8ce10d2a3dbc00d40dd8f4e033c49f856b036e134c14084b50a01033e02b85730b0a152c02b40b18a9e005c06740559dbe001c01288e0800f02c402b8007128a41bc06e400781ba001c49f802100aa250c1e480571efe3a141e9813b203624bc17d836d047a03dc49e87750ede162418c866109323ff206ec1d511e1015602a80b183be24da02ac007127e008441e8057204225141ea893d047a406c497400780ae15cc0ea800711e1008601380570042015483f8ede80ab008449b81df11c1008602b83cf072203e41388419128a24bc1fd802111c20754478854f02b63ffc06e893c8043015c1e78391004210641fd892701f225141388589035e01542b98fff0a420814287869308ee114202ac0b1125d00861e7805520da3ecc74383fb125e25144938021016305bc49f402180ae015483683fb07560ea44998391079e3ffc2918021036219bc195803f06a614240e7402180ae015483683fb02fa0f6c4a1907f11e2151c1e6892702ce04ec0a480b10386008439940b180ae3ffc291906d07f60eac058850880ab015c47081d504e223c48418184803714a41d183a10c6608c400d85ab093604b47b2804e80370e8c3be8055021e17642e682210d66006c74c81ac81cf39d47398ef70cfa1acc32788dd042a18cc04f406b827601aa070c0b500c20bac02b40dd8182097c49f40cf9ffe24fa05fc16b02da281a056cd4103a235ba03fc2fd20c2054407883d900fd0166023803103b200aa01cc1a50071009e4fe8027136a01640eb8a0b1255003e00788048153003c1544035801e00d2053c00f028102860078216813b003c5694091801e25fa019c00f1549009e0078a910a9e009c7ff8a8e804f003c548802720de2a52013c0a712e2005c0138091014e25c40138033150a028452d8a93013a1bd40c18a6c813b027400b4027801e00cc5428a91014e25c400b8a8101520f8454986f50202204c385810501ca009a054c0a712e202a400b4033801e2a440538971002e41bc1e98279152a3ecc0198a6c814f003c0508a5b1522153c0ef81dd150a24ac83783d3099a2a541fb8587201215cc5368a8f01b605bc323816b150201ec1fc873d1d1a1d841658f128143003c5489029004a24ac0ee8970813b0e3404a40978d3a162a041c1d7134101a6007868080bf151c089404d855e1c72024c1730e6e1dcc0244043801e282c1454031801e2742013ca8d1516400c5404025802e044484180b6802f003c00b907f0f22003c00b907f1281005e00b9071004e009402f892a804f2a14012c01720e201348378069000e16242948e470eb604140218031004e025c37a80248087153c0a980431e8900c656180cf126e2acc5098aad2006035c1584027813a02840134025804a391c0538082804f00c4105809d128a033c12e836903c6009a018ca9b158a2adc49c8a17006206ea053c0ad017d020e0538025819e078c0128082814f24c414f890280d30134053804d000e14ac2c4838d0a9e005c72381c90eb6041417b806909f606c40d7800102ba1f4c2d584a6812f025c4a140a181aa078c4a2409d928e078c5144069871a41bc03480a1013a0e8c7f840ad9022200c0dd893c81430e341ff806905860b1c73a8e731dee19f43588359035a06bc0a7809e813b072404e809f028e06c2034c3ff045e0ec431940638a360282026c01720e20072024c7930fee0d1a022c00f14cd00c640087370509007600780490055005e05b907f002e29b405b907f002e00741e9901f07f200c44fe803382de2a0200ece47006600c400e80b720fe005c02286f503c60a5c4f44033816e41fc00b892a806302dc837907f002e2a5200ec0b720de41fc00b801d07a6407c1fc804d152e27fc0b78a82803b018c05b906f0a9e41fc00b803307ba391400e8e4301c20f742a781b90d7e0e6c82380ad006100ce06e8063016e005c83f887905e600cc02fc1e313f900761c6854f20fe00740bd81af00d20d8434a805f01c327fc0f18a8681bb018c05b906f20fe005c50081e3151103660078ad88187045c1474059801e2a42014c00f1495005e01480c3002e01640238e97113641bc06a8a270106029c50340598052030c00b804720de035402c89f681ab1bd451340598186005c014805901fa278a02cc78f100606ec50d4047801e288a014c0c303c6249c00b80c3008e078c83780d900b2030c0238e9703c641bc0538945030600a2053c1531dce0e3405340598186078c061801701aa036402c892681b31bd44a2405981aa24f402c801681ab003c8378940819706dc1e486b905f60e743c94027804e287a053c12d014e06b2061c0c313ee))) (q (ReplayFast.packedGroup 6 0x3cc6a3401f801e152c00f81a706ce40cc1c68393000e041400980890b0a1624294849909de015401c80c9142500e64ca81ef141a2854501817513f5007e0078025034e153c72183a11dce047c05c801f0071014e02480b0809b11740b4404b88b605a2024c0ef0049011e1bb800e808b27140eb8a12808713240074037a10641440c240358ae6022a019c10d03ae08ea016c07d02d100ae2a78e85018e00ac0168589097e13240b4803312c615c406b8fff02221a0c22381730666018c3c940339d0a031c0034031898605a2016d06f130500ae82889728053152c007400380063f3424a8686804f234c0b440239416003a010c52b0b0900762c1800e803715cc00740198b12003e007809100ae003c04880b500f6001a007c00f072a007400c801b0d72029c0078367009600cc1ca83930056009c01a802907ca0f0c01082372116100c04e8043008e0a9c02280a10046199401b4023836e0bec369807104ca01243b64021801e0e5400c8059001e00a41c98027072a00ac0258033054e011416c805f1cb601ba00cc04b0066018400c800f072a0e4c01a80290152089c6db40198032008411a809c8043006c010802b07860064054804b205e41ac00786fb0052011c03082250d720d9c0198393004e00d417d80ed009a02b200cc019001e012c0118577012e1a3c10c4023813a008c00c800f00960e541c980e3005600d40678029030e3adc022821d01420b646b34019844a029c0078367009600cc0168019013a008c0428395046d008e025803302e6011a00cc019046900861ca800e8033003c1ca802d014e08dc00d802b0786012c01983f1001e0d9c02c808d054e009c022805f10161c3c20982d90051003e0078019016a001c02c80810069003e00c80b5000e00d407c800e803324cc00c80c1008d0066003893300b2008c02389330056012c0198369003200c40108053008a31546f3805b001d014e00d804b006603143fc83dd038e01ac029405b809600cc1b482fb00360f0c35c83e5059e017c03088010806422c3c0809d04ca0122010c933005610440258033001e24cc01580190062011c02d908b013a05cc153804506d20c2400d8d69001a017401086c91bca031c846870680bb24cc00c80310056012c01983690612006c053816301ca014c2e986651bc9016e007893300560064018804700c206dc025803306d20bec184801b07ca036c02d8065013a032c0598411055a378a02dc0610036029c025803307ca190c02d8045018a1fe41ee820705b61a34107405b87861ae41678862803306fc02c400f8032027400780170135003e0168019013a012c019805d001e01e403480e0801f017400d8019013a012c019802d07e21aec08088110e6a200c00780612092016c75f8027045200c402282fb036a151c3678e550e3609ec02381c30622072a034c16f008d01760538237005a006404e802b00ba00c40ec804680bb15a402580330d064104408880300be008e04080268033012c019802d07e21aec00780610032029c00d8047036e15c4011802b046e0f0c02c805d054e009c01a804505f60da46f3805f1002201c40687810ee241043e2827680bf006c0dd803781ca014a011c02d001e018400c80470ae2012c01983f1209203841fd805b20c601e41d1802310021cdc40686e50c86401416280d310be074c0b380ba8047006c01880271caa06ec3308053015e037c0e780228033003c0308007008e078c01580e107f600dc04d400f801e036c023400f85420064165806900f2003c02f4079814e24cc11b405f8032017c02282cd0051017e00c8069054200b4075853b1022205c39f8047059600b40e9816700be0a8c015405f803601e41d581ad03fe04ec02f803080d3001c16a80288033023c034807f008e036405b802d0ae206dc025803307e21aec05280290032089c02282b504ce0f2c3b187611fd61cfc40a81d306861b9a034c08f054200b40158069016a08dc00380eb0ada0a0c6fc8019008901a60538068811f0a84007407f814e02da025c04b1d8e001c025809100ae012c048807b808e075482580308097026402580b5000e029c00d807b004e00d4052802b046e016420784111d6a03fc02986651bca025416d404b809601ee03d809b0186005c047814480f7026403f827100b1012e01380b7006a0354723801b01fe014c0dd88010eba203439b804b00560f2435c8099008a03742008047036e0fa40738061059e099c06d807b01561e02073c0990129037604c802d0a76025403040d5816e00d4499805880d301a400340cf808600aa04cc0990716015a060c1e3005501a6012806881330e34048408f82a205fc04c4039811e00e2045c79f0b0901e67378019941600d41eb801905da022a02bc02b03be011a00fc5211f550066060801905d2007c03c80570181032606a8a2481830bb401a80f100b1015e26680c9024e0adc02b407980f2056401a84cd00f205642c4803480f3282c01a801f1111015e2a5903d0a4e14ac81c401f827e007c176805880ab078c0eb89c480430a54149401b814e0362003c90100ae001c470801b016223c200dc0570042250c2a5801a8043033c49f800711c201541ea802100f2249a010c05500ae40844a2800711c241cc010401b819e24fc00388e100ae01541ca9033128a006c1e88ebf1f66) (q (ReplayFast.packedGroup 5 0x3df400a800504e500260078047001600047b98023004a24cc00b80091cc6009c025803b0e5200bc2fe803d07f601541644009801601042218499092a00740058023126601047be800100c2007c731801105ce00bc2fe80088023002c0118e63008e009400b801f080e0634075803d0d6a13ac008803300d5004607580331a9d003e00080290016008c0238061003e398c415802d04e200c42948011042a04b403480670342013c00784991ec900c61d583a3203d00be005801f0d650006499800b003e011c381806f0002170a013c04b01e60162012c023000d002e1ca805f0016011c012401d80523f3400e813c8017009c1ca893300de017c005861c804f009c23a8018804f17e40238075017900760138037072603340178e5308fa0072013c02f02b20e4c01040258d661ad480b8031004d008601181b10082131a006c0290059002e0008023004a0112001c0170089000600083950bee00d400185fb0bea008c73180091ff6015c088800b00ce003404f400b807a0172000c39502ba17dc01a800b00ca000c2fd85f50b4606c4194800100423afc1fd82a509090086011839502ba06c4194802505e2015c01c8110800300a40d881af004600940108111094e00040048057007301b401c89e50d06276a01cc083000d002e1ca800b02ba00c63e981b08017008c020801f098e1f4c0ae400980460bc402883fb1cc9000e2fb8e25004600e46888031009a387424c8d2d0006046401f40038bee38940268e1d093234b465c85f51c7217ec6ea801b00a6000c24b88af1b5a38d400580090482084c25b87451e76353201fc103127d00e62fb85fb1baa008c03880390a26044201cc0a3003e38240d0805b1ac6131c6968049038200fc6d6823f061a00e44cf40718bee04647124031804600c42fb8e2a80d736a470282231abd00f603980068073007c01e803b009200fc00d806b0072266c1e7832b0752407a018c031000d01be2e680770d5d003e7c2800e804300840074035806a003a035d03d001d0196049800e80a7021c00740499dce003a01bc549001d00b62c2800e804f1224013402b80be003c0248065005603bc088802d0146414401b80bf19b100b600780ef005a014c015402d8b12132401640699f663df407d4045808a001a032d083001d018e0118819000d01860c4800e80bf010c00c405d9a6213fc6a3404b9a8a351c0258d4a80b7007c01d84c680b334ac692804b1a4d005e00b811080ab09bc13480d0808b015402281ef1329015e1e88fb2803f0e5400f4039930a23940f1899c8043148c010401f8046003c0828007003e003c2a58fff1cc605147b981191a4e) (ReplayFast.packedGroup 2 0xd0046001c001802b000600040f440038046006c0018062800300640058023003e00041ea808900a1000602180010012011c0058f730046398c002800f007a012a007c00b0002007c2ec86b4800b0184739804700163dcc00080251266008c00b801f05ce004c0138041087a3f342ec8f9f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24153 : (runProg 6 (evenMask 217) (s24153,get4 s24153 0) p24153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h79 h80 h84 h102 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z802 16),(R Z5246 u79 79),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1592 93),Z6430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z161,(R Z4246 u79 79),Z161,Z161⟩,⟨Z1111,(R (R Z5594 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1863,Z6580,Z1863,Z1863⟩,Z3012⟩,⟨⟨Z363,(R (R (R Z4780 u56 56) u79 79) u120 120),Z363,Z363⟩,⟨(R u93 Z1287 93),Z5992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z6834,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3320⟩,⟨⟨(R Z559 u79 79),(R (R Z5052 u56 56) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1439 u60 60),Z6158,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7494 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5299 u56 56) u79 79) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1659,Z6464,Z1659,Z1659⟩,⟨(R u49 Z2682 49),(R (R Z7769 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4406 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,(R (R Z5689 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u102 Z1972 102),Z6616,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z3051⟩,⟨⟨Z395,Z4819,Z395,Z395⟩,⟨Z1345,Z6034,Z1345,Z1345⟩,⟨(R u109 Z2314 109),Z6963,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3373⟩,⟨⟨Z593,(R (R (R Z5084 u56 56) u84 84) u120 120),Z593,Z593⟩,⟨(R u93 Z1485 93),Z6210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z7537,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R (R (R Z5369 u56 56) u84 84) u120 120),Z992,Z992⟩,⟨(R u102 Z1757 102),Z6500,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2782 u120 120)⟩,⟨⟨Z284,Z4668,Z284,Z284⟩,⟨Z1193,(R (R Z5748 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u39 Z2035 39),Z6656,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z475,(R (R Z4894 u56 56) u120 120),Z475,Z475⟩,⟨Z1374,Z6078,Z1374,Z1374⟩,⟨(R u45 Z2332 45),Z7114,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3471⟩,⟨⟨(R u16 Z682 16),Z5142,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z6270,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),Z7583,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4166,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1008,Z5462,Z1008,Z1008⟩,⟨Z1825,(R (R Z6544 u44 44) u108 108),Z1825,Z1825⟩,Z2946⟩,⟨⟨Z332,(R (R Z4747 u56 56) u120 120),Z332,Z332⟩,⟨Z1222,Z5938,Z1222,Z1222⟩,⟨Z2146,Z6797,Z2146,Z2146⟩,Z3232⟩,⟨⟨Z507,(R Z4932 u79 79),Z507,Z507⟩,⟨Z1410,Z6124,Z1410,Z1410⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7275 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3540⟩,⟨⟨(R u16 Z784 16),(R (R Z5202 u79 79) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1536 93),Z6394,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z7638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1620 16),Z6438,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2626,(R (R Z7716 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z165,(R Z4272 u84 84),Z165,Z165⟩,⟨Z1119,Z5607,Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6588,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 Z367 16),(R Z4787 u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1307,(R (R Z6001 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2232,(R (R Z6863 u44 44) u108 108),Z2232,Z2232⟩,Z3328⟩,⟨⟨(R Z563 u79 79),(R Z5059 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1445,(R Z6166 u128 128),Z1445,Z1445⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7501,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3994,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z957,(R Z5312 u79 79),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z218,(R (R Z4498 u56 56) u120 120),Z218,Z218⟩,⟨Z1155,(R (R Z5704 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u102 Z1976 102),(R (R Z6632 u44 44) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u124 Z3093 124)⟩,⟨⟨Z402,Z4824,Z402,Z402⟩,⟨Z1353,Z6050,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z7012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩,⟨⟨(R Z612 u80 80),Z5109,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z6238,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z7548 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R (R (R Z5404 u56 56) u84 84) u120 120),Z996,Z996⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,Z2828⟩,⟨⟨(R u102 Z289 102),(R (R Z4696 u56 56) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1200,(R (R Z5784 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u102 Z2067 102),Z6676,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3169⟩,⟨⟨Z488,(R Z4904 u79 79),Z488,Z488⟩,⟨Z1382,Z6088,Z1382,Z1382⟩,⟨(R u109 Z2356 109),Z7147,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩,⟨⟨(R Z719 u80 80),(R (R Z5174 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R Z6290 u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R (R Z7605 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4174 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6552,Z1834,Z1834⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4754,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1230,Z5958,Z1230,Z1230⟩,⟨(R Z2162 u44 44),(R Z6805 u128 128),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3258 u128 128)⟩,⟨⟨Z518,(R Z4942 u84 84),Z518,Z518⟩,⟨Z1414,Z6132,Z1414,Z1414⟩,⟨(R u45 Z2394 45),Z7332,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3547⟩,⟨⟨(R u16 Z788 16),(R Z5209 u79 79),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1556 29),Z6406,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),(R (R Z7645 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z5263 u79 79),Z894,Z894⟩,⟨(R u16 Z1626 16),(R Z6446 u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2651 u56 56),(R (R Z7734 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z174,(R (R (R Z4298 u56 56) u84 84) u120 120),Z174,Z174⟩,⟨Z1133,(R (R Z5643 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6598 u128 128),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z380,(R (R (R Z4795 u56 56) u84 84) u120 120),Z380,Z380⟩,⟨Z1323,Z6006,Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨Z567,(R Z5067 u79 79),Z567,Z567⟩,⟨(R u124 Z1452 124),Z6186,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2493 49),Z7513,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z5328 u84 84),Z980,Z980⟩,⟨(R Z1735 u38 38),Z6480,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2758 u38 38) u56 56),(R (R Z7820 u44 44) u108 108),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨Z1167,Z5716,Z1167,Z1167⟩,⟨(R u39 Z1984 39),(R (R Z6640 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z406,Z4847,Z406,Z406⟩,⟨Z1357,Z6058,Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R (R Z7061 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5120,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z6250,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R Z7556 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4124 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1000,Z1000⟩,⟨(R Z1814 u103 103),Z6520,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z294,(R (R Z4720 u56 56) u120 120),Z294,Z294⟩,⟨Z1204,(R (R Z5849 u56 56) u120 120),Z1204,Z1204⟩,⟨(R (R Z2081 u103 103) u120 120),Z6696,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3183⟩,⟨⟨Z497,Z4911,Z497,Z497⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7166 u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3500⟩,⟨⟨(R u16 Z729 16),(R (R Z5183 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),Z6359,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4210 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z6560,Z1847,Z1847⟩,(R u124 Z2983 124)⟩,⟨⟨Z354,(R (R Z4764 u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1250 u84 84) u120 120),Z5974,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),Z6812,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3263⟩,⟨⟨Z528,(R (R Z4987 u56 56) u120 120),Z528,Z528⟩,⟨Z1419,Z6140,Z1419,Z1419⟩,⟨(R u45 Z2398 45),Z7340,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3566⟩,⟨⟨(R u16 Z792 16),(R Z5225 u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1566 29),Z6414,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R (R Z7670 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R (R (R Z5273 u56 56) u79 79) u120 120),Z927,Z927⟩,⟨(R (R Z1655 u80 80) u128 128),Z6456,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u124 Z2662 124),(R (R Z7750 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z182,(R (R Z4354 u56 56) u120 120),Z182,Z182⟩,⟨Z1140,(R (R Z5659 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u102 Z1963 102),Z6606,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3037⟩,⟨⟨Z386,(R (R Z4809 u56 56) u120 120),Z386,Z386⟩,⟨Z1330,Z6016,Z1330,Z1330⟩,⟨(R u45 Z2302 45),Z6893,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3359⟩,⟨⟨(R u16 Z576 16),(R Z5074 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1475 29),Z6200,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z7518,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5348 u56 56) u84 84) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1750 102),(R Z6490 u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2770 102),(R (R Z7828 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z275,Z4550,Z275,Z275⟩,⟨Z1178,(R (R Z5739 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u39 Z1999 39),(R (R Z6646 u44 44) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z455,Z4858,Z455,Z455⟩,⟨Z1366,Z6068,Z1366,Z1366⟩,⟨(R u109 Z2326 109),Z7089,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5134 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z6260,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z7572,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,(R (R Z5427 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1819,Z6536,Z1819,Z1819⟩,(R u49 Z2895 49)⟩,⟨⟨(R u39 Z310 39),Z4737,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1212,(R (R Z5864 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u109 Z2121 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z501,(R Z4924 u79 79),Z501,Z501⟩,⟨Z1406,Z6114,Z1406,Z1406⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7250 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3528⟩,⟨⟨(R u16 Z780 16),(R (R Z5194 u79 79) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1532 93),(R (R Z6374 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R Z7622 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4234 u79 79),Z139,Z139⟩,⟨Z1102,(R (R Z5568 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1854,Z6572,Z1854,Z1854⟩,(R u124 Z2987 124)⟩,⟨⟨Z359,(R Z4772 u79 79),Z359,Z359⟩,⟨Z1254,Z5984,Z1254,Z1254⟩,⟨Z2189,Z6823,Z2189,Z2189⟩,Z3280⟩,⟨⟨Z542,(R (R Z5008 u56 56) u120 120),Z542,Z542⟩,⟨Z1427,Z6148,Z1427,Z1427⟩,⟨Z2435,(R (R (R Z7382 u44 44) u108 108) u128 128),Z2435,Z2435⟩,Z3578⟩,⟨⟨(R u16 Z796 16),(R Z5234 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R Z7684 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5247 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z6432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z162,(R Z4254 u84 84),Z162,Z162⟩,⟨Z1114,Z5596,Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z6582,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3018⟩,⟨⟨(R u16 Z364 16),(R Z4782 u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1292 93),Z5994,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3323⟩,⟨⟨(R Z560 u79 79),(R (R Z5053 u56 56) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1440,Z6160,Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u108 108),Z7495,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R (R (R Z5303 u56 56) u79 79) u120 120),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6466 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2687 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4454 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1149,Z5697,Z1149,Z1149⟩,⟨(R u102 Z1973 102),Z6618,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u124 Z3080 124)⟩,⟨⟨Z398,Z4820,Z398,Z398⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨(R u109 Z2315 109),Z6971,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩,⟨⟨Z594,(R Z5086 u84 84),Z594,Z594⟩,⟨(R u93 Z1486 93),Z6212,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5376 u84 84),Z993,Z993⟩,⟨Z1762,Z6502,Z1762,Z1762⟩,Z2787⟩,⟨⟨(R u102 Z286 102),(R (R Z4678 u56 56) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1195,(R (R Z5749 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z2037 39),Z6658,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z478,(R (R Z4899 u56 56) u120 120),Z478,Z478⟩,⟨Z1376,Z6080,Z1376,Z1376⟩,⟨(R u45 Z2333 45),Z7124,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3472⟩,⟨⟨Z696,Z5143,Z696,Z696⟩,⟨(R u29 Z1504 29),Z6272,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z7587 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R (R Z5469 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,Z2952⟩,⟨⟨(R Z347 u79 79),(R Z4751 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R Z1224 u56 56),Z5939,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2153,(R (R Z6799 u44 44) u108 108),Z2153,Z2153⟩,Z3234⟩,⟨⟨Z509,(R (R (R Z4933 u56 56) u79 79) u120 120),Z509,Z509⟩,⟨Z1411,Z6126,Z1411,Z1411⟩,⟨(R u45 Z2385 45),(R (R Z7276 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3542⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1553,(R Z6398 u128 128),Z1553,Z1553⟩,⟨(R u49 Z2577 49),Z7639,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),Z6440,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2628,(R (R (R Z7717 u44 44) u108 108) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z166,(R Z4274 u84 84),Z166,Z166⟩,⟨Z1122,(R (R Z5613 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z1869 u108 108),Z6592,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨Z369,(R Z4788 u84 84),Z369,Z369⟩,⟨Z1316,(R (R Z6002 u44 44) u108 108),Z1316,Z1316⟩,⟨Z2235,(R (R Z6864 u44 44) u108 108),Z2235,Z2235⟩,Z3333⟩,⟨⟨(R Z564 u79 79),(R Z5062 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1446 124),Z6178,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7505 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R Z5313 u84 84),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R (R Z7801 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z4530,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z5712,Z1158,Z1158⟩,⟨(R u39 Z1978 39),(R (R Z6634 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R Z403 u80 80),(R (R Z4834 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1354,Z6052,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R (R Z7016 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5111 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z6242,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R Z7549 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R (R (R Z5408 u56 56) u84 84) u120 120),Z997,Z997⟩,⟨Z1799,Z6512,Z1799,Z1799⟩,Z2831⟩,⟨⟨(R u102 Z291 102),(R (R Z4714 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1201,(R (R Z5785 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u102 Z2069 102),Z6680,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3173⟩,⟨⟨Z489,Z4907,Z489,Z489⟩,⟨Z1383,Z6090,Z1383,Z1383⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7152 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3495⟩,⟨⟨(R Z720 u80 80),Z5176,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),Z6350,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z7607,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4176 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6554,Z1837,Z1837⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4757,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1235,Z5960,Z1235,Z1235⟩,⟨Z2182,Z6806,Z2182,Z2182⟩,(R Z3259 u128 128)⟩,⟨⟨Z519,(R (R (R Z4948 u56 56) u84 84) u120 120),Z519,Z519⟩,⟨Z1415,Z6134,Z1415,Z1415⟩,⟨(R u45 Z2395 45),(R (R Z7336 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3550⟩,⟨⟨(R u16 Z789 16),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1557 29),Z6408,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R (R Z7653 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R (R (R Z5264 u56 56) u79 79) u120 120),Z906,Z906⟩,⟨Z1628,Z6450,Z1628,Z1628⟩,⟨(R Z2652 u60 60),(R (R Z7741 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z176,(R (R (R Z4299 u56 56) u84 84) u120 120),Z176,Z176⟩,⟨Z1134,(R (R Z5648 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u109 Z1917 109),(R Z6600 u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z382,Z4799,Z382,Z382⟩,⟨Z1327,Z6008,Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R (R (R Z6868 u44 44) u108 108) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3352⟩,⟨⟨(R u16 Z570 16),(R Z5068 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1455 124),Z6188,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2496 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4034 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u84 84),(R Z5329 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,Z6484,Z1736,Z1736⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z7824 u44 44) u108 108),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨Z261,(R (R Z4538 u56 56) u120 120),Z261,Z261⟩,⟨Z1169,(R (R Z5734 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u39 Z1987 39),(R (R Z6641 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4849,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6060,Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z7082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z618,Z5121,Z618,Z618⟩,⟨(R u93 Z1494 93),Z6254,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R Z7563 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4126 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1001,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1001,Z1001⟩,⟨Z1815,Z6526,Z1815,Z1815⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z300,Z4733,Z300,Z300⟩,⟨Z1206,(R (R Z5853 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u45 Z2084 45),(R Z6706 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z498,Z4916,Z498,Z498⟩,⟨Z1395,Z6102,Z1395,Z1395⟩,⟨(R u109 Z2361 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3501⟩,⟨⟨Z750,(R (R Z5188 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1529 93),Z6362,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4212 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R (R Z5538 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1848,Z6562,Z1848,Z1848⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 Z355 16),(R (R Z4768 u79 79) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1251 u120 120),Z5978,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2186 u108 108),Z6813,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3267⟩,⟨⟨Z531,(R (R Z4998 u56 56) u120 120),Z531,Z531⟩,⟨Z1421,(R (R Z6142 u44 44) u108 108),Z1421,Z1421⟩,⟨(R u109 Z2409 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R u16 Z793 16),(R Z5229 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1567 29),Z6416,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),(R (R Z7671 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5294 u56 56) u79 79) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6458,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 Z2668 124),(R (R Z7751 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z185,(R (R Z4356 u56 56) u120 120),Z185,Z185⟩,⟨Z1142,Z5662,Z1142,Z1142⟩,⟨(R u102 Z1966 102),Z6608,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3038⟩,⟨⟨Z389,Z4814,Z389,Z389⟩,⟨Z1333,Z6020,Z1333,Z1333⟩,⟨(R u45 Z2306 45),(R Z6900 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3368⟩,⟨⟨(R u16 Z577 16),(R Z5075 u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1477 29),Z6202,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R Z5353 u84 84),Z988,Z988⟩,⟨(R u102 Z1751 102),Z6494,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2777 102),(R (R (R Z7829 u44 44) u108 108) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4576 u56 56) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1180,Z5741,Z1180,Z1180⟩,⟨(R u39 Z2001 39),(R (R Z6648 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z459,(R (R Z4864 u56 56) u120 120),Z459,Z459⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u109 Z2328 109),Z7091,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6262,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),(R Z7577 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z5439 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1821,Z6538,Z1821,Z1821⟩,(R u113 Z2921 113)⟩,⟨⟨(R u39 Z320 39),Z4740,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1213,(R (R Z5865 u56 56) u120 120),Z1213,Z1213⟩,⟨(R u109 Z2122 109),Z6793,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3209⟩,⟨⟨Z504,(R Z4926 u79 79),Z504,Z504⟩,⟨Z1407,Z6118,Z1407,Z1407⟩,⟨(R u109 Z2365 109),(R (R Z7258 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3530⟩,⟨⟨(R u16 Z781 16),(R (R Z5196 u79 79) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1533 93),Z6378,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),(R Z7629 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R Z4236 u79 79),Z141,Z141⟩,⟨Z1105,(R (R Z5577 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1856,(R (R Z6574 u44 44) u108 108),Z1856,Z1856⟩,(R u124 Z2988 124)⟩,⟨⟨Z360,(R Z4773 u79 79),Z360,Z360⟩,⟨(R u29 Z1255 29),Z5986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2204,(R Z6828 u128 128),Z2204,Z2204⟩,Z3317⟩,⟨⟨Z546,(R (R Z5017 u56 56) u120 120),Z546,Z546⟩,⟨Z1430,Z6150,Z1430,Z1430⟩,⟨(R u16 Z2450 16),Z7489,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3581⟩,⟨⟨(R u16 Z797 16),(R Z5236 u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1581 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),Z6434,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2616 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z163,(R Z4256 u84 84),Z163,Z163⟩,⟨Z1116,(R (R Z5604 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z1866 u108 108),Z6584,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3025⟩,⟨⟨Z365,(R Z4784 u84 84),Z365,Z365⟩,⟨(R u93 Z1293 93),Z5996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3325⟩,⟨⟨(R Z561 u79 79),(R (R Z5057 u79 79) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1442,Z6162,Z1442,Z1442⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7496,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨Z35,(R Z3986 u84 84),Z35,Z35⟩,⟨Z936,(R (R (R Z5308 u56 56) u79 79) u120 120),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6468 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2705,(R (R Z7780 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4456 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1153,(R (R Z5698 u56 56) u120 120),Z1153,Z1153⟩,⟨(R u102 Z1974 102),Z6620,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z400 u80 80),Z4821,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1348,Z6038,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3376⟩,⟨⟨Z599,(R (R Z5098 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1487 93),Z6216,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,(R (R (R Z5378 u56 56) u84 84) u120 120),Z994,Z994⟩,⟨Z1765,(R (R Z6506 u44 44) u108 108),Z1765,Z1765⟩,(R u39 Z2801 39)⟩,⟨⟨Z287,(R (R Z4680 u56 56) u120 120),Z287,Z287⟩,⟨Z1196,Z5752,Z1196,Z1196⟩,⟨(R u39 Z2039 39),Z6660,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z483,(R (R Z4900 u56 56) u120 120),Z483,Z483⟩,⟨Z1380,Z6082,Z1380,Z1380⟩,⟨(R u45 Z2335 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨Z714,(R (R Z5144 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1505 29),Z6278,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R (R Z7590 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z5490 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,Z2965⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4752 u84 84),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1227 u56 56),Z5954,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2156,Z6800,Z2156,Z2156⟩,Z3235⟩,⟨⟨Z510,(R Z4937 u84 84),Z510,Z510⟩,⟨Z1412,Z6128,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3545⟩,⟨⟨(R u16 Z786 16),(R (R Z5207 u79 79) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1554 29),Z6402,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z7640,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5261 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,Z6442,Z1624,Z1624⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7726 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z167,(R Z4296 u84 84),Z167,Z167⟩,⟨Z1131,(R (R Z5634 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6594,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z370 16),(R Z4789 u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1321,(R (R Z6003 u44 44) u108 108),Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3335⟩,⟨⟨Z565,(R Z5063 u79 79),Z565,Z565⟩,⟨(R u124 Z1449 124),Z6182,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2490 49),Z7506,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R Z5316 u84 84),Z960,Z960⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨Z2734,(R (R (R Z7802 u44 44) u108 108) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z5713 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u39 Z1982 39),(R (R Z6636 u44 44) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4844,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1355,Z6054,Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R (R Z7020 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3386⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5113,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z6246,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4106 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,(R Z5410 u84 84),Z998,Z998⟩,⟨(R Z1812 u103 103),Z6516,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u102 Z292 102),(R (R Z4716 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1202,(R (R Z5839 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u102 Z2071 102),Z6692,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3181⟩,⟨⟨Z495,Z4908,Z495,Z495⟩,⟨Z1384,Z6092,Z1384,Z1384⟩,⟨(R u109 Z2358 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3496⟩,⟨⟨(R Z721 u80 80),(R (R Z5179 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z6354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4190 u79 79) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1843 u44 44),Z6556,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4758,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1241,Z5964,Z1241,Z1241⟩,⟨(R Z2183 u108 108),Z6807,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z522,(R (R Z4962 u56 56) u120 120),Z522,Z522⟩,⟨Z1416,Z6136,Z1416,Z1416⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7338,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3563⟩,⟨⟨(R u16 Z790 16),(R Z5223 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1564 29),Z6410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R (R Z7667 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5266 u79 79),Z907,Z907⟩,⟨(R Z1653 u80 80),Z6452,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7748 u44 44) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z178,(R (R (R Z4300 u56 56) u84 84) u120 120),Z178,Z178⟩,⟨Z1137,(R (R Z5649 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u102 Z1951 102),(R (R Z6602 u44 44) u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 Z3034 124)⟩,⟨⟨Z383,Z4801,Z383,Z383⟩,⟨Z1328,Z6012,Z1328,Z1328⟩,⟨(R Z2240 u108 108),(R Z6873 u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨(R u16 Z571 16),(R (R (R Z5069 u56 56) u79 79) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1458 124),Z6194,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2497 49),Z7516,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4036 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u84 84),(R Z5330 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1737 u38 38),Z6486,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2768 102),(R (R Z7825 u44 44) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z268,(R (R Z4540 u56 56) u120 120),Z268,Z268⟩,⟨Z1170,Z5736,Z1170,Z1170⟩,⟨(R u39 Z1989 39),(R (R Z6642 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6062,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z7086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5123 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z6256,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),Z7567,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4128 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,(R Z5417 u84 84),Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R Z6529 u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z308,(R Z4734 u79 79),Z308,Z308⟩,⟨Z1207,(R (R Z5858 u56 56) u120 120),Z1207,Z1207⟩,⟨(R u109 Z2110 109),Z6734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z499,(R (R Z4917 u56 56) u120 120),Z499,Z499⟩,⟨Z1396,Z6106,Z1396,Z1396⟩,⟨(R u109 Z2362 109),(R (R Z7231 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3505⟩,⟨⟨(R u16 Z778 16),(R (R Z5189 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1530 93),Z6366,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4230 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R (R Z5547 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1850,Z6564,Z1850,Z1850⟩,(R u124 Z2985 124)⟩,⟨⟨Z356,(R Z4769 u79 79),Z356,Z356⟩,⟨(R (R Z1252 u84 84) u120 120),Z5980,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2187,(R Z6817 u128 128),Z2187,Z2187⟩,Z3268⟩,⟨⟨Z533,Z5002,Z533,Z533⟩,⟨Z1424,(R (R Z6144 u44 44) u108 108),Z1424,Z1424⟩,⟨(R u109 Z2411 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩,⟨⟨(R u16 Z794 16),(R Z5230 u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1568 29),Z6418,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R (R (R Z7672 u44 44) u108 108) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z931 u84 84),(R Z5296 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6460,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7752 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4378,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1143,(R (R Z5668 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u102 Z1969 102),Z6612,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3042⟩,⟨⟨Z391,Z4815,Z391,Z391⟩,⟨Z1335,Z6024,Z1335,Z1335⟩,⟨(R u45 Z2312 45),Z6918,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3370⟩,⟨⟨Z579,(R Z5077 u84 84),Z579,Z579⟩,⟨(R u29 Z1483 29),(R (R Z6206 u44 44) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4054 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z5357 u84 84),Z990,Z990⟩,⟨(R u102 Z1755 102),Z6496,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2778,(R (R (R Z7831 u44 44) u108 108) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z281,(R (R Z4658 u56 56) u120 120),Z281,Z281⟩,⟨Z1181,(R (R Z5743 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u39 Z2002 39),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z460,(R (R Z4885 u56 56) u120 120),Z460,Z460⟩,⟨Z1369,(R (R Z6074 u44 44) u108 108),Z1369,Z1369⟩,⟨Z2329,Z7092,Z2329,Z2329⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6266 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R (R Z7581 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,(R (R Z5450 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,(R u113 Z2933 113)⟩,⟨⟨Z321,Z4741,Z321,Z321⟩,⟨Z1215,(R (R Z5871 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2136,Z6794,Z2136,Z2136⟩,Z3211⟩,⟨⟨Z505,(R Z4927 u79 79),Z505,Z505⟩,⟨Z1408,Z6120,Z1408,Z1408⟩,⟨Z2382,(R (R Z7272 u44 44) u108 108),Z2382,Z2382⟩,Z3536⟩,⟨⟨(R u16 Z782 16),(R (R Z5197 u79 79) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1534 93),Z6382,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),(R (R Z7636 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩⟩,⟨⟨⟨Z159,(R (R (R Z4238 u56 56) u79 79) u120 120),Z159,Z159⟩,⟨Z1107,(R (R Z5582 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1857,(R (R Z6576 u44 44) u108 108),Z1857,Z1857⟩,Z2997⟩,⟨⟨(R u16 Z361 16),(R Z4774 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1281 93),Z5988,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2206,(R (R Z6832 u44 44) u108 108),Z2206,Z2206⟩,Z3318⟩,⟨⟨Z547,(R (R Z5043 u56 56) u120 120),Z547,Z547⟩,⟨(R Z1437 u60 60),Z6154,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u16 Z2455 16),Z7490,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3582⟩,⟨⟨(R u16 Z798 16),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1583 93),Z6426,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6436,Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z164,(R Z4258 u84 84),Z164,Z164⟩,⟨Z1117,Z5606,Z1117,Z1117⟩,⟨Z1867,Z6586,Z1867,Z1867⟩,(R u124 Z3026 124)⟩,⟨⟨Z366,(R Z4785 u84 84),Z366,Z366⟩,⟨Z1304,Z5998,Z1304,Z1304⟩,⟨Z2215,(R (R Z6856 u44 44) u108 108),Z2215,Z2215⟩,Z3326⟩,⟨⟨Z562,(R Z5058 u79 79),Z562,Z562⟩,⟨(R u124 Z1443 124),Z6164,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7500 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R (R Z5309 u56 56) u79 79) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R (R Z5703 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u102 Z1975 102),(R (R Z6630 u44 44) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z4822 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1349,Z6046,Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3378⟩,⟨⟨Z605,Z5103,Z605,Z605⟩,⟨(R u93 Z1488 93),Z6218,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R (R (R Z5399 u56 56) u84 84) u120 120),Z995,Z995⟩,⟨(R u39 Z1770 39),(R (R Z6508 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u102 Z288 102),(R (R Z4694 u56 56) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1198,(R (R Z5779 u56 56) u120 120),Z1198,Z1198⟩,⟨(R (R Z2056 u38 38) u56 56),Z6666,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3158⟩,⟨⟨Z486,Z4903,Z486,Z486⟩,⟨Z1381,Z6086,Z1381,Z1381⟩,⟨(R u45 Z2339 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩,⟨⟨(R Z718 u80 80),(R (R Z5153 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z6280,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),(R (R Z7598 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6550,Z1831,Z1831⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z349 u103 103),Z4753,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1229,Z5956,Z1229,Z1229⟩,⟨(R Z2159 u44 44),Z6801,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3237⟩,⟨⟨Z512,(R Z4938 u84 84),Z512,Z512⟩,⟨Z1413,Z6130,Z1413,Z1413⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7308,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3546⟩,⟨⟨(R u16 Z787 16),(R Z5208 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1555 29),Z6404,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),(R Z7642 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R Z5262 u79 79),Z883,Z883⟩,⟨(R u16 Z1625 16),Z6444,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7729 u128 128),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z172,(R (R (R Z4297 u56 56) u84 84) u120 120),Z172,Z172⟩,⟨Z1132,(R (R Z5639 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6596,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z372,(R Z4793 u84 84),Z372,Z372⟩,⟨Z1322,(R (R Z6004 u44 44) u108 108),Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3339⟩,⟨⟨(R u16 Z566 16),(R Z5066 u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1451,Z6184,Z1451,Z1451⟩,⟨(R u49 Z2491 49),(R Z7511 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R Z5317 u84 84),Z979,Z979⟩,⟨Z1727,Z6478,Z1727,Z1727⟩,⟨(R (R Z2757 u38 38) u56 56),Z7808,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z244,Z4534,Z244,Z244⟩,⟨Z1164,Z5715,Z1164,Z1164⟩,⟨(R u39 Z1983 39),(R (R Z6638 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R Z405 u80 80),(R (R Z4845 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1356,Z6056,Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5115,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z6248,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩,⟨⟨⟨Z88,(R Z4122 u79 79),Z88,Z88⟩,⟨Z999,(R Z5411 u84 84),Z999,Z999⟩,⟨(R Z1813 u103 103),Z6518,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u102 Z293 102),(R (R Z4718 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1203,(R (R Z5843 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2074,Z6694,Z2074,Z2074⟩,Z3182⟩,⟨⟨Z496,Z4910,Z496,Z496⟩,⟨Z1385,Z6094,Z1385,Z1385⟩,⟨(R u109 Z2359 109),Z7159,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨Z722,Z5182,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4192 u79 79) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z5526,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6558,Z1845,Z1845⟩,(R u124 Z2976 124)⟩,⟨⟨Z353,Z4763,Z353,Z353⟩,⟨(R (R Z1249 u84 84) u120 120),Z5968,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2184 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3261 u128 128)⟩,⟨⟨Z524,(R (R Z4975 u56 56) u120 120),Z524,Z524⟩,⟨Z1418,Z6138,Z1418,Z1418⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7339,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3564⟩,⟨⟨(R u16 Z791 16),(R Z5224 u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1565 29),Z6412,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R (R Z7668 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5267 u79 79),Z908,Z908⟩,⟨(R Z1654 u128 128),Z6454,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7749 u44 44) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z180,Z4314,Z180,Z180⟩,⟨Z1139,Z5652,Z1139,Z1139⟩,⟨(R u102 Z1962 102),(R (R Z6604 u44 44) u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 Z3035 124)⟩,⟨⟨Z385,Z4802,Z385,Z385⟩,⟨Z1329,Z6014,Z1329,Z1329⟩,⟨Z2241,(R Z6880 u128 128),Z2241,Z2241⟩,Z3357⟩,⟨⟨Z573,(R Z5073 u84 84),Z573,Z573⟩,⟨(R u29 Z1473 29),Z6198,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z7517,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5336 u56 56) u84 84) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1749 102),Z6488,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2769,(R (R (R Z7826 u44 44) u108 108) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z270 u38 38),Z4546,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1172,Z5737,Z1172,Z1172⟩,⟨(R u39 Z1996 39),(R (R Z6644 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3105⟩,⟨⟨(R u65 Z440 65),(R (R Z4855 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,Z6066,Z1363,Z1363⟩,⟨(R u109 Z2325 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5126,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z6258,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R (R Z7571 u44 44) u108 108),Z2522,Z2522⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z5420,Z1003,Z1003⟩,⟨Z1818,Z6534,Z1818,Z1818⟩,(R Z2839 u103 103)⟩,⟨⟨(R u39 Z309 39),(R Z4735 u84 84),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,(R (R Z5859 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u109 Z2116 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z500,(R Z4923 u79 79),Z500,Z500⟩,⟨Z1405,Z6108,Z1405,Z1405⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7241 u44 44) u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3527⟩,⟨⟨(R u16 Z779 16),(R (R Z5193 u79 79) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1531 93),Z6368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7617 u44 44) u108 108) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4232 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5550,Z1096,Z1096⟩,⟨Z1851,Z6570,Z1851,Z1851⟩,(R u124 Z2986 124)⟩,⟨⟨(R u16 Z358 16),(R Z4770 u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5982,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2188 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3274⟩,⟨⟨Z541,Z5007,Z541,Z541⟩,⟨Z1425,Z6146,Z1425,Z1425⟩,⟨(R u109 Z2420 109),(R (R Z7377 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3575⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1569 29),Z6420,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R Z7681 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),(R Z5297 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6462,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2681,(R (R (R Z7753 u44 44) u108 108) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z190 u84 84),Z4382,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1145,Z5671,Z1145,Z1145⟩,⟨(R u102 Z1971 102),Z6614,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z3044⟩,⟨⟨Z392,Z4816,Z392,Z392⟩,⟨Z1344,Z6030,Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6948,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3372⟩,⟨⟨(R u16 Z582 16),(R Z5082 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z7533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4056 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,(R (R (R Z5359 u56 56) u84 84) u120 120),Z991,Z991⟩,⟨(R u102 Z1756 102),Z6498,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2780 102),(R Z7845 u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4660 u56 56) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1184,Z5745,Z1184,Z1184⟩,⟨Z2030,(R (R (R Z6652 u44 44) u108 108) u128 128),Z2030,Z2030⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z472,(R (R Z4890 u56 56) u120 120),Z472,Z472⟩,⟨Z1370,(R (R Z6076 u44 44) u108 108),Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z7094 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨Z1500,(R (R Z6268 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u49 Z2526 49),Z7582,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1007,(R (R Z5460 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1824,(R (R Z6542 u44 44) u108 108),Z1824,Z1824⟩,Z2942⟩,⟨⟨Z329,Z4746,Z329,Z329⟩,⟨Z1218,Z5874,Z1218,Z1218⟩,⟨Z2144,Z6795,Z2144,Z2144⟩,Z3216⟩,⟨⟨Z506,(R Z4931 u79 79),Z506,Z506⟩,⟨Z1409,Z6122,Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R (R Z7274 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3538⟩,⟨⟨(R u16 Z783 16),(R (R Z5198 u79 79) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1535 93),Z6386,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z7637,Z2575,Z2575⟩,Z3800⟩⟩,⟨⟨⟨Z160,(R (R (R Z4240 u56 56) u79 79) u120 120),Z160,Z160⟩,⟨Z1108,(R (R Z5583 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1860,Z6578,Z1860,Z1860⟩,Z2999⟩,⟨⟨(R u16 Z362 16),(R Z4779 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1286 93),Z5990,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z6833,Z2209,Z2209⟩,Z3319⟩,⟨⟨Z548,(R (R Z5047 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1438 u60 60),Z6156,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2456 u44 44),Z7492,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3585⟩,⟨⟨(R u16 Z799 16),(R Z5245 u79 79),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u93 Z1590 93),Z6428,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24153 ok24153)
